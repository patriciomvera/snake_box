import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34985 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17419646130396) (lf 8319479455993912) (lf 3589)) (node (lf 22051) (lf 17065558470700) (lf 22051) (lf 22051)) (node (lf 42428822572) (lf 7895066353897516) (lf 42428822572) (lf 42428822572)) (node (lf 42571) (lf 11428945218574) (lf 42571) (lf 42571))) (node (node (lf 27015844487) (lf 202023) (lf 27015844487) (lf 27015844487)) (node (lf 5372024290913567754) (lf 14183635393612) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 13288140267680) (lf 7191380785926202) (lf 13288140267680) (lf 13288140267680)) (node (lf 8530729332999330) (lf 6625951826855956) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 21647138441) (lf 215375) (lf 21647138441) (lf 21647138441)) (node (lf 90797) (lf 17343115722768) (lf 90797) (lf 90797)) (node (lf 14649955909) (lf 28361956366) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 12943999662136) (lf 29152811) (lf 29152811))) (node (node (lf 7612490269928596) (lf 12803737941008) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8668436978558102) (lf 7893140329486366) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108115) (lf 16795921606716) (lf 108115) (lf 108115)) (node (lf 25579782202468) (lf 6909078489036838) (lf 25579782202468) (lf 25579782202468)))) (node (node (node (lf 75403) (lf 199555) (lf 8601229849581628) (lf 75403)) (node (lf 60119717) (lf 66143790) (lf 60119717) (lf 60119717)) (node (lf 66419373) (lf 13218583964718) (lf 66419373) (lf 66419373)) (node (lf 17209452237978) (lf 8314800894396430) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 104075) (lf 207153) (lf 104075) (lf 104075)) (node (lf 14642600485) (lf 33878525524) (lf 14642600485) (lf 14642600485)) (node (lf 30791801541) (lf 8739493974675520) (lf 30791801541) (lf 30791801541)) (node (lf 64346853) (lf 12254120535076) (lf 64346853) (lf 64346853))) (node (node (lf 47000211) (lf 212315) (lf 47000211) (lf 47000211)) (node (lf 63794867) (lf 7258858749180952) (lf 63794867) (lf 63794867)) (node (lf 10892383815) (lf 28366684210) (lf 10892383815) (lf 10892383815)) (node (lf 12814616116631596) (lf 16793901000772) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 82587) (lf 33874059280) (lf 82587) (lf 82587)) (node (lf 65368759) (lf 17342314083358) (lf 65368759) (lf 65368759)) (node (lf 8600134121530564) (lf 12116138418184) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66448101) (lf 7331016616210474) (lf 66448101) (lf 66448101)))) (node (node (node (lf 51712645) (lf 208137) (lf 51712645) (lf 51712645)) (node (lf 61165221) (lf 14182433463354) (lf 61165221) (lf 61165221)) (node (lf 25954186935) (lf 15420031537198) (lf 25954186935) (lf 25954186935)) (node (lf 48671) (lf 7330463102296078) (lf 48671) (lf 48671))) (node (node (lf 73231) (lf 207161) (lf 73231) (lf 73231)) (node (lf 14911036971) (lf 17338552302608) (lf 14911036971) (lf 14911036971)) (node (lf 102985) (lf 17345009458248) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 13491339560998) (lf 62770855) (lf 62770855))) (node (node (lf 40184453) (lf 209257) (lf 40184453) (lf 40184453)) (node (lf 64322233) (lf 7893826718952472) (lf 64322233) (lf 64322233)) (node (lf 16383071587470) (lf 14523744937002) (lf 16383071587470) (lf 16383071587470)) (node (lf 12885122300288046) (lf 8385584908751908) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 10069198377858062) (lf 13423424854046) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471737907) (lf 17350635614238) (lf 8471737907) (lf 8471737907)) (node (lf 126675) (lf 7329775102217224) (lf 126675) (lf 126675)) (node (lf 64868023) (lf 8600952555753514) (lf 64868023) (lf 64868023)))) (node (node (node (lf 43851399) (lf 218393) (lf 43851399) (lf 43851399)) (node (lf 61174409) (lf 15418975371328) (lf 61174409) (lf 61174409)) (node (lf 17071665) (lf 7472305472045110) (lf 17071665) (lf 17071665)) (node (lf 6381115388755739682) (lf 8597925140658190) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 14177456430726) (lf 200005) (lf 14177456430726) (lf 14177456430726)) (node (lf 14914706959) (lf 17061789064208) (lf 14914706959) (lf 14914706959)) (node (lf 29180138121) (lf 17350649770068) (lf 29180138121) (lf 29180138121)) (node (lf 33481412297) (lf 12255731147824) (lf 33481412297) (lf 33481412297))) (node (node (lf 48049811) (lf 209269) (lf 48049811) (lf 48049811)) (node (lf 8470687271) (lf 7262019845134360) (lf 8470687271) (lf 8470687271)) (node (lf 54894285) (lf 16383601597488) (lf 54894285) (lf 54894285)) (node (lf 32005804240) (lf 8175715625236516) (lf 32005804240) (lf 32005804240))) (node (node (lf 59064991) (lf 13424770706476) (lf 59064991) (lf 59064991)) (node (lf 25684698779) (lf 7049679344792620) (lf 25684698779) (lf 25684698779)) (node (lf 31765017) (lf 7331286930716680) (lf 31765017) (lf 31765017)) (node (lf 17144228196536) (lf 8386823469955120) (lf 17144228196536) (lf 17144228196536))))) (node (node (node (node (lf 9739) (lf 8918858818762940) (lf 8386962519522364) (lf 9739)) (node (lf 87715) (lf 25007256622) (lf 87715) (lf 87715)) (node (lf 50690747) (lf 7473128763594796) (lf 50690747) (lf 50690747)) (node (lf 63003) (lf 12940773718030) (lf 63003) (lf 63003))) (node (node (lf 38081157) (lf 197931) (lf 38081157) (lf 38081157)) (node (lf 16105367230114) (lf 14595960645708) (lf 16105367230114) (lf 16105367230114)) (node (lf 102083) (lf 17344200478778) (lf 102083) (lf 102083)) (node (lf 27576901) (lf 8315214016566292) (lf 27576901) (lf 27576901))) (node (node (lf 42279561) (lf 201041) (lf 42279561) (lf 42279561)) (node (lf 50684561) (lf 17344189468688) (lf 50684561) (lf 50684561)) (node (lf 11688645606021706) (lf 14525079779342) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62248651) (lf 15967656661048) (lf 62248651) (lf 62248651))) (node (node (lf 79387) (lf 13770105589776) (lf 79387) (lf 79387)) (node (lf 94777) (lf 12803044301854) (lf 94777) (lf 94777)) (node (lf 109267) (lf 16248990390376) (lf 109267) (lf 109267)) (node (lf 34022484723) (lf 8386822127777830) (lf 34022484723) (lf 34022484723)))) (node (node (node (lf 99987) (lf 205711) (lf 99987) (lf 99987)) (node (lf 10347922430116870) (lf 13426115510326) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8740697655) (lf 33870605358) (lf 8740697655) (lf 8740697655)) (node (lf 59095765) (lf 6204150870201358) (lf 59095765) (lf 59095765))) (node (node (lf 44906123) (lf 202035) (lf 44906123) (lf 44906123)) (node (lf 46488235) (lf 33881687648) (lf 46488235) (lf 46488235)) (node (lf 8036632260609156) (lf 17344738924608) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 13491071125540) (lf 64342693) (lf 64342693))) (node (node (lf 76309) (lf 215393) (lf 76309) (lf 76309)) (node (lf 8527424342803602) (lf 6767239608948760) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6020685853485732878) (lf 31730778220) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62248653) (lf 16798732839016) (lf 62248653) (lf 62248653))) (node (node (lf 82581) (lf 12803740038168) (lf 82581) (lf 82581)) (node (lf 65368759) (lf 7472302250819614) (lf 65368759) (lf 65368759)) (node (lf 45639) (lf 13078211099656) (lf 45639) (lf 45639)) (node (lf 126583) (lf 6697972791801898) (lf 126583) (lf 126583)))) (node (node (node (lf 51718789) (lf 218385) (lf 51718789) (lf 51718789)) (node (lf 48582281) (lf 17067437518906) (lf 48582281) (lf 48582281)) (node (lf 50691767) (lf 17070110579758) (lf 50691767) (lf 50691767)) (node (lf 30257029793) (lf 6697281838933006) (lf 30257029793) (lf 30257029793))) (node (node (lf 10611334667) (lf 199997) (lf 10611334667) (lf 10611334667)) (node (lf 8468585999) (lf 7048713514014736) (lf 8468585999) (lf 8468585999)) (node (lf 10890807817) (lf 17350646624328) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 16789874468902) (lf 119401) (lf 119401))) (node (node (lf 109205) (lf 204141) (lf 109205) (lf 109205)) (node (lf 49629845) (lf 7471889128649752) (lf 49629845) (lf 49629845)) (node (lf 10892384785) (lf 14527771484202) (lf 10892384785) (lf 10892384785)) (node (lf 62770895) (lf 6697147352768548) (lf 62770895) (lf 62770895))) (node (node (lf 25677872791) (lf 13426109218846) (lf 25677872791) (lf 25677872791)) (node (lf 16524801587) (lf 14179318127660) (lf 16524801587) (lf 16524801587)) (node (lf 126615) (lf 7330049980126216) (lf 126615) (lf 126615)) (node (lf 31780457) (lf 6627329974497328) (lf 31780457) (lf 31780457)))) (node (node (node (lf 6977933276680327) (lf 215327) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15967658264712) (lf 33873282624) (lf 15967658264712) (lf 15967658264712)) (node (lf 17068593) (lf 17344199430198) (lf 17068593) (lf 17068593)) (node (lf 117443) (lf 8177087061991438) (lf 117443) (lf 117443))) (node (node (lf 10876100105) (lf 209221) (lf 10876100105) (lf 10876100105)) (node (lf 5444222897720151054) (lf 7893825645210640) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 8177095005538440) (lf 14522662278152) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197001) (lf 13492681738288) (lf 61197001) (lf 61197001))) (node (node (lf 6414433838244998) (lf 199555) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684176563) (lf 17344996875288) (lf 25684176563) (lf 25684176563)) (node (lf 30253883025) (lf 15971285258290) (lf 30253883025) (lf 30253883025)) (node (lf 32004743344) (lf 8316590553594916) (lf 32004743344) (lf 32004743344))) (node (node (lf 42283665) (lf 13217242578988) (lf 42283665) (lf 42283665)) (node (lf 25145726619) (lf 8738529217639468) (lf 25145726619) (lf 25145726619)) (node (lf 56994457) (lf 7331424369671176) (lf 56994457) (lf 56994457)) (node (lf 66451187) (lf 8600953361059888) (lf 66451187) (lf 66451187))))) (node (node (node (node (lf 71301) (lf 64872127) (lf 8387374836385852) (lf 71301)) (node (lf 20079520533026) (lf 26894700590) (lf 20079520533026) (lf 20079520533026)) (node (lf 34006726317) (lf 8739903607184428) (lf 34006726317) (lf 34006726317)) (node (lf 128733) (lf 15964430716942) (lf 128733) (lf 128733))) (node (node (lf 52765321) (lf 212269) (lf 52765321) (lf 52765321)) (node (lf 88621) (lf 33876444748) (lf 88621) (lf 88621)) (node (lf 5840188786643076100) (lf 17345005788218) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 7331013663420436) (lf 28625445) (lf 28625445))) (node (node (lf 54870673) (lf 212309) (lf 54870673) (lf 54870673)) (node (lf 91699) (lf 7895474912664592) (lf 91699) (lf 91699)) (node (lf 62233291) (lf 28361959444) (lf 62233291) (lf 62233291)) (node (lf 62772907) (lf 14318926078012) (lf 62772907) (lf 62772907))) (node (node (lf 79507) (lf 14182422453264) (lf 79507) (lf 79507)) (node (lf 16257413657) (lf 33864309790) (lf 16257413657) (lf 16257413657)) (node (lf 109141) (lf 5991119685426184) (lf 109141) (lf 109141)) (node (lf 64349909) (lf 6908254392180778) (lf 64349909) (lf 64349909)))) (node (node (node (lf 9703941) (lf 209815) (lf 9703941) (lf 9703941)) (node (lf 5299825684776764422) (lf 33870661174) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695583) (lf 17067426214958) (lf 8740695583) (lf 8740695583)) (node (lf 58043085) (lf 8174475721856014) (lf 58043085) (lf 58043085))) (node (node (lf 105099) (lf 210231) (lf 105099) (lf 105099)) (node (lf 46488229) (lf 6414020422152208) (lf 46488229) (lf 46488229)) (node (lf 27037191) (lf 17345007361088) (lf 27037191) (lf 27037191)) (node (lf 31248999) (lf 16377289169956) (lf 31248999) (lf 31248999))) (node (node (lf 18977855382532) (lf 221537) (lf 18977855382532) (lf 18977855382532)) (node (lf 64320179) (lf 8737564460603416) (lf 64320179) (lf 64320179)) (node (lf 28105873039) (lf 14525085546532) (lf 28105873039) (lf 28105873039)) (node (lf 62245549) (lf 6204153822991396) (lf 62245549) (lf 62245549))) (node (node (lf 113313) (lf 14044985595928) (lf 113313) (lf 113313)) (node (lf 65372857) (lf 17344193138718) (lf 65372857) (lf 65372857)) (node (lf 36375) (lf 16239307053064) (lf 36375) (lf 36375)) (node (lf 65400563) (lf 8316453919946794) (lf 65400563) (lf 65400563)))) (node (node (node (lf 10228231) (lf 199957) (lf 10228231) (lf 10228231)) (node (lf 46484105) (lf 13769707917376) (lf 46484105) (lf 46484105)) (node (lf 50163359) (lf 33881636910) (lf 50163359) (lf 50163359)) (node (lf 30256771232) (lf 7331012858114062) (lf 30256771232) (lf 30256771232))) (node (node (lf 21378702983) (lf 209815) (lf 21378702983) (lf 21378702983)) (node (lf 6319525391) (lf 7893138450438160) (lf 6319525391) (lf 6319525391)) (node (lf 5911824443228325896) (lf 17345815816268) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 24755145329764) (lf 12942120613930) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 14430743) (lf 203119) (lf 14430743) (lf 14430743)) (node (lf 12944004434068) (lf 7190826466705432) (lf 12944004434068) (lf 12944004434068)) (node (lf 13040392777) (lf 16795916888106) (lf 13040392777) (lf 13040392777)) (node (lf 62773937) (lf 6627328363884580) (lf 62773937) (lf 62773937))) (node (node (lf 11016497343630) (lf 14182426123294) (lf 11016497343630) (lf 11016497343630)) (node (lf 5658706694147429402) (lf 6556823253969964) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23374409) (lf 6626774849970184) (lf 23374409) (lf 23374409)) (node (lf 16271069753) (lf 8316179847344176) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 3359904261) (lf 198949) (lf 3359904261) (lf 3359904261)) (node (lf 6320051723) (lf 14183106911304) (lf 6320051723) (lf 6320051723)) (node (lf 25954185889) (lf 17345004739638) (lf 25954185889) (lf 25954185889)) (node (lf 118467) (lf 12116141563924) (lf 118467) (lf 118467))) (node (node (lf 18702439554056) (lf 213321) (lf 18702439554056) (lf 18702439554056)) (node (lf 8737021457) (lf 7260781820802064) (lf 8737021457) (lf 8737021457)) (node (lf 104011) (lf 14525078206472) (lf 104011) (lf 104011)) (node (lf 61197001) (lf 16378899782704) (lf 61197001) (lf 61197001))) (node (node (lf 9855475836790792) (lf 11221713563664) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33201943223) (lf 17350634041368) (lf 33201943223) (lf 33201943223)) (node (lf 59089613) (lf 15971286831160) (lf 59089613) (lf 59089613)) (node (lf 30729779) (lf 8601226628356132) (lf 30729779) (lf 30729779))) (node (node (lf 59064977) (lf 14041901471788) (lf 59064977) (lf 59064977)) (node (lf 8809175004832922) (lf 7261197895761964) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 65385161) (lf 8317823746088968) (lf 65385161) (lf 65385161)) (node (lf 128747) (lf 8175718309591096) (lf 128747) (lf 128747))))) (node (node (node (node (lf 71303) (lf 64609470) (lf 8319479992864828) (lf 71303)) (node (lf 88741) (lf 30107549742) (lf 88741) (lf 88741)) (node (lf 66421437) (lf 17345807427628) (lf 66421437) (lf 66421437)) (node (lf 108187) (lf 5851894829828110) (lf 108187) (lf 108187))) (node (node (lf 11279883) (lf 219439) (lf 11279883) (lf 11279883)) (node (lf 8199099941) (lf 17070130262094) (lf 8199099941) (lf 8199099941)) (node (lf 30789702341) (lf 17350642954298) (lf 30789702341) (lf 30789702341)) (node (lf 62247653) (lf 8599300335509524) (lf 62247653) (lf 62247653))) (node (node (lf 13380115) (lf 214359) (lf 13380115) (lf 13380115)) (node (lf 10774259140674578) (lf 17347410706448) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 62233285) (lf 16246155302932) (lf 62233285) (lf 62233285)) (node (lf 121453) (lf 16792827258940) (lf 121453) (lf 121453))) (node (node (lf 41760395) (lf 17061789058576) (lf 41760395) (lf 41760395)) (node (lf 21456599675416) (lf 17341777210398) (lf 21456599675416) (lf 21456599675416)) (node (lf 6128138514200037396) (lf 7328538151626760) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484557013) (lf 8597104265027626) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 18106885) (lf 200969) (lf 18106885) (lf 18106885)) (node (lf 15829951136902) (lf 13768902611002) (lf 15829951136902) (lf 15829951136902)) (node (lf 8471207455) (lf 14594320924718) (lf 8471207455) (lf 8471207455)) (node (lf 113357) (lf 6486038165872654) (lf 113357) (lf 113357))) (node (node (lf 88709) (lf 198969) (lf 88709) (lf 88709)) (node (lf 8316454742348964) (lf 17337746993168) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 52792967) (lf 17350644527168) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 12254388970534) (lf 62771943) (lf 62771943))) (node (node (lf 55913107) (lf 201065) (lf 55913107) (lf 55913107)) (node (lf 47008405) (lf 15413589072920) (lf 47008405) (lf 47008405)) (node (lf 16383207118022) (lf 14525086070822) (lf 16383207118022) (lf 16383207118022)) (node (lf 8882779749193900) (lf 6907841270010916) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 15143559836820) (lf 17068642594840) (lf 15143559836820) (lf 15143559836820)) (node (lf 65372857) (lf 8739901728136222) (lf 65372857) (lf 65372857)) (node (lf 111303) (lf 6625950216243208) (lf 111303) (lf 111303)) (node (lf 126707) (lf 8176266186360874) (lf 126707) (lf 126707)))) (node (node (node (lf 37556871) (lf 211225) (lf 37556871) (lf 37556871)) (node (lf 61164169) (lf 14182024780864) (lf 61164169) (lf 61164169)) (node (lf 8740698673) (lf 8738530559816758) (lf 8740698673) (lf 8740698673)) (node (lf 54885) (lf 7331287736023054) (lf 54885) (lf 54885))) (node (node (lf 10877042234502) (lf 217409) (lf 10877042234502) (lf 10877042234502)) (node (lf 14910510607) (lf 12801165253648) (lf 14910510607) (lf 14910510607)) (node (lf 29180138181) (lf 17345816340558) (lf 29180138181) (lf 29180138181)) (node (lf 24755145328712) (lf 15965777612842) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 41759383) (lf 199029) (lf 41759383) (lf 41759383)) (node (lf 16792832002196) (lf 7261744967225368) (lf 16792832002196) (lf 16792832002196)) (node (lf 11827525788405776) (lf 14526162438192) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 62247633) (lf 8597653215539236) (lf 62247633) (lf 62247633))) (node (node (lf 13078081645710) (lf 33874066462) (lf 13078081645710) (lf 13078081645710)) (node (lf 25685227179) (lf 7893829403307052) (lf 25685227179) (lf 25685227179)) (node (lf 31769177) (lf 6627324605788168) (lf 31769177) (lf 31769177)) (node (lf 17144231350488) (lf 6909079831214128) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 9293625257364484) (lf 207141) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14373639691) (lf 17069324955720) (lf 14373639691) (lf 14373639691)) (node (lf 13288409755824) (lf 7050093540704314) (lf 13288409755824) (lf 13288409755824)) (node (lf 120483) (lf 13490531108884) (lf 120483) (lf 120483))) (node (node (lf 38084233) (lf 212301) (lf 38084233) (lf 38084233)) (node (lf 20897309677584) (lf 7050087903559696) (lf 20897309677584) (lf 20897309677584)) (node (lf 61710027) (lf 15971274248200) (lf 61710027) (lf 61710027)) (node (lf 65393353) (lf 13492950173746) (lf 65393353) (lf 65393353))) (node (node (lf 9857679021582344) (lf 13423421184016) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25683644055) (lf 7048715393062942) (lf 25683644055) (lf 25683644055)) (node (lf 30253879953) (lf 14527776202812) (lf 30253879953) (lf 30253879953)) (node (lf 64874163) (lf 6626778876502054) (lf 64874163) (lf 64874163))) (node (node (lf 30249665177) (lf 14591657289772) (lf 30249665177) (lf 30249665177)) (node (lf 96829) (lf 17343123062828) (lf 96829) (lf 96829)) (node (lf 47699) (lf 5991532807596046) (lf 47699) (lf 47699)) (node (lf 34023009005) (lf 7331430812122168) (lf 34023009005) (lf 34023009005)))))) (node (node (node (node (node (lf 5639) (lf 17419646130364) (lf 8601229312710712) (lf 5639)) (node (lf 26147) (lf 17068647837740) (lf 26147) (lf 26147)) (node (lf 42429610540) (lf 8739491290320940) (lf 42429610540) (lf 42429610540)) (node (lf 42523) (lf 11703823127566) (lf 42523) (lf 42523))) (node (node (lf 40178311) (lf 204071) (lf 40178311) (lf 40178311)) (node (lf 5372024291182003210) (lf 14183613110339) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 35395) (lf 7261749530628154) (lf 35395) (lf 35395)) (node (lf 117349) (lf 6204151675507732) (lf 117349) (lf 117349))) (node (node (lf 28089589385) (lf 216399) (lf 28089589385) (lf 28089589385)) (node (lf 25950509713) (lf 7261743893483536) (lf 25950509713) (lf 25950509713)) (node (lf 14651005509) (lf 14521858541582) (lf 14651005509) (lf 14651005509)) (node (lf 28087851) (lf 13081438616632) (lf 28087851) (lf 28087851))) (node (node (lf 7612489329617032) (lf 13425300239376) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8668024526163094) (lf 8737565265909790) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 43603) (lf 15971289976900) (lf 43603) (lf 43603)) (node (lf 13096848487663700) (lf 7331290957248550) (lf 13096848487663700) (lf 13096848487663700)))) (node (node (node (lf 83595) (lf 199939) (lf 8319481066606660) (lf 83595)) (node (lf 85543) (lf 66160174) (lf 85543) (lf 85543)) (node (lf 129725) (lf 14180660309038) (lf 129725) (lf 129725)) (node (lf 25475669) (lf 6626088460504078) (lf 25475669) (lf 25475669))) (node (node (lf 40705675) (lf 208177) (lf 40705675) (lf 40705675)) (node (lf 14645748269) (lf 33878541908) (lf 14645748269) (lf 14645748269)) (node (lf 8036632798268098) (lf 17344202051648) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 12666437398564) (lf 62245573) (lf 62245573))) (node (node (lf 47001235) (lf 207763) (lf 47001235) (lf 47001235)) (node (lf 49112723) (lf 17338554399768) (lf 49112723) (lf 49112723)) (node (lf 14919441935) (lf 24738047544) (lf 14919441935) (lf 14919441935)) (node (lf 12814616116631596) (lf 15970877886544) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 49627803) (lf 13421544225816) (lf 49627803) (lf 49627803)) (node (lf 50688695) (lf 7050089782607902) (lf 50688695) (lf 50688695)) (node (lf 7755433910044820) (lf 12253577372680) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66448085) (lf 8175441552633898) (lf 66448085) (lf 66448085)))) (node (node (node (lf 76421) (lf 211217) (lf 76421) (lf 76421)) (node (lf 48587431) (lf 14594750326842) (lf 48587431) (lf 48587431)) (node (lf 25954186911) (lf 17069305270318) (lf 25954186911) (lf 25954186911)) (node (lf 115297) (lf 8385994272825358) (lf 115297) (lf 115297))) (node (node (lf 6316368399) (lf 210235) (lf 6316368399) (lf 6316368399)) (node (lf 8468586023) (lf 11839089432592) (lf 8468586023) (lf 8468586023)) (node (lf 9816541705) (lf 8740319682144328) (lf 9816541705) (lf 9816541705)) (node (lf 64868007) (lf 14315973287974) (lf 64868007) (lf 64868007))) (node (node (lf 55915157) (lf 199021) (lf 55915157) (lf 55915157)) (node (lf 48581269) (lf 17341775637528) (lf 48581269) (lf 48581269)) (node (lf 107089) (lf 14524550246442) (lf 107089) (lf 107089)) (node (lf 122603) (lf 8596691142857764) (lf 122603) (lf 122603))) (node (node (lf 10069198377856014) (lf 26213899294) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8471737899) (lf 12530044394540) (lf 8471737899) (lf 8471737899)) (node (lf 108183) (lf 6204150064894984) (lf 108183) (lf 108183)) (node (lf 127609) (lf 8390121199556650) (lf 127609) (lf 127609)))) (node (node (node (lf 52240007) (lf 220441) (lf 52240007) (lf 52240007)) (node (lf 12668049639560) (lf 15419385626688) (lf 12668049639560) (lf 12668049639560)) (node (lf 8740172337) (lf 8738942876680246) (lf 8740172337) (lf 8740172337)) (node (lf 118501) (lf 7331425174977550) (lf 118501) (lf 118501))) (node (node (lf 14177456166022) (lf 202053) (lf 14177456166022) (lf 14177456166022)) (node (lf 5442533085787212814) (lf 33860639760) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31327621769) (lf 17350652915808) (lf 31327621769) (lf 31327621769)) (node (lf 65393383) (lf 12668048011312) (lf 65393383) (lf 65393383))) (node (node (lf 41758343) (lf 203659) (lf 41758343) (lf 41758343)) (node (lf 8470687255) (lf 8739763483875352) (lf 8470687255) (lf 8470687255)) (node (lf 54894281) (lf 16795918460976) (lf 54894281) (lf 54894281)) (node (lf 32005804208) (lf 8316453114640420) (lf 32005804208) (lf 32005804208))) (node (node (lf 25946308249) (lf 13425307579436) (lf 25946308249) (lf 25946308249)) (node (lf 33738815155) (lf 7260785578898476) (lf 33738815155) (lf 33738815155)) (node (lf 59093717) (lf 8175711867140104) (lf 59093717) (lf 59093717)) (node (lf 17143959761080) (lf 8597929704060976) (lf 17143959761080) (lf 17143959761080))))) (node (node (node (node (lf 34315) (lf 17418838718652) (lf 7331843665856572) (lf 34315)) (node (lf 91811) (lf 26221245486) (lf 91811) (lf 91811)) (node (lf 49641133) (lf 7895341231806508) (lf 49641133) (lf 49641133)) (node (lf 6237280849675981850) (lf 13078212672526) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 40178309) (lf 199979) (lf 40178309) (lf 40178309)) (node (lf 16103487915146) (lf 15420594372684) (lf 16103487915146) (lf 16103487915146)) (node (lf 104131) (lf 7262024408537146) (lf 104131) (lf 104131)) (node (lf 27576869) (lf 6486038971179028) (lf 27576869) (lf 27576869))) (node (node (lf 46473865) (lf 203089) (lf 46473865) (lf 46473865)) (node (lf 98993) (lf 7262018771392528) (lf 98993) (lf 98993)) (node (lf 11688645606021700) (lf 16246153730062) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62248619) (lf 16242534570040) (lf 62248619) (lf 62248619))) (node (node (lf 8140299) (lf 14040688531472) (lf 8140299) (lf 8140299)) (node (lf 8739122713) (lf 13215362735134) (lf 8739122713) (lf 8739122713)) (node (lf 108227) (lf 16799283079276) (lf 108227) (lf 108227)) (node (lf 65399539) (lf 6486041923969066) (lf 65399539) (lf 65399539)))) (node (node (node (lf 6836920372497540) (lf 206083) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351222040579618) (lf 14182432414774) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8740697647) (lf 13219120837678) (lf 8740697647) (lf 8740697647)) (node (lf 59095757) (lf 6485625849009166) (lf 59095757) (lf 59095757))) (node (node (lf 53302923) (lf 205107) (lf 53302923) (lf 53302923)) (node (lf 25412589221) (lf 33887962744) (lf 25412589221) (lf 25412589221)) (node (lf 8036632797480068) (lf 7473268886903872) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 14315704852516) (lf 60132005) (lf 60132005))) (node (node (lf 11415071251) (lf 217441) (lf 11415071251) (lf 11415071251)) (node (lf 49640115) (lf 7189452077160472) (lf 49640115) (lf 49640115)) (node (lf 6020685853485730830) (lf 32804520052) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62248621) (lf 16799269709932) (lf 62248621) (lf 62248621))) (node (node (lf 49627797) (lf 13425302336536) (lf 49627797) (lf 49627797)) (node (lf 33468804761) (lf 8738939655454750) (lf 33468804761) (lf 33468804761)) (node (lf 45591) (lf 13490527963144) (lf 45591) (lf 45591)) (node (lf 31780407) (lf 6909079025907754) (lf 31780407) (lf 31780407)))) (node (node (node (lf 51726981) (lf 220433) (lf 51726981) (lf 51726981)) (node (lf 61174439) (lf 17068651507770) (lf 61174439) (lf 61174439)) (node (lf 50691743) (lf 33876909102) (lf 50691743) (lf 50691743)) (node (lf 30255981217) (lf 8386131711779854) (lf 30255981217) (lf 30255981217))) (node (node (lf 10611334663) (lf 203069) (lf 10611334663) (lf 10611334663)) (node (lf 14914708015) (lf 7189451003418640) (lf 14914708015) (lf 14914708015)) (node (lf 14112033289) (lf 7473270497516620) (lf 14112033289) (lf 14112033289)) (node (lf 16267923017) (lf 12117486886954) (lf 16267923017) (lf 16267923017))) (node (node (lf 77335) (lf 207213) (lf 77335) (lf 77335)) (node (lf 64322213) (lf 7894101596861464) (lf 64322213) (lf 64322213)) (node (lf 13040393801) (lf 15971283161130) (lf 13040393801) (lf 13040393801)) (node (lf 122575) (lf 7330466055086116) (lf 122575) (lf 122575))) (node (node (lf 25677872783) (lf 13765814292510) (lf 25677872783) (lf 25677872783)) (node (lf 8202769947) (lf 14591636560940) (lf 8202769947) (lf 8202769947)) (node (lf 16934037458070) (lf 8174474916549640) (lf 16934037458070) (lf 16934037458070)) (node (lf 31780409) (lf 6697698719199280) (lf 31780409) (lf 31780409)))) (node (node (node (lf 70153) (lf 217375) (lf 70153) (lf 70153)) (node (lf 15967660887176) (lf 33874083904) (lf 15967660887176) (lf 15967660887176)) (node (lf 11263474171670576) (lf 7262023871666230) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117411) (lf 11291507836948) (lf 117411) (lf 117411))) (node (node (lf 10884489743) (lf 206151) (lf 10884489743) (lf 10884489743)) (node (lf 90673) (lf 17341773540368) (lf 90673) (lf 90673)) (node (lf 8177644761352328) (lf 14523467587592) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 119525) (lf 14317315465264) (lf 119525) (lf 119525))) (node (node (lf 78361) (lf 201607) (lf 78361) (lf 78361)) (node (lf 24878343847) (lf 8740313239693336) (lf 24878343847) (lf 24878343847)) (node (lf 54894225) (lf 16246163167282) (lf 54894225) (lf 54894225)) (node (lf 31736307888) (lf 8317827504185380) (lf 31736307888) (lf 31736307888))) (node (node (lf 50676377) (lf 13426112888876) (lf 50676377) (lf 50676377)) (node (lf 33737762475) (lf 17342317753388) (lf 33737762475) (lf 33737762475)) (node (lf 59093705) (lf 7331836686534664) (lf 59093705) (lf 59093705)) (node (lf 66451179) (lf 8601228238968880) (lf 66451179) (lf 66451179))))) (node (node (node (node (lf 75397) (lf 65662190) (lf 8177093236006972) (lf 75397)) (node (lf 10280714512909316) (lf 27431573550) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 66419387) (lf 17345002118188) (lf 66419387) (lf 66419387)) (node (lf 113307) (lf 16239308625934) (lf 113307) (lf 113307))) (node (node (lf 52769417) (lf 210223) (lf 52769417) (lf 52769417)) (node (lf 6588487205) (lf 14596220692558) (lf 6588487205) (lf 6588487205)) (node (lf 5840189336398889988) (lf 8740317803096122) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 6909076073117716) (lf 30722629) (lf 30722629))) (node (node (lf 54878865) (lf 214357) (lf 54878865) (lf 54878865)) (node (lf 15449482771) (lf 8739899849088016) (lf 15449482771) (lf 15449482771)) (node (lf 54893253) (lf 14522665423892) (lf 54893253) (lf 54893253)) (node (lf 65918635) (lf 15968193531964) (lf 65918635) (lf 65918635))) (node (node (lf 79499) (lf 14590444349456) (lf 79499) (lf 79499)) (node (lf 21449081646104) (lf 6556821374921758) (lf 21449081646104) (lf 21449081646104)) (node (lf 15727897109) (lf 6624438387743752) (lf 15727897109) (lf 15727897109)) (node (lf 34022484709) (lf 7330466860392490) (lf 34022484709) (lf 34022484709)))) (node (node (node (lf 18092549) (lf 220075) (lf 18092549) (lf 18092549)) (node (lf 48057991) (lf 33874078774) (lf 48057991) (lf 48057991)) (node (lf 8740691487) (lf 33871655982) (lf 8740691487) (lf 8740691487)) (node (lf 66435797) (lf 8315213211259918) (lf 66435797) (lf 66435797))) (node (node (lf 74373) (lf 213303) (lf 74373) (lf 74373)) (node (lf 49636013) (lf 6554757911556112) (lf 49636013) (lf 49636013)) (node (lf 5876288089845695494) (lf 8740318608402496) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27577927) (lf 16789606033444) (lf 27577927) (lf 27577927))) (node (node (lf 18977856170500) (lf 197987) (lf 18977856170500) (lf 18977856170500)) (node (lf 49637029) (lf 17340433455128) (lf 49637029) (lf 49637029)) (node (lf 28105870991) (lf 16246159497252) (lf 28105870991) (lf 28105870991)) (node (lf 66443981) (lf 6485628801799204) (lf 66443981) (lf 66443981))) (node (node (lf 96917) (lf 14182424550424) (lf 96917) (lf 96917)) (node (lf 94873) (lf 7262020650440734) (lf 94873) (lf 94873)) (node (lf 60951) (lf 16789062871048) (lf 60951) (lf 60951)) (node (lf 127735) (lf 8386822664648746) (lf 127735) (lf 127735)))) (node (node (node (lf 18616839) (lf 205077) (lf 18616839) (lf 18616839)) (node (lf 61170341) (lf 13770118172736) (lf 61170341) (lf 61170341)) (node (lf 13219823971486) (lf 33887940654) (lf 13219823971486) (lf 13219823971486)) (node (lf 30256767136) (lf 8386544028643342) (lf 30256767136) (lf 30256767136))) (node (node (lf 27824824975) (lf 211265) (lf 27824824975) (lf 27824824975)) (node (lf 14910510631) (lf 8737563386861584) (lf 14910510631) (lf 14910510631)) (node (lf 5912387943877872648) (lf 17347426435148) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 24753131276360) (lf 13079559568426) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 14433815) (lf 205711) (lf 14433815) (lf 14433815)) (node (lf 16792833582244) (lf 7472301445513240) (lf 16792833582244) (lf 16792833582244)) (node (lf 10891858449) (lf 14523746509872) (lf 10891858449) (lf 10891858449)) (node (lf 62771921) (lf 7331015810904100) (lf 62771921) (lf 62771921))) (node (node (lf 13078217176214) (lf 15419376713758) (lf 13078217176214) (lf 13078217176214)) (node (lf 5660817894048293930) (lf 6767929488075820) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 31765077) (lf 7330462296989704) (lf 31765077) (lf 31765077)) (node (lf 31773241) (lf 8386548592046128) (lf 31773241) (lf 31773241)))) (node (node (node (lf 9804456457) (lf 199973) (lf 9804456457) (lf 9804456457)) (node (lf 14376786475) (lf 14595423774792) (lf 14376786475) (lf 14376786475)) (node (lf 25954181793) (lf 17345810049078) (lf 25954181793) (lf 25954181793)) (node (lf 118435) (lf 12253580518420) (lf 118435) (lf 118435))) (node (node (lf 18702447682062) (lf 214345) (lf 18702447682062) (lf 18702447682062)) (node (lf 8737020433) (lf 7894100523119632) (lf 8737020433) (lf 8737020433)) (node (lf 20748875) (lf 14311926571016) (lf 20748875) (lf 20748875)) (node (lf 65393353) (lf 16791216646192) (lf 65393353) (lf 65393353))) (node (node (lf 9857674860046344) (lf 13420736819216) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25683650215) (lf 11840968480798) (lf 25683650215) (lf 25683650215)) (node (lf 30253882001) (lf 16246164740152) (lf 30253882001) (lf 30253882001)) (node (lf 64875251) (lf 6204154091426854) (lf 64875251) (lf 64875251))) (node (node (lf 59081377) (lf 14044990838828) (lf 59081377) (lf 59081377)) (node (lf 8809175004828826) (lf 7472304129867820) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 56988313) (lf 8388192490790920) (lf 56988313) (lf 56988313)) (node (lf 128699) (lf 8316455798995000) (lf 128699) (lf 128699))))) (node (node (node (node (lf 75399) (lf 33619041470) (lf 8389848737566780) (lf 75399)) (node (lf 60119717) (lf 30115938350) (lf 60119717) (lf 60119717)) (node (lf 50690733) (lf 17347418046508) (lf 50690733) (lf 50690733)) (node (lf 128715) (lf 5992632319232014) (lf 128715) (lf 128715))) (node (node (lf 73355) (lf 198961) (lf 73355) (lf 73355)) (node (lf 14641550885) (lf 33876952654) (lf 14641550885) (lf 14641550885)) (node (lf 27567426181) (lf 7261750335934528) (lf 27567426181) (lf 27567426181)) (node (lf 64344805) (lf 11429486808100) (lf 64344805) (lf 64344805))) (node (node (lf 4938833749578622995) (lf 217431) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 10774259677545490) (lf 17350631944208) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 62241485) (lf 28363014180) (lf 62241485) (lf 62241485)) (node (lf 14656248365) (lf 14319999819844) (lf 14656248365) (lf 14656248365))) (node (node (lf 49102491) (lf 17061789074960) (lf 49102491) (lf 49102491)) (node (lf 50688695) (lf 6768202486936606) (lf 50688695) (lf 50688695)) (node (lf 6128983214411523092) (lf 11291504691208) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65399525) (lf 6626916852327466) (lf 65399525) (lf 65399525)))) (node (node (node (lf 70277) (lf 201993) (lf 70277) (lf 70277)) (node (lf 46485157) (lf 13770116599866) (lf 46485157) (lf 46485157)) (node (lf 8470158879) (lf 17068231524398) (lf 8470158879) (lf 8470158879)) (node (lf 129757) (lf 6626775655276558) (lf 129757) (lf 129757))) (node (node (lf 105093) (lf 201017) (lf 105093) (lf 105093)) (node (lf 6589011495) (lf 6062589015505936) (lf 6589011495) (lf 6589011495)) (node (lf 60661447) (lf 8739769926326344) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 12666705834022) (lf 64869095) (lf 64869095))) (node (node (lf 40184453) (lf 202089) (lf 40184453) (lf 40184453)) (node (lf 64317093) (lf 33862736920) (lf 64317093) (lf 64317093)) (node (lf 14321487285390) (lf 14526159816742) (lf 14321487285390) (lf 14321487285390)) (node (lf 122479) (lf 7330053738222628) (lf 122479) (lf 122479))) (node (node (lf 81439) (lf 33865674776) (lf 81439) (lf 81439)) (node (lf 33470902937) (lf 17344998448158) (lf 33470902937) (lf 33470902937)) (node (lf 126681) (lf 7329637663262728) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 8317828309491754) (lf 64874167) (lf 64874167)))) (node (node (node (lf 39654023) (lf 213273) (lf 39654023) (lf 39654023)) (node (lf 48587401) (lf 14182435036224) (lf 48587401) (lf 48587401)) (node (lf 17071677) (lf 17342320374838) (lf 17071677) (lf 17071677)) (node (lf 54887) (lf 8175712672446478) (lf 54887) (lf 54887))) (node (node (lf 7258857692533894) (lf 219457) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8468057615) (lf 13213483686928) (lf 8468057615) (lf 8468057615)) (node (lf 31327621829) (lf 17347426959438) (lf 31327621829) (lf 31327621829)) (node (lf 65393383) (lf 16240655521834) (lf 65393383) (lf 65393383))) (node (node (lf 40185479) (lf 200053) (lf 40185479) (lf 40185479)) (node (lf 16792833575060) (lf 7472851201331224) (lf 16792833575060) (lf 16792833575060)) (node (lf 11828556983734288) (lf 14317295280176) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 62247601) (lf 6697971986495524) (lf 62247601) (lf 62247601))) (node (node (lf 42286745) (lf 23128202284) (lf 42286745) (lf 42286745)) (node (lf 25416263339) (lf 8738254339730476) (lf 25416263339) (lf 25416263339)) (node (lf 25473561) (lf 7331012052807688) (lf 25473561) (lf 25473561)) (node (lf 17144231350456) (lf 7331292299425840) (lf 17144231350456) (lf 17144231350456)))) (node (node (node (lf 9293625259201030) (lf 208165) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 5370334616419582986) (lf 33875379784) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 13288409755808) (lf 7472306008916026) (lf 13288409755808) (lf 13288409755808)) (node (lf 124611) (lf 14315164835860) (lf 124611) (lf 124611))) (node (node (lf 42279567) (lf 215373) (lf 42279567) (lf 42279567)) (node (lf 20899323730960) (lf 7190825392963600) (lf 20899323730960) (lf 20899323730960)) (node (lf 54367883) (lf 16246152157192) (lf 54367883) (lf 54367883)) (node (lf 120427) (lf 14317583900722) (lf 120427) (lf 120427))) (node (node (lf 24872563337) (lf 21915261968) (lf 24872563337) (lf 24872563337)) (node (lf 33201942183) (lf 7189452882466846) (lf 33201942183) (lf 33201942183)) (node (lf 54891153) (lf 15971287879740) (lf 54891153) (lf 54891153)) (node (lf 65922739) (lf 6697147621204006) (lf 65922739) (lf 65922739))) (node (node (lf 7894515137982608) (lf 14594746656812) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740173357) (lf 7191378906877996) (lf 8740173357) (lf 8740173357)) (node (lf 47691) (lf 6202639041701902) (lf 47691) (lf 47691)) (node (lf 34023008957) (lf 7331843128985656) (lf 34023008957) (lf 34023008957)))))) (node (node (node (node (node (lf 9735) (lf 17419646122172) (lf 7331431348993084) (lf 9735)) (node (lf 84643) (lf 33868039724) (lf 84643) (lf 84643)) (node (lf 50690747) (lf 17344196808748) (lf 50690747) (lf 50690747)) (node (lf 63051) (lf 12116139991054) (lf 63051) (lf 63051))) (node (node (lf 27017941639) (lf 207143) (lf 27017941639) (lf 27017941639)) (node (lf 31590275755) (lf 14183643782220) (lf 31590275755) (lf 31590275755)) (node (lf 36419) (lf 7895068232945722) (lf 36419) (lf 36419)) (node (lf 28627557) (lf 6485626654315540) (lf 28627557) (lf 28627557))) (node (node (lf 23798817423) (lf 218447) (lf 23798817423) (lf 23798817423)) (node (lf 50684589) (lf 7895062595801104) (lf 50684589) (lf 50684589)) (node (lf 5984586550283113540) (lf 14522663851022) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 13493755480120) (lf 62773995) (lf 62773995))) (node (node (lf 7612490269928584) (lf 13216054804496) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8668436978551958) (lf 17340435027998) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 58963) (lf 16246167885892) (lf 58963) (lf 58963)) (node (lf 25579378755668) (lf 8175715893671974) (lf 25579378755668) (lf 25579378755668)))) (node (node (node (lf 99979) (lf 201607) (lf 8601235755161704) (lf 99979)) (node (lf 13838868007) (lf 13425310200886) (lf 13838868007) (lf 13838868007)) (node (lf 66419373) (lf 15417615608878) (lf 66419373) (lf 66419373)) (node (lf 25475661) (lf 6696457205206030) (lf 25475661) (lf 25475661))) (node (node (lf 44899979) (lf 197939) (lf 44899979) (lf 44899979)) (node (lf 14645746213) (lf 17072546181216) (lf 14645746213) (lf 14645746213)) (node (lf 7473132551373956) (lf 7262025213843520) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 12941315307556) (lf 62245541) (lf 62245541))) (node (node (lf 47003283) (lf 211297) (lf 47003283) (lf 47003283)) (node (lf 63796915) (lf 6415395885439000) (lf 63796915) (lf 63796915)) (node (lf 6020685853485732934) (lf 28369305660) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 25028545517612) (lf 16795511613520) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 79509) (lf 13423423281176) (lf 79509) (lf 79509)) (node (lf 33470902967) (lf 7190827272011806) (lf 33470902967) (lf 33470902967)) (node (lf 8600134121530516) (lf 12665894236168) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64342741) (lf 8316179042037802) (lf 64342741) (lf 64342741)))) (node (node (node (lf 84613) (lf 215313) (lf 84613) (lf 84613)) (node (lf 46485129) (lf 15418170064954) (lf 46485129) (lf 46485129)) (node (lf 50691771) (lf 33875333166) (lf 50691771) (lf 50691771)) (node (lf 25475665) (lf 8597100506931214) (lf 25475665) (lf 25475665))) (node (node (lf 10611335695) (lf 212283) (lf 10611335695) (lf 10611335695)) (node (lf 6589009423) (lf 6556132301101072) (lf 6589009423) (lf 6589009423)) (node (lf 14112034313) (lf 17345814767688) (lf 14112034313) (lf 14112034313)) (node (lf 60657319) (lf 15965240741926) (lf 60657319) (lf 60657319))) (node (node (lf 76421) (lf 200045) (lf 76421) (lf 76421)) (node (lf 64320165) (lf 6768201681630232) (lf 64320165) (lf 64320165)) (node (lf 10892384841) (lf 14525087119402) (lf 10892384841) (lf 10892384841)) (node (lf 62772943) (lf 6486041118662692) (lf 62772943) (lf 62772943))) (node (node (lf 5155429569463331854) (lf 13425303909406) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202774059) (lf 12804923350060) (lf 8202774059) (lf 8202774059)) (node (lf 126663) (lf 6626362533106696) (lf 126663) (lf 126663)) (node (lf 16271600233) (lf 8601227433662506) (lf 16271600233) (lf 16271600233)))) (node (node (node (lf 43855495) (lf 210207) (lf 43855495) (lf 43855495)) (node (lf 15967660887204) (lf 17068242825280) (lf 15967660887204) (lf 15967660887204)) (node (lf 17070649) (lf 17343125684278) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 8386956345506830) (lf 120549) (lf 120549))) (node (node (lf 74257) (lf 204101) (lf 74257) (lf 74257)) (node (lf 5444221935647476750) (lf 6767925729979408) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 8177645701663940) (lf 28364553770) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 12942925920304) (lf 61198025) (lf 61198025))) (node (node (lf 48053911) (lf 214393) (lf 48053911) (lf 48053911)) (node (lf 5588619561984091158) (lf 17344728438808) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105872017) (lf 14525089216562) (lf 28105872017) (lf 28105872017)) (node (lf 16386971771056) (lf 8386821859342372) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 30241275545) (lf 13217241782307) (lf 30241275545) (lf 30241275545)) (node (lf 25684694683) (lf 7471891813004332) (lf 25684694683) (lf 25684694683)) (node (lf 56994505) (lf 8316449356544008) (lf 56994505) (lf 56994505)) (node (lf 128635) (lf 8316592164207664) (lf 128635) (lf 128635))))) (node (node (node (node (lf 4650039322884967428) (lf 65924799) (lf 8176268602279996) (lf 4650039322884967428)) (node (lf 84517) (lf 25812566062) (lf 84517) (lf 84517)) (node (lf 96955) (lf 17344733681708) (lf 96955) (lf 96955)) (node (lf 113363) (lf 13490529536014) (lf 113363) (lf 113363))) (node (node (lf 40182409) (lf 203051) (lf 40182409) (lf 40182409)) (node (lf 8245948021818506) (lf 17069861826636) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 100933) (lf 17344737351738) (lf 100933) (lf 100933)) (node (lf 30726757) (lf 6626776460582932) (lf 30726757) (lf 30726757))) (node (node (lf 54862473) (lf 206161) (lf 54862473) (lf 54862473)) (node (lf 90769) (lf 8739762410133520) (lf 90769) (lf 90769)) (node (lf 54893259) (lf 16383592684558) (lf 54893259) (lf 54893259)) (node (lf 65920747) (lf 16792290388024) (lf 65920747) (lf 65920747))) (node (node (lf 15482395) (lf 14044983498768) (lf 15482395) (lf 15482395)) (node (lf 16257413687) (lf 15414394379294) (lf 16257413687) (lf 16257413687)) (node (lf 124627) (lf 16799551514734) (lf 124627) (lf 124627)) (node (lf 34021435093) (lf 6626779413372970) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 68101) (lf 207763) (lf 68101) (lf 68101)) (node (lf 10351220965000198) (lf 15419383005238) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740697631) (lf 14181197181998) (lf 8740697631) (lf 8740697631)) (node (lf 66437853) (lf 6626363338413070) (lf 66437853) (lf 66437853))) (node (node (lf 74379) (lf 207155) (lf 74379) (lf 74379)) (node (lf 45438629) (lf 33887979128) (lf 45438629) (lf 45438629)) (node (lf 101959) (lf 7895481355115584) (lf 101959) (lf 101959)) (node (lf 118375) (lf 15964972306468) (lf 118375) (lf 118375))) (node (node (lf 18969802318852) (lf 218465) (lf 18969802318852) (lf 18969802318852)) (node (lf 48588453) (lf 7470927055968280) (lf 48588453) (lf 48588453)) (node (lf 6020685853350202382) (lf 14522669618212) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66444005) (lf 5992772710976548) (lf 66444005) (lf 66444005))) (node (node (lf 58016405) (lf 13426107645976) (lf 58016405) (lf 58016405)) (node (lf 99001) (lf 17343119392798) (lf 99001) (lf 99001)) (node (lf 42567) (lf 14315161690120) (lf 42567) (lf 42567)) (node (lf 31254071) (lf 7331291494119466) (lf 31254071) (lf 31254071)))) (node (node (node (lf 69127) (lf 210195) (lf 69127) (lf 69127)) (node (lf 61165193) (lf 33871709754) (lf 61165193) (lf 61165193)) (node (lf 50165431) (lf 17070915889198) (lf 50165431) (lf 50165431)) (node (lf 30256771280) (lf 6627325411094542) (lf 30256771280) (lf 30256771280))) (node (node (lf 10615537167) (lf 205117) (lf 10615537167) (lf 10615537167)) (node (lf 14911036943) (lf 7259819748120592) (lf 14911036943) (lf 14911036943)) (node (lf 14114132489) (lf 7895482965728332) (lf 14114132489) (lf 14114132489)) (node (lf 16267921993) (lf 12254925841450) (lf 16267921993) (lf 16267921993))) (node (node (lf 8139287) (lf 209261) (lf 8139287) (lf 8139287)) (node (lf 64322197) (lf 8738526533284888) (lf 64322197) (lf 64322197)) (node (lf 10892382737) (lf 16246161070122) (lf 10892382737) (lf 10892382737)) (node (lf 62773993) (lf 8174890991509540) (lf 62773993) (lf 62773993))) (node (node (lf 25677346447) (lf 13770109259806) (lf 25677346447) (lf 25677346447)) (node (lf 16524801579) (lf 17065547160620) (lf 16524801579) (lf 16524801579)) (node (lf 111193) (lf 8315212405953544) (lf 111193) (lf 111193)) (node (lf 31779433) (lf 6908804953305136) (lf 31779433) (lf 31779433)))) (node (node (node (lf 3359904263) (lf 218399) (lf 3359904263) (lf 3359904263)) (node (lf 15967660886152) (lf 14045667956808) (lf 15967660886152) (lf 15967660886152)) (node (lf 25954187953) (lf 17344736303158) (lf 25954187953) (lf 25954187953)) (node (lf 120551) (lf 11428946791444) (lf 120551) (lf 120551))) (node (node (lf 10884489737) (lf 209223) (lf 10884489737) (lf 10884489737)) (node (lf 8737021485) (lf 6768200607888400) (lf 8737021485) (lf 8737021485)) (node (lf 8177645701663880) (lf 14523736024072) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481411273) (lf 15966582919216) (lf 33481411273) (lf 33481411273))) (node (node (lf 3361483273) (lf 213919) (lf 3361483273) (lf 3361483273)) (node (lf 25684176551) (lf 17345802184728) (lf 25684176551) (lf 25684176551)) (node (lf 30253882057) (lf 14525090789432) (lf 30253882057) (lf 30253882057)) (node (lf 124531) (lf 8319476771639332) (lf 124531) (lf 124531))) (node (node (lf 59064985) (lf 13767023562796) (lf 59064985) (lf 59064985)) (node (lf 6697975103968410) (lf 7050091661656108) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 65389273) (lf 8316999112361992) (lf 65389273) (lf 65389273)) (node (lf 66451131) (lf 6909080904955960) (lf 66451131) (lf 66451131))))) (node (node (node (node (lf 83589) (lf 65662142) (lf 8317830725410876) (lf 83589)) (node (lf 20079518696452) (lf 27691621422) (lf 20079518696452) (lf 20079518696452)) (node (lf 50690733) (lf 7895890987624492) (lf 50690733) (lf 50690733)) (node (lf 108235) (lf 16376747580430) (lf 108235) (lf 108235))) (node (node (lf 7047339141565572) (lf 213295) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149547) (lf 14596229081166) (lf 8200149547) (lf 8200149547)) (node (lf 5840189336935760900) (lf 17345811097658) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722597) (lf 7331288541329428) (lf 30722597) (lf 30722597))) (node (node (lf 7330465535302792) (lf 217429) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 10770410849977362) (lf 17344994778128) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 62235341) (lf 14523470733332) (lf 62235341) (lf 62235341)) (node (lf 61707947) (lf 16243071440956) (lf 61707947) (lf 61707947))) (node (node (lf 95899) (lf 14594739316752) (lf 95899) (lf 95899)) (node (lf 21456599675446) (lf 6767927609027614) (lf 21456599675446) (lf 21456599675446)) (node (lf 15725791765) (lf 7328125834763272) (lf 15725791765) (lf 15725791765)) (node (lf 34022484693) (lf 8174891796815914) (lf 34022484693) (lf 34022484693)))) (node (node (node (lf 9710085) (lf 222127) (lf 9710085) (lf 9710085)) (node (lf 60649127) (lf 13219146793018) (lf 60649127) (lf 60649127)) (node (lf 8471211567) (lf 13769684058158) (lf 8471211567) (lf 8471211567)) (node (lf 113365) (lf 8385581955961870) (lf 113365) (lf 113365))) (node (node (lf 88721) (lf 214327) (lf 88721) (lf 88721)) (node (lf 62218925) (lf 7188076613873680) (lf 62218925) (lf 62218925)) (node (lf 54366919) (lf 17345812670528) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 11704633152550) (lf 27577895) (lf 27577895))) (node (node (lf 40184467) (lf 204131) (lf 40184467) (lf 40184467)) (node (lf 49637013) (lf 12527360039960) (lf 49637013) (lf 49637013)) (node (lf 32132931215) (lf 14522670142502) (lf 32132931215) (lf 32132931215)) (node (lf 66443949) (lf 6626366291203108) (lf 66443949) (lf 66443949))) (node (node (lf 113301) (lf 14594741413912) (lf 113301) (lf 113301)) (node (lf 127673) (lf 17344730011678) (lf 127673) (lf 127673)) (node (lf 6165082517612825622) (lf 5992631513925640) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400551) (lf 8597928898754602) (lf 65400551) (lf 65400551)))) (node (node (node (lf 10231303) (lf 206101) (lf 10231303) (lf 10231303)) (node (lf 48581257) (lf 14044585826368) (lf 48581257) (lf 48581257)) (node (lf 98881) (lf 6768205708162102) (lf 98881) (lf 98881)) (node (lf 30255718560) (lf 6697969033705486) (lf 30255718560) (lf 30255718560))) (node (node (lf 27824823947) (lf 213313) (lf 27824823947) (lf 27824823947)) (node (lf 8468059663) (lf 17340431357968) (lf 8468059663) (lf 8468059663)) (node (lf 5912387943877871624) (lf 17350647672908) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12674634408839240) (lf 13491876431914) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 14429703) (lf 209263) (lf 14429703) (lf 14429703)) (node (lf 16792833582228) (lf 8738938850148376) (lf 16792833582228) (lf 16792833582228)) (node (lf 13040392721) (lf 14524551819312) (lf 13040392721) (lf 13040392721)) (node (lf 62771889) (lf 8175440747327524) (lf 62771889) (lf 62771889))) (node (node (lf 13078217176206) (lf 17068644167710) (lf 13078217176206) (lf 13078217176206)) (node (lf 5660817894048289818) (lf 7049404466883628) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23374361) (lf 8315624722817032) (lf 23374361) (lf 23374361)) (node (lf 6777679273082794040) (lf 8597654826151984) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 9290325648739332) (lf 202021) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 7931188747) (lf 15420049113160) (lf 7931188747) (lf 7931188747)) (node (lf 25952608929) (lf 17347420667958) (lf 25952608929) (lf 25952608929)) (node (lf 124651) (lf 12665897381908) (lf 124651) (lf 124651))) (node (node (lf 9575653213215752) (lf 216393) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 10700453750265872) (lf 8738525459543056) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 54368971) (lf 14527762571272) (lf 54368971) (lf 54368971)) (node (lf 127721) (lf 12668316446770) (lf 127721) (lf 127721))) (node (node (lf 9857679021583380) (lf 13421542128656) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25683650199) (lf 6415396690745374) (lf 25683650199) (lf 25683650199)) (node (lf 54893201) (lf 16383603694648) (lf 54893201) (lf 54893201)) (node (lf 65923827) (lf 6626366559638566) (lf 65923827) (lf 65923827))) (node (node (lf 25946305169) (lf 14179340426284) (lf 25946305169) (lf 25946305169)) (node (lf 8809037429298330) (lf 7894516598079532) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 65385113) (lf 8599298724896776) (lf 65385113) (lf 65385113)) (node (lf 65922747) (lf 8386824543696952) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 83591) (lf 31769153) (lf 8600954971672636) (lf 83591)) (node (lf 84613) (lf 33328787502) (lf 84613) (lf 84613)) (node (lf 66421437) (lf 17350639284268) (lf 66421437) (lf 66421437)) (node (lf 104091) (lf 6625951021549582) (lf 104091) (lf 104091))) (node (node (lf 79499) (lf 201009) (lf 79499) (lf 79499)) (node (lf 14645746219) (lf 33876969038) (lf 14645746219) (lf 14645746219)) (node (lf 30791799493) (lf 7472856570040384) (lf 30791799493) (lf 30791799493)) (node (lf 61196997) (lf 11704364717092) (lf 61196997) (lf 61196997))) (node (node (lf 39660179) (lf 221527) (lf 39660179) (lf 39660179)) (node (lf 49114803) (lf 6062590089247768) (lf 49114803) (lf 49114803)) (node (lf 8318658068976836) (lf 28364587050) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 25028547102796) (lf 15969267273796) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 49100435) (lf 17068640497680) (lf 49100435) (lf 49100435)) (node (lf 94903) (lf 7894102402167838) (lf 94903) (lf 94903)) (node (lf 32940337861) (lf 11428943645704) (lf 32940337861) (lf 32940337861)) (node (lf 65399509) (lf 6627329169190954) (lf 65399509) (lf 65399509)))) (node (node (node (lf 39129733) (lf 204041) (lf 39129733) (lf 39129733)) (node (lf 48582309) (lf 14044994508858) (lf 48582309) (lf 48582309)) (node (lf 11193036841708590) (lf 33873231918) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 49759) (lf 6697144399978510) (lf 49759) (lf 49759))) (node (node (lf 105133) (lf 202041) (lf 105133) (lf 105133)) (node (lf 8468586027) (lf 6766276462525456) (lf 8468586027) (lf 8468586027)) (node (lf 54365831) (lf 17344741021768) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 12941583743014) (lf 61198023) (lf 61198023))) (node (node (lf 78485) (lf 204137) (lf 78485) (lf 78485)) (node (lf 49640101) (lf 6556820569615384) (lf 49640101) (lf 49640101)) (node (lf 16383207117966) (lf 15971282112550) (lf 16383207117966) (lf 16383207117966)) (node (lf 25166254492750) (lf 8174478674646052) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 10069194215795726) (lf 33874063384) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 65368729) (lf 17345803757598) (lf 65368729) (lf 65368729)) (node (lf 111255) (lf 8314800089090056) (lf 111255) (lf 111255)) (node (lf 126695) (lf 8599303288299562) (lf 126695) (lf 126695)))) (node (node (node (lf 43848327) (lf 214297) (lf 43848327) (lf 43848327)) (node (lf 61174449) (lf 14594341644352) (lf 61174449) (lf 61174449)) (node (lf 8740696625) (lf 7050093003833398) (lf 8740696625) (lf 8740696625)) (node (lf 58983) (lf 8316450161850382) (lf 58983) (lf 58983))) (node (node (lf 14175577117830) (lf 222127) (lf 14175577117830) (lf 14175577117830)) (node (lf 14914706983) (lf 14038120553488) (lf 14914706983) (lf 14914706983)) (node (lf 28104297097) (lf 17350648197198) (lf 28104297097) (lf 28104297097)) (node (lf 61198025) (lf 16378094476330) (lf 61198025) (lf 61198025))) (node (node (lf 48050839) (lf 205173) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 8739488605966360) (lf 93751) (lf 93751)) (node (lf 11828556983210000) (lf 15971284734000) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 62235313) (lf 6909078220601380) (lf 62235313) (lf 62235313))) (node (node (lf 42286737) (lf 26217569324) (lf 42286737) (lf 42286737)) (node (lf 25416263323) (lf 17341780880428) (lf 25416263323) (lf 25416263323)) (node (lf 31765065) (lf 8597649457442824) (lf 31765065) (lf 31765065)) (node (lf 17144231342264) (lf 8175717235849264) (lf 17144231342264) (lf 17144231342264)))) (node (node (node (lf 9293625259201028) (lf 197927) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 5372024291182269986) (lf 33875396168) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 13288409751712) (lf 8738943413551162) (lf 13288409751712) (lf 13288409751712)) (node (lf 124579) (lf 15964432289812) (lf 124579) (lf 124579))) (node (node (lf 46473871) (lf 216397) (lf 46473871) (lf 46473871)) (node (lf 20899323729936) (lf 7261194137665552) (lf 20899323729936) (lf 20899323729936)) (node (lf 8247326714725514) (lf 16795907975176) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 15966851354674) (lf 29153899) (lf 29153899))) (node (node (lf 6484940155332744) (lf 26210229264) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 6697699689188502) (lf 7259821627168798) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59089553) (lf 16246165788732) (lf 59089553) (lf 59089553)) (node (lf 8813030826419378) (lf 6627328632320038) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18979) (lf 15416291016748) (lf 18979) (lf 18979)) (node (lf 21723960603692) (lf 7261747651579948) (lf 21723960603692) (lf 21723960603692)) (node (lf 47643) (lf 6624851509913614) (lf 47643) (lf 47643)) (node (lf 34021432029) (lf 8177092699136056) (lf 34021432029) (lf 34021432029)))))) (node (node (node (node (node (lf 34311) (lf 17419644025020) (lf 8316593774820412) (lf 34311)) (node (lf 85667) (lf 33874073644) (lf 85667) (lf 85667)) (node (lf 25953662637) (lf 7262022529488940) (lf 25953662637) (lf 25953662637)) (node (lf 38427) (lf 12665895809038) (lf 38427) (lf 38427))) (node (node (lf 52761223) (lf 208167) (lf 52761223) (lf 52761223)) (node (lf 12804953031818) (lf 14595952257100) (lf 12804953031818) (lf 12804953031818)) (node (lf 101059) (lf 8739493169369146) (lf 101059) (lf 101059)) (node (lf 30724709) (lf 6626364143719444) (lf 30724709) (lf 30724709))) (node (node (lf 28093784719) (lf 221519) (lf 28093784719) (lf 28093784719)) (node (lf 46488209) (lf 8739487532224528) (lf 46488209) (lf 46488209)) (node (lf 11687544482993220) (lf 14523469160462) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65919723) (lf 14318389207096) (lf 65919723) (lf 65919723))) (node (node (lf 7612490269927560) (lf 13426105548816) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 8668436843023510) (lf 12528165346334) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42515) (lf 16795923703876) (lf 42515) (lf 42515)) (node (lf 25579782195284) (lf 8316453383075878) (lf 25579782195284) (lf 25579782195284)))) (node (node (node (lf 83603) (lf 203659) (lf 83603) (lf 83603)) (node (lf 13838863879) (lf 13218609922102) (lf 13838863879) (lf 13838863879)) (node (lf 97855) (lf 17066889341998) (lf 97855) (lf 97855)) (node (lf 24422989) (lf 8385307078052878) (lf 24422989) (lf 24422989))) (node (node (lf 53288587) (lf 199987) (lf 53288587) (lf 53288587)) (node (lf 10562741395806762) (lf 33881671264) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 8036082504795268) (lf 8739768852584512) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 13078754262052) (lf 64342725) (lf 64342725))) (node (node (lf 7400970914441363) (lf 213345) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 63792787) (lf 6556133374842904) (lf 63792787) (lf 63792787)) (node (lf 6020121941324106766) (lf 28371402820) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66444011) (lf 16248977021032) (lf 66444011) (lf 66444011))) (node (node (lf 96923) (lf 26212326424) (lf 96923) (lf 96923)) (node (lf 48590489) (lf 7261196016713758) (lf 48590489) (lf 48590489)) (node (lf 8600133718083732) (lf 12940772145160) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8883537143515348) (lf 8597654020845610) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 100997) (lf 216337) (lf 100997) (lf 100997)) (node (lf 61170343) (lf 15419384053818) (lf 61170343) (lf 61170343)) (node (lf 25954184863) (lf 14183613110318) (lf 25954184863) (lf 25954184863)) (node (lf 12391577405141072) (lf 6626913094231054) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 10615529999) (lf 198973) (lf 10615529999) (lf 10615529999)) (node (lf 14911036967) (lf 6767238535206928) (lf 14911036967) (lf 14911036967)) (node (lf 14114132549) (lf 17347425386568) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 16377557605414) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 55913093) (lf 203117) (lf 55913093) (lf 55913093)) (node (lf 64320149) (lf 7049676660438040) (lf 64320149) (lf 64320149)) (node (lf 13040393805) (lf 14526160865322) (lf 13040393805) (lf 13040393805)) (node (lf 122599) (lf 6626778608066596) (lf 122599) (lf 122599))) (node (node (lf 25677872795) (lf 13216058474526) (lf 25677872795) (lf 25677872795)) (node (lf 8202774043) (lf 13217241783340) (lf 8202774043) (lf 8202774043)) (node (lf 102039) (lf 6907837511914504) (lf 102039) (lf 102039)) (node (lf 16271600185) (lf 6626917657633840) (lf 16271600185) (lf 16271600185)))) (node (node (node (lf 52252295) (lf 213279) (lf 52252295) (lf 52252295)) (node (lf 15966584522888) (lf 17068653080640) (lf 15966584522888) (lf 15966584522888)) (node (lf 17070641) (lf 7895067696074806) (lf 17070641) (lf 17070641)) (node (lf 124645) (lf 7331837491841038) (lf 124645) (lf 124645))) (node (node (lf 6581132809) (lf 206149) (lf 6581132809) (lf 6581132809)) (node (lf 5444222897855681550) (lf 7190138198191120) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 7614145052117128) (lf 14522125405192) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65393381) (lf 13080364874800) (lf 65393381) (lf 65393381))) (node (node (lf 48049799) (lf 215971) (lf 48049799) (lf 48049799)) (node (lf 5588619561984085014) (lf 8739900922829848) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59089615) (lf 14526162962482) (lf 59089615) (lf 59089615)) (node (lf 32005791920) (lf 8597928093448228) (lf 32005791920) (lf 32005791920))) (node (node (lf 30249665183) (lf 13217267744812) (lf 30249665183) (lf 30249665183)) (node (lf 33738815147) (lf 7894104281216044) (lf 33738815147) (lf 33738815147)) (node (lf 65385173) (lf 8386818101245960) (lf 65385173) (lf 65385173)) (node (lf 129787) (lf 8319478382252080) (lf 129787) (lf 129787))))) (node (node (node (node (lf 69253) (lf 65920703) (lf 8317006091683900) (lf 69253)) (node (lf 20072002503684) (lf 26222821422) (lf 20072002503684) (lf 20072002503684)) (node (lf 66419387) (lf 7473266202549292) (lf 66419387) (lf 66419387)) (node (lf 113355) (lf 14315163262990) (lf 113355) (lf 113355))) (node (node (lf 27017945737) (lf 208171) (lf 27017945737) (lf 27017945737)) (node (lf 16105366963338) (lf 33876428364) (lf 16105366963338) (lf 16105366963338)) (node (lf 11428729413) (lf 8739905486232634) (lf 11428729413) (lf 11428729413)) (node (lf 28625477) (lf 8315626333429780) (lf 28625477) (lf 28625477))) (node (node (lf 46482065) (lf 211285) (lf 46482065) (lf 46482065)) (node (lf 50684561) (lf 17344726341648) (lf 50684561) (lf 50684561)) (node (lf 53843653) (lf 16795909548046) (lf 53843653) (lf 53843653)) (node (lf 62772939) (lf 13494292351036) (lf 62772939) (lf 62772939))) (node (node (lf 81563) (lf 14178127485968) (lf 81563) (lf 81563)) (node (lf 16255315481) (lf 17063668112414) (lf 16255315481) (lf 16255315481)) (node (lf 108179) (lf 11014210853896) (lf 108179) (lf 108179)) (node (lf 66448115) (lf 6697148158074922) (lf 66448115) (lf 66448115)))) (node (node (node (lf 5509637) (lf 208131) (lf 5509637) (lf 5509637)) (node (lf 10351222038742022) (lf 17068650459190) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740695599) (lf 15418152481838) (lf 8740695599) (lf 8740695599)) (node (lf 115421) (lf 6907838317220878) (lf 115421) (lf 115421))) (node (node (lf 88715) (lf 208179) (lf 88715) (lf 88715)) (node (lf 62216875) (lf 6062176698642448) (lf 62216875) (lf 62216875)) (node (lf 20746823) (lf 8739906291539008) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 16239850215460) (lf 29151847) (lf 29151847))) (node (node (lf 9716662359303172) (lf 220075) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 48588437) (lf 7893139524179992) (lf 48588437) (lf 48588437)) (node (lf 32132931275) (lf 14523474927652) (lf 32132931275) (lf 32132931275)) (node (lf 62245581) (lf 6626091413294116) (lf 62245581) (lf 62245581))) (node (node (lf 96929) (lf 13770107686936) (lf 96929) (lf 96929)) (node (lf 50688665) (lf 8739489411272734) (lf 50688665) (lf 50688665)) (node (lf 60999) (lf 15964429144072) (lf 60999) (lf 60999)) (node (lf 31247927) (lf 8175716430542890) (lf 31247927) (lf 31247927)))) (node (node (node (lf 3936775) (lf 198933) (lf 3936775) (lf 3936775)) (node (lf 48587429) (lf 33874080826) (lf 48587429) (lf 48587429)) (node (lf 50165407) (lf 33878485038) (lf 50165407) (lf 50165407)) (node (lf 15491466895520) (lf 6697694155796494) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 21378702987) (lf 197951) (lf 21378702987) (lf 21378702987)) (node (lf 8468059687) (lf 7470925982226448) (lf 8468059687) (lf 8468059687)) (node (lf 5912387943877872708) (lf 17345010506828) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674634408839240) (lf 12667242704938) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 6565383) (lf 197999) (lf 6565383) (lf 6565383)) (node (lf 64309909) (lf 17342312510488) (lf 64309909) (lf 64309909)) (node (lf 13040393745) (lf 16383600024618) (lf 13040393745) (lf 13040393745)) (node (lf 62773969) (lf 8315628480913444) (lf 62773969) (lf 62773969))) (node (node (lf 25677344399) (lf 14044987168798) (lf 25677344399) (lf 25677344399)) (node (lf 8471209515) (lf 33867979820) (lf 8471209515) (lf 8471209515)) (node (lf 25473621) (lf 6486037360566280) (lf 25473621) (lf 25473621)) (node (lf 31779385) (lf 8175442357940272) (lf 31779385) (lf 31779385)))) (node (node (node (lf 9802355207) (lf 220447) (lf 9802355207) (lf 9802355207)) (node (lf 7931189803) (lf 14183098522696) (lf 7931189803) (lf 7931189803)) (node (lf 25954185905) (lf 7895480012938294) (lf 25954185905) (lf 25954185905)) (node (lf 124647) (lf 11703824700436) (lf 124647) (lf 124647))) (node (node (lf 18698144586760) (lf 211273) (lf 18698144586760) (lf 18698144586760)) (node (lf 6589012497) (lf 7190413076100112) (lf 6589012497) (lf 6589012497)) (node (lf 8177645701662856) (lf 14524541333512) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65393381) (lf 16241460828208) (lf 65393381) (lf 65393381))) (node (node (lf 7656974857) (lf 211867) (lf 7656974857) (lf 7656974857)) (node (lf 25684176535) (lf 17347412803608) (lf 25684176535) (lf 25684176535)) (node (lf 54893257) (lf 14526164535352) (lf 54893257) (lf 54893257)) (node (lf 31255155) (lf 8390120394250276) (lf 31255155) (lf 31255155))) (node (node (lf 50676369) (lf 13770112929836) (lf 50676369) (lf 50676369)) (node (lf 8809175004832938) (lf 7190829151060012) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 59093657) (lf 8177086256685064) (lf 59093657) (lf 59093657)) (node (lf 128755) (lf 7331293373167672) (lf 128755) (lf 128755))))) (node (node (node (node (lf 99973) (lf 65658046) (lf 8388199470112828) (lf 99973)) (node (lf 10280714512909316) (lf 27700010030) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 99005) (lf 8740315924047916) (lf 99005) (lf 99005)) (node (lf 128723) (lf 16789064443918) (lf 128723) (lf 128723))) (node (node (lf 71179) (lf 216367) (lf 71179) (lf 71179)) (node (lf 14642600491) (lf 15420862808142) (lf 14642600491) (lf 14642600491)) (node (lf 28642218693) (lf 17347421716538) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 8386819711858708) (lf 26511909) (lf 26511909))) (node (node (lf 75283) (lf 210263) (lf 75283) (lf 75283)) (node (lf 10774259678340642) (lf 17345800087568) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 58038981) (lf 14525081352212) (lf 58038981) (lf 58038981)) (node (lf 8812479994762410) (lf 16380510395452) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41760403) (lf 15419373043728) (lf 41760403) (lf 41760403)) (node (lf 21456597838872) (lf 7893827524258846) (lf 21456597838872) (lf 21456597838872)) (node (lf 6128983214411523140) (lf 11015016163336) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66450165) (lf 8315629286219818) (lf 66450165) (lf 66450165)))) (node (node (node (lf 18098693) (lf 198921) (lf 18098693) (lf 18098693)) (node (lf 60640903) (lf 13426116558906) (lf 60640903) (lf 60640903)) (node (lf 8471211551) (lf 14182002491438) (lf 8471211551) (lf 8471211551)) (node (lf 66435789) (lf 8596688190067726) (lf 66435789) (lf 66435789))) (node (node (lf 105105) (lf 219447) (lf 105105) (lf 105105)) (node (lf 62216869) (lf 8736188997316624) (lf 62216869) (lf 62216869)) (node (lf 60658375) (lf 17347423289408) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 12116950016038) (lf 29150759) (lf 29150759))) (node (node (lf 76435) (lf 199017) (lf 76435) (lf 76435)) (node (lf 64322227) (lf 14176633773080) (lf 64322227) (lf 64322227)) (node (lf 32132404879) (lf 14523475451942) (lf 32132404879) (lf 32132404879)) (node (lf 62233261) (lf 6696735035905060) (lf 62233261) (lf 62233261))) (node (node (lf 113341) (lf 15419375140888) (lf 113341) (lf 113341)) (node (lf 65368729) (lf 7895476791712798) (lf 65368729) (lf 65368729)) (node (lf 111315) (lf 6203737748031496) (lf 111315) (lf 111315)) (node (lf 65400503) (lf 8316591358901290) (lf 65400503) (lf 65400503)))) (node (node (node (lf 10235399) (lf 208149) (lf 10235399) (lf 10235399)) (node (lf 61174437) (lf 14044996081728) (lf 61174437) (lf 61174437)) (node (lf 8740698681) (lf 7894105623393334) (lf 8740698681) (lf 8740698681)) (node (lf 52837) (lf 6909075267811342) (lf 52837) (lf 52837))) (node (node (lf 27824823943) (lf 215361) (lf 27824823943) (lf 27824823943)) (node (lf 14914706987) (lf 12526286298128) (lf 14914706987) (lf 14914706987)) (node (lf 28104298121) (lf 8740320487450702) (lf 28104298121) (lf 28104298121)) (node (lf 24755145329736) (lf 14316510158890) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 40185491) (lf 218023) (lf 40185491) (lf 40185491)) (node (lf 16792295131284) (lf 17343117819928) (lf 16792295131284) (lf 16792295131284)) (node (lf 13040390673) (lf 14525088692272) (lf 13040390673) (lf 13040390673)) (node (lf 62759601) (lf 8316178236731428) (lf 62759601) (lf 62759601))) (node (node (lf 13078217174158) (lf 33865677854) (lf 13078217174158) (lf 13078217174158)) (node (lf 25685227187) (lf 7260510700989484) (lf 25685227187) (lf 25685227187)) (node (lf 25473609) (lf 7330599735944200) (lf 25473609) (lf 25473609)) (node (lf 33484559065) (lf 6697973597108272) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 9293624183622660) (lf 204069) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 14376787499) (lf 15420057501768) (lf 14376787499) (lf 14376787499)) (node (lf 6803665794982048) (lf 17350641905718) (lf 6803665794982048) (lf 6803665794982048)) (node (lf 120515) (lf 12940775290900) (lf 120515) (lf 120515))) (node (node (lf 18702447682056) (lf 211277) (lf 18702447682056) (lf 18702447682056)) (node (lf 20899323730988) (lf 17342310413328) (lf 20899323730988) (lf 20899323730988)) (node (lf 61709003) (lf 14311929716744) (lf 61709003) (lf 61709003)) (node (lf 119497) (lf 12943194355762) (lf 119497) (lf 119497))) (node (node (lf 9857679021583368) (lf 11841665259536) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 24608853655) (lf 6767240414255134) (lf 24608853655) (lf 24608853655)) (node (lf 59089609) (lf 14526165583932) (lf 59089609) (lf 59089609)) (node (lf 64349875) (lf 8315216432485414) (lf 64349875) (lf 64349875))) (node (node (lf 30241272465) (lf 14182429793324) (lf 30241272465) (lf 30241272465)) (node (lf 8809174868251802) (lf 8738941534502956) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 8741146621743256) (lf 8319473013542920) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 65918651) (lf 8597930777802808) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 99975) (lf 197891) (lf 8390123615475772) (lf 99975)) (node (lf 117413) (lf 33337176110) (lf 117413) (lf 117413)) (node (lf 96941) (lf 12806265531438) (lf 96941) (lf 96941)) (node (lf 128667) (lf 7329638468569102) (lf 128667) (lf 128667))) (node (node (lf 87691) (lf 203057) (lf 87691) (lf 87691)) (node (lf 8200149541) (lf 17070935568468) (lf 8200149541) (lf 8200149541)) (node (lf 28641168005) (lf 7895069038252096) (lf 28641168005) (lf 28641168005)) (node (lf 61196965) (lf 12116681580580) (lf 61196965) (lf 61196965))) (node (node (lf 40708755) (lf 210267) (lf 40708755) (lf 40708755)) (node (lf 48064147) (lf 10878090492952) (lf 48064147) (lf 48064147)) (node (lf 106063) (lf 28366159920) (lf 106063) (lf 106063)) (node (lf 25028547102764) (lf 16244145182788) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 49100427) (lf 33865670672) (lf 49100427) (lf 49100427)) (node (lf 48590489) (lf 8738527338591262) (lf 48590489) (lf 48590489)) (node (lf 32939281045) (lf 11703821554696) (lf 32939281045) (lf 32939281045)) (node (lf 34021427925) (lf 6908804147998762) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 43324037) (lf 206089) (lf 43324037) (lf 43324037)) (node (lf 43862665) (lf 14181219474490) (lf 43862665) (lf 43862665)) (node (lf 11192967450090526) (lf 14045636759598) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 48719) (lf 6908250634084366) (lf 48719) (lf 48719))) (node (node (lf 14041896522884) (lf 205113) (lf 14041896522884) (lf 14041896522884)) (node (lf 6589011471) (lf 8736601314180112) (lf 6589011471) (lf 6589011471)) (node (lf 8106588688450694) (lf 7895482428857416) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 13079022697510) (lf 61197991) (lf 61197991))) (node (node (lf 55915157) (lf 207209) (lf 55915157) (lf 55915157)) (node (lf 49640085) (lf 7049401782529048) (lf 49640085) (lf 49640085)) (node (lf 16383207115918) (lf 14523476500522) (lf 16383207115918) (lf 16383207115918)) (node (lf 25166254492718) (lf 8315216164049956) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 10069198377858070) (lf 11841668929566) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 95803) (lf 17347414376478) (lf 95803) (lf 95803)) (node (lf 108231) (lf 6626087655197704) (lf 108231) (lf 108231)) (node (lf 126647) (lf 8319477576945706) (lf 126647) (lf 126647)))) (node (node (node (lf 52236935) (lf 217369) (lf 52236935) (lf 52236935)) (node (lf 61170313) (lf 14594751899712) (lf 61170313) (lf 61170313)) (node (lf 17071673) (lf 7261199237939254) (lf 17071673) (lf 17071673)) (node (lf 58987) (lf 8386818906552334) (lf 58987) (lf 58987))) (node (node (lf 14177456430730) (lf 198981) (lf 14177456430730) (lf 14177456430730)) (node (lf 14910508559) (lf 15412515331088) (lf 14910508559) (lf 14910508559)) (node (lf 31325522569) (lf 17347428532308) (lf 31325522569) (lf 31325522569)) (node (lf 119527) (lf 16790411339818) (lf 119527) (lf 119527))) (node (node (lf 41758355) (lf 207221) (lf 41758355) (lf 41758355)) (node (lf 7664854567) (lf 17344191565848) (lf 7664854567) (lf 7664854567)) (node (lf 28105874121) (lf 16246162642992) (lf 28105874121) (lf 28105874121)) (node (lf 61186737) (lf 7331290688813092) (lf 61186737) (lf 61186737))) (node (node (lf 50676383) (lf 12530072972332) (lf 50676383) (lf 50676383)) (node (lf 25684698795) (lf 6768204365984812) (lf 25684698795) (lf 25684698795)) (node (lf 23368217) (lf 6909074462504968) (lf 23368217) (lf 23368217)) (node (lf 8777846451450040) (lf 8316454725253168) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 38081159) (lf 200999) (lf 38081159) (lf 38081159)) (node (lf 5372023466279846922) (lf 14183613110307) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 13288408703136) (lf 17343126732858) (lf 13288408703136) (lf 13288408703136)) (node (lf 100003) (lf 16239310198804) (lf 100003) (lf 100003))) (node (node (lf 54862479) (lf 210255) (lf 54862479) (lf 54862479)) (node (lf 50684589) (lf 8738937776406544) (lf 50684589) (lf 50684589)) (node (lf 105037) (lf 14519711049742) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 16241729263666) (lf 28628523) (lf 28628523))) (node (node (lf 7610840062175368) (lf 12528860032016) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8668436978558118) (lf 7470927861274654) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 7895689420968080) (lf 16383604743228) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 125557) (lf 6697972254930982) (lf 125557) (lf 125557))) (node (node (lf 20003) (lf 15419380383788) (lf 20003) (lf 20003)) (node (lf 21723960603692) (lf 7472853885685804) (lf 21723960603692) (lf 21723960603692)) (node (lf 48667) (lf 11291506264078) (lf 48667) (lf 48667)) (node (lf 34021423805) (lf 8599305167347768) (lf 34021423805) (lf 34021423805)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6eb86766fa8f9e37a97993b2d03e00647b30039b920e79ba619e865a6f0a0ca6eb400f0039bb60e79ba63b288ba6f488c66f087b210c840a431c13e1434ecb04f90c66e0848210c839e10285163858e223b250c74319bd210c800e6ed840a84686be6eb87be14390c66f4800e6eda11a1af9bae1ef86ba10c840a010865233a8511846c13e4319bd210ca1ea0e79ba6102850e1458e226f9858e5e388825e1526b1e09be1455c0c21458cda11c50c704f90c641090fa455843287851570039bb60e79ba63858e226f98eca16584826e083fe1b08d6e11550c710ca1ea0e79ba6102913604f85ee165a17118bc3fe1af862d003d0c6388800d431c4ae0e7800e3858ec9003c00e10c877e1028511411d046006400f431800e15550530e59b59155c47a6e083fe1a286866fa9b323b8823218d400f11e9b820e79ba6102800e162858e6ca9be60528e2210c8515003e11a11e9b82453904a43f83fe12b9bde35a845a02a9b2a052800e455905249a914a410918e87a840a3438ee23308df614585562009bc187ac5220e79ba6102a1d26f0852a1519b926f8a1e704f8781878c40a14561df3898c41876d2b64b59271875c13a05088460db8c423838e71874c35e6d661cf2c88b2a6f5a1cb243a1c728c8955870c9063498b2a24a61bf1a59be986ed042452863186dd2d245250c71969bad41ad06a43161b33c2826286bd05a4af61ab37e8d5e38f8cc24a192d249950074018c2240561a72438955868c0ce2e5619f3f78ef9866cf9e3c06197472a1934a992b9863ce3e17ba1824a2618b34f8d4a3b5618708c8ee210191be4729042414914a42992ba18c8f061c7825d860d2d644e617f6f99b2a052a0814a6d0624a6617b4b490f9440d04e440610b8429b9185dce0e3848c4185bdb926e9a0c615e86e66f4615717b90fa4b49135853c2ce1c261331eda14d841c8ce17b4ffb4b591150e7c4760e749df1e1879e8529bad1e0ce16145439f8559bea0e7a16d18ac23218a44f3167a1066e4439f0e79bd28559bea13c878219d9bad13cc5620e78ffa6e4a1566faa1766e0849e6ed839e6f486c28559bea0ffa1326cc814a6ca84a619d80aa6f79bae277823213c617710287f2143a0b619d832a1f8610716e85b684161731458e226f94ffb1279bb60e79bd26e086c28559bea0ffa1326cc859e1e184a619d9bde6eb8d6a08c845613ce13e18a439f8559bea3fe86966f09be20e79b9214e8dfe6e083fe84c9b321279bb612986766f79bae35a8d0a08c86be1e2862a4539152412904e43f911a11584f2140439f8559bea6e0a132158849e6ed840a02284a619d9bde6eb86be04f9b326eb823235a83fe67a85161438cee38a8e221df87ca6f9862a453904a43f845627785be0269b2a015824e2e3839e29c81c53fee1566fa8ffa85bc6966f04ffb1fca1566fa8d52158849e6ed840a67a8eb66f7a0f23e9a16e6e48e1614485161f287ce0558c423fe8c7239c616f8559bea6e083fe84c9b321279bb619d9bae08c86be1e2862a1caa16b45292d245c6167185978d855db8285584a66f761571279bb63e88d0e35aa15636861632438096355894d857cb222ca9bd6856c90e0258d5625461571279bb63e88d0e84c9b3249c904a4a292b63c38f022c88b2a32f9bd62438096355895627f8a3238e9be1854c7be820614f3858519852c6666f0614743e904242ad26e368505b41690a9850d2d2444613f43fa13b4b5914d84bc4061afa12d84dc21e6d661330d49b5984bc9de84ac00a18c612700c8515848cbca847cc6a2d251c74b191c513cc1326ca81fa158812e022817e27f8d6a16984f26f98ea26f88e424a2904a49c8da23e98f9a6eda11b1a29be9845d28e844d2c643a610f38a8156146610b1ed9bc1841db2a6f9814a840ce2214560ff3148bc632760fb10080aa1688459835cb762dca0d583dd086070d2de43241bf06f803207060f36f088ca6ed60ef0288d6a11660eb2db8326839c15631060e33bb8d363d35bbb3e98f9a6ee60df3a48d01836c14a385851d835cc96409a0d330d8a71833cb6e31060cb14a878a5e251eb4ab91e9831db826e985766e460c32f58af232741a3068a0b982fcbda32860bb0c783a182dce2614560b31fa8fef3fb8fea340607381c83b20cc8055277cd6a11749d32778b7227460af2438a2635582922555643061964182ace1e3868c41829cbe60c1564358f818e59060a30c883260154db34b6922136bcdb232b8dad827c9e6283609b27d8a81825c40a10384d1482cb964068c41419d066482609325a89ea2af8a75823c96a29f608b3f9902d821c9ea28e6083388851d81fcc822f0829a1c8838681ec2ee484d0ca4b790b10c3c50e145832a3898e2a31042fb0c38b7a0be47df26489222ae91c24b592111f6c7de30f87d981dcdfe38f60730af832e0ec606f0cd83a581ac12627560671d98305818c31e0e9605f0a9837d816cc4a2aa8a0d815c13a0508c41814c40216b878613e604f0fe8425) (ReplayFast.packedGroup 6 0x13b865219580366f084722c98d5a36090e26f992d2380929e39f52c31058cda33a847200d865149dce0281448b32c988b2459d0e686085ed453c6d6413c41641344ef10584ee413c0320108472337865113bc416413847200d80c21949b2a33a857e13b504f3368d821479be61609b9102bdba61059b8202b858a831858e1619b2a6f99bd2052a15102bdba602b92d24388b26381c6566f04cbf105800e6dd852214985426e49be204fa1312c9c00e6dd853e1e586626fa479b350800e6dd805a01c806a6f59b322438b3e87147970fe8d2a10840af6e09ba61c48622105800e6dd83fa43e911219786561989b326f09bea01a853e10790ea4b1928e413914e6e4904a1e687861e592760039b760fe806a10790ee4a992ba34a99ee67992c213f8cb632f8e06115845a3c08f0a02b8f562c986ca30591664b692414b0c00e6dd8d2a0fe80061168cba35a8f0a6f78b2a34c9bd6023a1cd49dc00e6dd8d2a6e9853e454e0766f8514f0039b760fe9ba66f0853e01a841e43a92c64a38d2a4538e223859149453c13e147514b6f89be6418cdfa38f504f0039b760fe9ba614f9b3201a841e43a92c64659b821df904a3f19b91412d11243e84fa13d8cb600184593f1c77e1ef9bd222c87f9277c00e6dd8522149851a6e447b343a92c646587f9193c3fa14984f513bc51e6e4439f2f28b95005ce5634040130fe8d1610b400f10c801632d801211e9bb60039b920e79ba627784ee15e864e6f486ba85b9bae84f9bc223187b1277c0121209bde11e9bb687a89de6f086966fa8fa23f1504341892c1277c39e6e9801211e9bb623180120058cb632c84826f7847a6eda1ea0e79ba617b913e4138fa649d8da1005c0121209bde0058d5e6f990426f0914e27786766f491521b9877e1939049410c01632e8cae00484826f7847a6ed800e6e4840219986921a59bae6cc9bea08c8fa25e6864e1ae8632452904249b92b284a8dad5e6c01211e9bb61209bde1a59bea3e8a1ea3f1d79a3edcfb62dd8fc5005e11a6f086666eb801619386ba84fc00e6e484021a486966cc9bea08c8ee286ea13d005e11a6f086666eb80121209bde0039b92100a1ea1a486966cc9bea3b88d0e84f9042444926613f8016330613f004847a6ed84826f78fa2343926e4ac8daa84acf06260a15d846c0121209bde11e9bb687a839e6e988c645386766fa8d0e3e889de6f486e619397d317b8da244f918f4b19275454c0121b9864e11e9bb61209bde6fa8fa287a840a360979a11c80361948ef23ed464f004800e6e4839e6e9840a19349df0039b920e79ba615e89de412514f0e79ba6004847a6ed88c61fc800e6e49bae1e2904a15e87b26f4504b0e79ba6004847a85c9bb540fc4fa84691111ecc43e10e8012120800e6e4a1ea0e79ba6102858215f9be66ca8d8203084721bd87b23b5a1ea4f18012360843e1209bde11e9bb61028e0a3408fa65f48f163ed47b322093d682c833b0cf833a015464f160857e6f9862f6ca8d82155c0c211c401318b865a6eb8432004911a413915218b800e0e7a0c615587b1004db8218b84ae6f78d6a003839e8319b9287a80121e2867a6f0401310084fa13d8cbe0018012116a13e18d462f003839e8319b826e4840287a9bb6193903e6eb86be11590fe4129116453918e6f0878a18b8cbe13e518f0039b9210086926cc823218c8ee286f503f0e79bb66e9903e231a14940fc64e003839e8319b826e4a1ea1999bc240f9be237fa0ca410918e201503f0e784d63a69be60e79ba6003a0c66ed903e87a9b926e0864e380a0ca846d04244d85ed832c40243e9112116800613f503f0e788d26e9464f10c843a32e839e003a0c66e09b92100864e40f9bc219986926eb9b328468232001a0c940fc64e0e78cb66ed800e8319b92100a1ea6e988c640f84fa2779bd25e388925e1503f0e79ba66ed88c61939b82003a0c66e484024449116410904a45c90fe1ca8452001a11a6eb86763e79be9193c40a0e784d634f9b8235b9be63568cb632b9bb6003a0c687a9ba61af9bae1999bc2231903e014864e3408e0a8639be140fc00e0e7a0c66ed8cb66e0840a1af9bae1999bc219da1e21df9ba623186ba40f9b92100a1ea1948ef684a904244484fe04c9b2a5e3890207d979e05f8c6e402612b6ed9b821af9bae1999bc2463a129878c39e6e9a173231800e6e4840287a84fa444904246387fd84ac39e6e988c687a8805155c77e155611b003839e8319b826e4840287a8cb632e8d6a13f9bde445911a12b904a4139bb643f91521afa12a114503f10c812e003839e8319b826e4840287a9ba640f877e13d91124469042413918e454a11a32e8d6a6f784ae6ed862e6eb86666f088c61ff611b04b800e6e4840287a839e831903e1df84f6445904a43f9b8283e81366ca503f0e7800e83187b21359bb66e09b9210081366ca80aa40f9bc21a486961999b326fa9bae08c8ee21afa0cb18ca13e114503f1ec9bb60039b9287a839e6e9a0ca)) (q (ReplayFast.packedGroup 6 0x6dd842e6e99b92149879643992d649c90e24b4911214086d732c8cb637f9be20049bb63a69bde18bcfa6368450310b9ba60039b766e4852610583fa14084fa04ca0c685b862d13cc152310442f10584f210b86d6842442f105927613c90c66e4842e842465f19b8fb510bc7b26f8879643892d210b84161ee81fa3a89be6380a0526e086e6030865d1eec7b26f8879643892d2444800e6dd83fa6ca911638147b31e590e24b4911210b84160039b760fe8dfe1ec803204b81361ee84fd1ecd2761ec842e1f58dfe13c879643892d244487f210b84160039b760fe81321e684fe6e085b21b9848e6f99bde360847200d89dd1eccdfe0039b76348879643a92c64a387c113cc42e49d800e6dd83fa1df87be1eb9b926f085321e590e243a92d24b191124a384f26f88d2237f850204b81326ca87b21f0c9fe39144f310b87be6e4800e6dd87ae6f085321df879643892d244487c21f192760fe99ea28d84f213d812e04c87d71ec9b2913cd9ea10b87c61f08a361ef9b9249d841613c803204d87bb6ca85b21689be66e08d821b9847113cc7b213c9b291ecc1fa414817d13cc5b2381442f13c800e6dda1d26f085326e4842e13c9276105800e6dd87b604f9bc2152926913cc4f222a842e1df880a6f085c31ec879513cc42e1df9bd249d84160039b760fe85c26e487ba6e084f284190491eec48e0039b766f78d161709b9210b927618e877e6f484160039b760fe87ba11c8d826f98e0216b8b251eedbd20049bb603080ca6ca85aa5e3978622b88626f096e61ee83b1170c42e6f492760049bb610587b61f59bc222b863a5e986c26e0978e1bb9be640d85c2361a0c91bbcd82388a12611c442f6f492760049bb6105800e10b84d28749bc222b86d618597be4f587866e48512143978e4b08032008814a21c86ee81c96ed6face0e28d4caf385851110bd2760049bb6105800e6dd848e6e086c213c8cae10b9bc222f9bea1ca442f105927613c80126ed86c20039b760fe86d61e590e24b490fa10b84566e48d6e6f98e22144610b8749bc1841d2d24388795832c5566ca46d700386d66dd5beb3e7866e6fa4caf0fe917245f92d24a990fa43b84561148cae00084296eec6ba3e8872d49dc56649d46eb0ac86ea229527700485226f0879683c90ea4b191961488805445ce0216c813213f49df004800e10586523bb86b66ee89dd197c472030879643892d24448cde11a8d826f98e0249d9bd244580421975117105800e6dd83fa194877e140812e1974e073a89be51e5c00e6dd83fa1e5479b02a85a20fe879a1168cae32d8422381a0c91e6c3fa43e90fe4b492d643891161088cb2832479710887961078d226fa879a6f8519b4a99199277c242105800e6dd86523b68eee6fa8d2a2778795832c13216884fd814c5a635ba0c967bcd6e39f52bb3148b49473c14a1454463319900910bd0fa4448461092c36e8154013092800e6dd80126f8842e15285368425053007865f41481b110bc00e6dd865e0039b761989bea34a824a1df83fa10b90ea4b191964739b921ed87be6f09bd222d87fd473d0ea4b1928e0049be20039b761989bea34aa075381e14243840130928e060ca8011381cfe6092401367a8a3600440af49191cd004c0ae15a84168798011016e17a43840130039b766e4801214c8e05004d9ee0169b92092877e02b800e6dd83fa3ad8ea26f79be60048e0243892d244484fa16992b967bc65667b812e6e4824a1df80ae0039b760fe9bc214c8eb63a89bde6f98e02140911a4b190ea004865f01a865e6cc401300380126dd59ef02ba13605f59e731d8c4128dca2228d8c415e6c96e27652bb1219b81453ca1e31048b335a8da9092c0ae105800e6dd86566f0824a1b5c5321529b926f8813e3858fc5092c00e6dd86626fa8d2a1979b3201a86566f080ae10583fa10b90e24b490fa44488b209286521ae86d21b59bd26e084626e4895715490c5118c59e1e184fa13d8cb60018461092c00e6dd83fa34a806a10b90ee4a990a6105822e0928262014802601099ea2c88b2a6f589564539b91255c5523f1a10e3328e26255915328b8c41453cb2a6f5800e6dd83fa34a806a10b90ea4b1928e4538d46454514f2ca9bd62c88052009800e6dd8d2a255a1ce27f9be237f8e453f1c55214648b302b865e6cc86626fa8fc60039b760fe8d2a01a842e43a92c64a388b23e69bdd452c9720154fc73b6800e6dd83fa34a806a10b89df43b92a64ae8f0122cc00e6dd8d2a3aa8eb6452464f2418b2a24940af6e980ae277877e1b584160039b7619384721258d826f79be63458fc66e487b61ef9bc26f4853e16588b13f1c00e6dd83fa14985823808b2745384f9193c77e0039b760309b2a1959bc22c990e243a92d24b191124658fc66e4857e04c864d3f1c00e6dd853e3f1514f44692c643a8421277c0ae1b59ba6105800e6dd83fa13b914e4b089de5e68eee6fa8d2a19584226f090e64b5913a841579b45384161b592c21479b92) (ReplayFast.packedGroup 6 0x2119016402a3273c79bd18c8cc6a0dc828e09ca315898cc6a2c48292898631f393a239405ce5a3d090158c6e22a09b828a8c5c15a01563133f391118c3cb2a6b1630b0a897a58c1cefe3ed6303257a09e268903f40f91f18bfcf661dba2fb3ee8fc23c589dd8bdd04a26762f32bd811e0bf8b8e27662ef320829a0df62eb87182ed8b9cfd63f48d01479d2ce4795277396a2e5436d0da49d88d58b9ce4e34062e346988d58b7cc5a88d58172a298158b6cf6e1d58fc18b5ce968b4d02640ba2cf3df88a58b2ce3240362072f4a2058b1c8a213d62c33a581a64098b8a87e62bf2c18b318aece665f762b72798a118acc95e26962af47f90858aac18a5f862a72f3a1e18a8cf663ee629f82497e1415c01a4919055881cf46881629b0a682e9885ca862a78aaa5f8a2165f7605f5e38c8221da05d8a5c96a86751bb07b909746e90958a4c2e28a3e1c642251ff4b791fd1e0cfda2078f2e40242f310487810b8c2f22d582e10f2cc5a0f2a2498a2e1c646b61e32c4a1e184dcb1284d47b32c487b18a1ce6640061eb310900287a8e6627e62833da8db63ec493b24e8b4189fcf6640a61e33caa1e189ece6682162072c48c668814f633968e4e3d8608f2b1a08d44bd2ae44b62772c4a20589cc3360ec626f26b8b951bfc9e231046fb1be8b921bf626b2f48301899cc2230987e1898cf462d2625f0b288a2818625b0ae873e09e8301895ca6a06f62531878901893cfce3df889240a61232c4a121462d2da46251634b79161892cbde32850eb31a90e9891cfce403a2433a7902588fc95e48bd2de48b8b6988ecf723de8d016e4c3be6e488962e49029847cb1284762372bba2332f58c9988bc27a88acc762118371481d2ae48162273f39029888c0e60bb44633d18461887c832444621b1d782f9885ce9625aa21327a8a71883c8321d78901882cafa32948872258fe6221902981bc89e81b62070a18b49880cb1a31061ff36d8dce3f4900987ecad629f61f73158ae23264dcf373a1ea34061f32d882e587bc91e78d61eb3938fd640061e72eb8aae32348872e4888681b61e33198b494aecb124ae50df46e90dd874d0d21b2916b4b39169873d252871d2ce42e4f633da8f6234061bf31d8fda209900986ec9ea867ce9629c618f22583a630f902985fc2a221ba17d860c3be6e45b8331e831a323924a4b7829a21c9b816e4c89681850cb6e490c985fcbb631e831a832837d85ccfe23f78d0185bcb1a867615f16c9fc1854cfe62279035852cb123188b4984fcb122d2613724b8b4184cdde276585a675b60730b2a07184acb122d0612731da101496d25e496611b31d9001842c3e232861073f3a1032119009832d2120ba60c70a690c181cc3ba81860533f38c5a40249df37389dd6f9c18207a4f273c58f363404f133d98f123c98fce6f75be331d900d6f7d0266f4ce863a38d016e9cbea0c05b934b792496e0d0ca0df59ef22382ca0e941a30b181a167ad25a49dd25e46d526b2f892273798fc1467cbda15e51673f6911331b8e66403419f067816601550fb09e837143ac27e0dc457b0f9905109dc89a15e426b09d826a01550c7317a0bd430cc82216831a0df50533178ca1412d22240fd2da4784e474b39225381cfe63d98cbf222902932dcbda21e4b270ac8301277cf6636d8d023f88e8640948bb0ae830122bcf123c98d0121fd25e436487b3168ca11f5d0ca4b791a51f1cf663ce87c32f38fb91eecbb6323442701c84251edcbca31a8b451eccc6224b8b451e1c7222f082ed1b5c13e84045c33628d862e5457b3f984f73df902913bcd0e3e68da110bd25e430401313b85c21e580126ed842e6e984f683184fb43992d644e88d217b44f713d9b2a13b9b8213e85c21e590e24b4929e10b9ba6105814a147a08237d9be6140c58e67b44f713b9b8213e85c21e590e24b490fa0039b7610b9ba610583fa162879a02a9b921168d6e6f9813e82044ef13e85c21e590e64b5927243892d2444842e6e98012105800e6dd83fa13d9bd21b984ee4b0904e140851e6ca9b9204c911613f86d66f9450315584d913de10a1409b9210b9ba613e857a1ae84ee170879643892d24448012105800e6dd83fa1e184f613681321559b29170c42e6e9800e6dd853e32f9bc1165ce1604f855e146457b10b9ba61409b9215e80126ed88ba0039b76149879643892d2467887a1e1a109140c0126ed842e6e988ba140813e13e842e6e9841614385224598795164e182439450313e842e6e98416165859285f44fb0049bb60039b7610b9ba61df84fa6f488ba1409b921ed9bc214f85c1155cd7e15545030049bb610b9ba613e9bd222e877e0039b7610583fa149857a140879643890e64b492d6444919e412913a13d9b8217a812e04c8d820729b2a030847206c86ba0dd887d140c4fa6f4842e6e9857a0039b7614980126ed88ba1df83fa6f98e0240f44fb1df800e6dd842e6e983fa1ef9b92149879643892d244485026f9858238084f9140c00e))) (q (q (ReplayFast.packedGroup 6 0x2cd41934a2978d003c3e25fa965206497ee2f0800e2628f8a748a05e49491e66ad829231a97ee84f8b4e2f2891a5f68fa626a5d230849bb53e2c00e59481923e282de6ad82925fb8f9e74c4f8b262800e59483ba5bb829a32083e25fa81925fb8bc20a4a05e3e29ab73d197f13e2d2524799d2231a8b2284f9ffe2d38b762f2891a5f69ab62d78f8a267498b59483ba5bb829a0f897ea06497ee2f087124f282ee26282e94f2d6528719252817498b00382524f297da1c48c6a2c896520ee96ee0a68c820f897ea06497ee2f0873a5e98f56817924a494898a47c8faa3bfa13e2d38b762469ab5817e36e31297f25f79d2b211a3116add24a49491e6262899e25797e25fc93d33a591433f39025262c05e072898a48b861a2c39ab609885fa41691414f2cbca26151938cf9025292c9e6292498789897f1003d6520ee96ee0a68c820f897ea06497ee2f081ca5f9800e2c18c460358c8e492924e4948db287193ca4f4a2be2cd82ea24680663e3871e5fc922e5e9884625680a626180ee5f6907227489ce43991922dd8b7a10788067af9d2a19c84821c153d303597e63118b065948bc20b793d23bf8b2e246a05e5f6898648b8f568a5d7f28ca97a5817cdee27453d309497e67ff8b2a5fc9ff621186b605b92d54f2d65206497ee2f083e25fa97e63118c8e494a1c64938db249281c22c1800e0ee96ee0a68c821c482ea1ce97a63d5922e0298316261895e2cb97e23bf97f286f90473f392a50c5d65207293d24f290460c5a05d1bec63a1be61e72e28fbd873d6521c487528c260df2e28fc182be35a2695b83246891e5f68df2274419308881914b7c76a4b584da37c92db34e89454b5c43e10ea1a5064c1922d2800f59483e25fa8bb60ee96ee0a697e6311a36e1ee92521c4a1c60b98252084801200386a25e3881a4a297bd064c3e25fa83ba5bb8dea1868192065cb4a5f9419303596522ed8c468db924a49381c247f8db2064816e5f697de247a2be0b7876a7fda162136419303596520a681ca4f493ca2608be237c8aca27689d25f8895a24690ba8af81920659047017825603b904641c52d325a89c94b3cc5232852cb250a1294b1c2c20154dcf36d8dcd42ecc7e42e52b7382a0dd1f7c9061f752af0eea1cd4aacbea8bf52a78b0a2d50c3c4120c3529f2f9a2f14a2cbb66e052833578e7d499c08a82b525f2b1a295491cc7a879442734b8425455c4124554fc7342906132bc41232b46ef1048fc518ac4121bb440710186290e0cc820e044530ff845118cc40618c46371018635116c3fe11644570ff845513fc40213f45071008505248c9062484927241892524ac90624a44230fe8421293cc7e2934b372c18b352cbcb062cb438b32083890decc820de43873208385296cc7e2964a5731f8a55292cc7e2924a5331f8a5110ac3fa10a441f0fe841d424d25e42450774b1907545ed2c645e50474b59045490d2d64ad51c34b591c1464d2d646450a34b590a1439d2d6439523f4b5928947ed2ae47e508f4ab908d426d2ce42651f34b392c9476d2da47651a34b691f1448d2da4484c174b78c1508dd2de08d51874b79185449d2de449505f468905d48ed1a24aa52374689281474d1a247449674918965486d246486507f491907d45fd2a645f50a74a990a5330d2d23304ecb4b48ec948cd2d24a74cc34998cc1305d23e30551db4908c152dad2362da51d748e8b69426d2322da49674758965417d1da25942374268235006d05e006637735a845f0ff845d8dcc2a60dfcc820df636f2ed8c8f31e8c8d84dcbca318a13524ecc6624e62db2faa2d91edcb121ed61c301ba1c1155c40e15551171009115473c41247346d710486d5836c41283660b7104a0b5820c41282049472438945254c90e2544efb2c68ef9093cb1e09344731038471143c4121434b4f2c48b4d2d1cb122d149fb24589f9252c90e252494f243894d25fc91225f451f104851d144c412144451b1048519145c4121455b770039b756ebc0126eb465310586518dacfce89f616f3dca16d165c412165610f104a10d8d9c3d2059815a8d8c05609a82ae0bf635f31783e2882635b3648fb58d5d02a40c8fe23f78e8e2778f263ed4b332f38b3187fcc763cb884687f8fb58d4cbe2379a34f3d98fc12d2cbce2d2630b8c282e92d2cc6a2c482922d2628730883718a0c16e5f7627b0a682a25bba0725e961e32b58aea5f897de257891e26861cf068815a07c922301582be82e50bb0de8c0e2934acb25a8aca2764b4b3ce8b4942dd7a62d0c2a21eecbb631e82ee87387b92cccc762c48f2a8788b423eca2820a38d3a8b9a28625342e33118b062ed8c7a0b890b642e92da4b392224948b321ee891a2478a862a597de89e97e1841cc763cba1058d2cde63ec634731d8f2e211a28240290168b9632b4f393d63f38f7e8ca6073228a0718d0c2a21b3493b2c48f3e24e633f3cf8f1a6f4633b3f3a2c58cdcfce31d88468ccd0168c7900d8cbcfce8cad0263f38c76) (ReplayFast.packedGroup 6 0x5f680e61e58a8642d90165fa63b70b28f7e22887018bdcb620bb501737a8b06594a3b25f68bbe1e58a86003958e3258ace0f090165f896ee3d48c7e257818a0a6a2f53e0c46a3e08d8d8ecc7962bb97f231d97ea5948bb62a18ade5f78c4a323924e4688ac65f889e62118a1238ca3af3f3900d8eac0d62756307325a261873d6522eaa1c6391a1ce8c18b358e9c0b204a63a30a6a39f06290b98e6c89e8e5cfe640a63933d990158e3d02a409884e39d8386294a38b48190d58e1ca2a05f638336c91a231d8b2e3bf88464048e32285635b83789d5405c76a3f047971e597f25e3a3828b7800e8d68c5a5f697e65f7891e594800e56380e621190162519bae6f563831e597f25e38c5a8b7a37f399884644490168decc3628e808e254635b316978e8b797da5638aa62a697de5f88e6627a8a3a0238952353835e40146433dd86423be6347815817d8cacb6a47a89a58a7c182062a29d8c2c9f23a28a718bfcc5e88d463f3378f4d0b0c2c218f62f7426a05b434920242e522b3178ac91e5c00e56396525fa97f248a97da0398aae81697de8bd9bae1e562f7003958e3129246494a1c6479924e36c8aae59480e62ed891e42d89aa2688b2e5fb8b623e882ed816d7ea003922a5f697f231d83f60c793ce4f58e6681697e62c4a2f33f38c4240089ee3cfa33e859e23a40960938a98f2a0d59005816c00e5638aae59480e60c78bb631192464949262871909642d97a65fb50b731193ce4f590b687f5baf01d817e00c812948ad7ea48a97de31296522ed800e5638aaa32392624259252871924e4688dee8bc97ee0fd831e81689d203597a76cc97a66eb81820785baf0b288a20ec522b37b97f200397ea5638e666eb97e648a818282497e2063a1663b5522b31196522eda21632392624258dee003958e48a85d60796217003a2165634a6f82a8a6e27e605b5f78c4a003958e246808e816a09e05f89e25f8813625a8a758bcd7f24f393d62f8a3458a5e2e6402628305880556adc95a25a9ab589ecaae88597d96ebcbca89e5b330a8871e0bb47975f99bae6dd87960a490ee6cc90a608c806a09850b759487121d490b589ec3521ec61e703981e1878c95e293610b17581ed6add3ca5f852c727b8c41003e35e00342cf0b392c52b2cbda326400f0038a865fa861a05b97de2a88a8e5f697e20488dee2b289d22f2808e8698d463b5522b5fc8e663b55223247a2be282903f47e9229029c1a207f815a0599221003c0a62be800d3e2cc4e247a2f68af4d9b0a48f4d065c99e40f8a09044cc5e842400f029800e59497ea3e2924a47f81120a58b620a8829a5e996ee2288f7e0eb83a606081a630f97e28789035044d65206597ea2ed80a63e2925287181120ba871e8a54113594a27a04443170af8055044c25259497ea0298f8a49281c200381125e9831681c96ed0c5d65200397ea0298f8a49281c209481125e9873a4f393d65fca22a0c4837e059884e8288f7e6ad41130448315065d7ea5fb8d9a06561e339d8a5582bcb7a82e4197029821a065876a5948bb63118c8e4938db22cda2be3bf891a82b97da247a28182bcbe237ca1e62754d9b5fa97ee06596525fb8d9a0b78bb60298c4632392524798af687897d9366c196029800e5948c461da8d9a6d287ba0819fff0a5829a82e96ed366c76a2c88d994b7c32a0c797be06496ed366c0d6029800e05b8dea2bd861a78497da4b7899678241130c4832a0c797be5bb886e0df40a7029811231697f1262cbd632a41130038ca6029c0a60039cf62628d99029c98a5f99652029800e4f393d609482de6d680fe044812282b871e5e9a0a27ff8b7a056805618fc63e09360af003965202982de0949b5a048811226297e65fb8bce7ffcc6a2d1a13e05b9b83353894d262d7ea5948bb67ff9b820298c46323924e36c89896e0d7ea5fb9b827ff8c465948bb602987120039b5a323812249392525f68db2479a1c62cd82e63bf8b6282b5b835fb97ea31196522ed8c8e0359b827ffcb22029800e59482de6d6811204897da05b9ffd87bcc5a3295fff5f7894a87b40a700380a678dcc5e32940a700397ea0299cf678d8d9b0a497e5029c0a67ff97ee00381ca7839b5a13084aa12d81227919d5677597da366806a8b5e04e16485f94f2c9e629340a700393ca02997e60a49cf58b0cc0e29353cb00382524f296ee5fc831e88a53cb09480a65f997ea5fc800e31aa2c25ef93ca312a2818b0c32a20983714f2c19259440a75fa800e02996ee0c793ca78dcc465948bb67838c8e494a1c60ba82a21ce97a54f2c2520c5e22a5fc40a75fa8c462c88b067ff97ee5948bb631e800e0a69e0e32393ca49292520ba81c21ce97a63d5909a05b816602997de0c5891e260894a78d614f0af824d412d04a268605f36084716e0d24e36ca2be6e0a2817ffc00e1da9e0d305ca0a38c90051e4c7923055d333f3902d748cd3a2535ab7119a14d5e3cc522f18c993e2e36e3128aea5f7400f088800d262cf9e)) (q (ReplayFast.packedGroup 6 0x60d98320f795aa5b997d65ee8c16070924a8ff8aaa2a7981a60996f727a925d5bcc84e23c56e7204888a55dc75a414c61623c474b599800e0ef959e3d996f61d2889240c8e765e190525c096fe55d96f23118aae4918e9649296fa5b991fe5e8c95e562c18e295505360c8f6640a8fde40c8e060f790525e8958a2ab8a9e564558b562a3fd5e8d3fe4fe9bd22778f363ed558b0a6903249292620709096562831a0de818a56480e620ba109564ce965fe558b47f81c25f0a1ce3a597c5414d052564958a3118e9656695862a592895e1cf661d292695bdc00e0ef959e8fc97865c096fe55d937e4e096f231192461dc924e1858dea36c8fb63bf8f163cd8b2e6f4891e3b48ec628a96f55e1d8320038e060f795aa8fe97b25ea97a23118aae5e1640320b88f18ffcc4632363fb0038e065f58c16070924a602983631192458fdce9640c63f33d9876249a63ef3cba3d9377cdde3ed578b8bb83860c681865e2610b84288f15e1d28a5e163eb2e483b18f9cc464a263e321d81860e163df85c9025378c8720e04dcb3728de234063db3f38c7620e90098f5cd428f4ce0a34063cf5f5928a5e763cb3f987e12d9c18a2d98a518f1c31a0de63c306283796facc72310582b224a17240a555f0f7955d568c9ee31c8a3a0d09be955dc3de0ef9575567d59e5968bb660a559f2ea8b9e59750530f795a11bfc3de567400f1bf800e2f7905200383da1bf63ab351894d8c7d02640a8e76213a31e29543330cc81aa0e8639f25f8b9540fc18a8784a172cb903e2856383313a09e40f8b2d8c7d20e43783814b3d2ce0de620707083815fccd4e25157eb4928c8d1bfc00e1bfa2065fc57e73f990355f8cb8a27657df25a8a715f6cb8a4f5ce9640953cf396a31d1bfc6fe5fa97f25f697e63118b9e4f393d674a97de2a8891e3f3a3822cb921e47f97e28cd90258e0cc768f2636302389498becb920c062cb023a2bb35389518aace668a7cfce84657e339d8e965f88a4b2578a4989ecbea37aa2171de8fc187ac0c211c61cf257a39d821cac282160e33d9a2f97ffd0ca3235ab704682f95fbcfce5efcf6640956ef2dc8b8e0c156533778d01563cd56869529f2aa8c8d412c18a07846ff5fa800e04986fd3e3c6a283886b51bfd7e60038dee5fc827a0038be61bf82fe4a78b8e0ac958e27696ee2b790491bfcc760038be63118b9e4f393d60ed83d25bb958e3e397de2b7a29e27689d225a896e24c97e28b98a9e32386fe4b7d20649552cf2d88a4d478ca8e29250b7023a1a5412d7de3e3caaa2e78c46323924a47f924e46881c231d8f8e2b197e2279818a2938b620de831a5ef88263f6a2ca2844f8f2aa8b9e3118c8e49291fe3e3924e0038be64f393d627389da2468d3a36ea2e68e04f8f25aa2aa6ad4c1721b831a8dc49370ada3611bfc9d227689362568b7e25ca0a21bf8a4d2d9cc0e0de4b372f192cd261c0ba13247972e28a810b8c8a20e9419337a8fb5003c796003958e59497f231da3ce064a2de5f68ca232980e62f18a862b88ace5f997de5f88c4e247895e279904a2688efe47891a22118c15064d7f231d800e56396524f393d65fa82e22618b762f297da2ab8b3630f831e0ca96ee5ef9026064a33e312a2ba4004b375fa800e56382e22618bca5f68aae59480e62dd97f21e593ce4f58b1231d8fce409a33e3a5a11a87a8e9e00c802204a9b59261c9860b8d7ea5f982e22d98bee8858c4659497f28f38c8e4938db24b782e22db8c4600397f28f38c761e5a3c62cda2be3bf891a211a3d23f3a3c12d9c2e2003958e59497f22f897da0398aae42d42e3311800e56396520b8831e0ca96ee5efa27a06442e3003958e0b88aae88597d90b8e3c63118b0659497f28f38796323924a493925236ca1c62cda2be3bf891a87397ee211a22a0a282e25f69ffe2d98f8e0ba42e3003958e5948c465fca3ce323925287397ee4938db22cda1c64798c7603982e23e889a97ffc00e5948c7a5fca3ce31d879637ba3d205f81367ff922e0b9895a8ea63d33998ade28e8c3640461cf37aa1cd8f3c7965948bb62f097ea32d97ed8f2cefe84063c75fc8796094a2298f0cc7688a80868d163bf023894d8eec29a06282e68ece1c6816630704d817d412cae22b397de5f8891e257904a2cb62f32e483a587ccbe28d3609337a876a3ed498b2bb89895e9c95e062a05a47989a526ac9aa2698b2a87c50172f58ca12ccc68e1a083711e5d7f21e590165f98b328c197e93d8e2ea8164b3340597e62c497f231da3b25f6800e56393ce4f58c860fd831e2cc924631297de399a2f12cccb325fb800e32183f60c796528ec97da2ef958e03987962a192523d89261405d6528ec97da2ef800e56380e61e58a8640597ea2b88ace0f097de5f896ee247895e062829a26891e681650172cc97ee594a3b25f68bbe003958e03987962a18c863118c8e0fd9252498831e3d8e1c642597a52ccd7f28ec93ce4f590165f9a0923d88b31405d7f2594800e563a3b2) (ReplayFast.packedGroup 6 0x27365e32b5a5df2458912867632724389128c965db0c6a3cd975cc6a2d165d32fa8b162448f6e973c2ba2e565cb1dd8bea8a863cf8f3837d971c31e4e465c331da5b996fc2ca1c265bb3f6832a31065b790187e996ccf2e2fa876e8a8565320b88f51bbc54214d9f927ce813e1bb52d32b192d1304cc522d147a72cf89511e8c7a630487a1371cdc6594579335c8e1a340559b317a249561d5865e481865665587066818a56150cb432838196bc01e00c817d872c08e351a1c9510d4425118d0196ace2247365a70639775968c26e015640704fa405967c41610487e983bce2e34043ff0ffa0ed966d0a249c659704f850d964e1b618d658f08281bd962cee218d65870c6a2ed267cbba267647701a8da291d8429960d0f241f80e995fd0a241c657b41f90f15d4d752247974595dcdfe13f62b3479a2b1201d19a201657319687e195bd86e06295b595ac2863d3656702780ed1e4c05a950478f1e38791958cd2a957cee23c0655b028a539955c0a2117655307281bd953c3521a8597f2aa8a922a9997d952cd16357a47a10865473578da5950c0aa16fa53994fc75a132653b35b845994dc13606d6533052a0818ffcb9e8ff652f369a52b48d910d949cbea3f06523018a04d947e1163904083858894e02084d9946c9ba85865172578a962934f2b2f38c663caa129944ce9225d8a7126fc9be34e8082254504b2a49049285cba2285423f34c8d423ec414708f814601561ab342a1a9943cb522d88c8e432837d24dc27e31a8bd22d1a13e353816605b815a253811e24d82fd942c13e14765070208d3a26f894d940c27e2d1621f3f3a21d917c61e917499f2a8899d7a6de9a7d79ec21499fb97a6de9a14a853e79e5e9b7a685327ca64ff3a58afe3b564fb1ada4f7090865193ccfce6f85e937c79e9214c9fad93bc75a23c64eb42592610e9c3c60e963cf2e7a3cd0fcc3f221e64e7148a345938ce2214464df14d9cfd936c02a00ba23987acd8287a64d73198e5a3cf9001934ca52933cbf63234c0340b90323dea17124fcdee24f41af300909906ac1ae06a8055932d27e36964c73b58a6a3b164c3103840a13364bf3a58ad63b464bb2138e76822648b2b0a489464d00e4649009284ca12493637331aa37192dd0d648190d2320818a257909a3008a4d92ccdee27664af170847192ac9f601547b32f287b1929ce1227e64a32f289d9927c58a763649b22588f9925c0860238b45464cfce4f39191924cd321336323828a321923e23a40c646704d81b9067c31e068a46606783a9922ce9627a8ed229c8dbe3758b8a8f74d7b2ab8d79921cac6920ce963b44cbf3f98cbd4abc22a05992ad91fc12208a647b369a47748d90f591cc31e31c8371267c91e2578c46267646f37b8ed191ac3360ea642f2de8b8e2756317048a42d853c1668c5432f0cba14d919c2be81864630c78371917c3de23e645b36980ee915d07e49f64532798a51913ce6a403644b30d902d0c5c2c60c54ae73158ae5911e2f2328a4432dd8b7a86362f33098c22225a2f290fc89640a623f31fa23d267e09e8e091f64798f9a26763cb315a3c92bccbd62bc8ca98cacc7e257a3292b9cae6329643b2f080e66cc64372f080d66cc643303589cd21fc87e45b474b1d283898dcc32a2048371285cc4e2478a15832c2a6832a37190bcdee2bd89d190ac526150853e7d8642714c85367ef64230a6a0ca8bb641f024a1a535ec0e61ee4d7735e8d762e54a134688a115f0cd365f0641b3e68dad905ce6639a817d904c2a20ba62bf247a2bd903c91e8e0640b2b38ca5901c55e0bc63cb2b88ca53fecffa44e493f25a8ac627647b70caa3c90a3c93e0a387b58feca8e4a2637b8b78c5a2b88e668de91118f3d0ca8ff63572a389e6066a38d8cdcc6e3998a398c9cbe237989c9873cf668d5610b24c8e5e28e57fb35f84715f2c02204a52232e892215f1c7628a8515705291555f0cd324015797225a3695e2ce2214546ff00383e61bf474b8e28a551bfc00e1d2a24e1bf564b04f8515567d16242c555f2b08a791e0cc761e046ff20e83be5678fce5ea86fe596965e557963a592964e4448c1659581c22aa924a8ff46ff8f6883a31d8fce4038d421bf93fe4fe93ce8c990251bfd7aa3f3883a0ef978a1bf96fe5f2911260497963128aaa4a2578b56797aa8f6883a31d8fce4038d420f783be3c797b2213978a4df93824f39bdd5e2cfce44497c240997c65e281c2492a3fe2aa93e24f9a3355e2c29a5e257c74bb92f28cd57c33a597c25f181c2492a3fe2aa8a9e60357c70a6a2ee0e1831a06297c55f0d2ee4bc9bd15ecc83a31d8fce403902e1d68ea223c57ab8f6883a31d8fce4038d420ca888a82287e68898e0a1048b8288e97872458c415c0cd523d356e71d684d51d2c74a00396e6599800e60d98320ef970a3118f7e22483de56a827640c8e966098a9e8f356fb1d190515b9d6660ef970a60d96e660c829a0f78c4656a980a5ee983a2ab80e61c787b95b9d59e)))) (q (q (q (ReplayFast.packedGroup 6 0x10487d9a12c6da40a665b409a65a6f468473518d4284a684348390de0de676f2e28b7637ba76da0fca8e066a45181ec29a81e8379a0ecf22190683702c80559a1d0ce435918a44b87a2171862211187058a0c27a1d982fa0458106828a6868a068330a682a65a1682f01884299e5d9129e599190a0c5da17995c5045c1160a082f9a0aca268d8682706298e1a08e0f607a681f625818a57167939e4838143ecc7243e681b17881e9a05cc6a9116813219983d22ec73e22e680f317a80b206832a0dc680781589f9a00c0c206c67ff8358e962b38c1e3088a722e29025292ca8a29267fb24ba5019fdcb7e31064231c8a4219fcc8662189851881e20646967ef310a0aa27e67eb070a7e747f8b659f8c19a70567df2bd8ed59f6ca8e4f267d3247a7d19f5c9e69ea67d32e98c4e2cb67cf3f3a7899f2cf4a88e67b79ed8c419f1c55a9c167c335189451d3c2ba1d3830524de5022438935212c84a9de67bf3f3a7bb229902959bc18659b4f433d08f1e340566f062966d9edcfe69ad87e69ecce2a27e67af17881e59eaca92293503f2a989e640f67a72e090254aecbc64ae514b24491499e8d08607a673f42181e5925cbc6925a73d56cc19a56c679f3f394b252da7899e6cfce4c2930e9e2679724799290b3c15e0b3679383d81e5835ce962b3a40a8358c992d6cc822d6678f3df90252d6c9e60628a929a5837a2d691da4334f632578f61839e0e60c3678b2118c76403a7874f3a32d9e0c2923d2677f1ad8d429944f4b3d2a11d415d056442677b3f3a44d9ddc0ae2496773820a7360c98c419dbc122276676b219885a617676711c89763608a819d8c4c615584d99d7c75e98b675b04d81b29d5c01e05f675304da72b02c81b1184c75a184a7519a3c75a9ca49b726e89b69a367530f9883a240674f8a381e993ee4fa1a9674b04d81b19d1cc6a2d3a1229c3a3bd9d0c98604384d99cfcbc64ae9b82304673b0d28c419cdc156147673327c8c41748c9b6748672f0ca8fe61f9672b18289019c9cb762de8701932cb7a2dd87069a0a4c99c7c18a2935e179c79e159c8ccca33a8f4d9c7dcfe0b79b619c6c5529c150b735390b59c5c29a8f066af31a868a9ab67133df90319c3cd423518b4d25cc972276670b204888a917670704f817d9c0c61e23f66ff31aa6af848a6ad9becd423d361673a5a1659bdc97a2a066f308c86359bbcc6a31066eb42381dd932c4660154967259a4c99b9cc6a2d36167497a48630d89f2374a1659b8c88a82265db21ba5d9261c98613666df21ca5859b6d98a039962d9b5d8d203995d59b4c89223c4987261812993fe4fe3b142c30c882c19b3c88a23d66cb22488f59b1c18617781e58ccce963f3a33240966c322288f108ec31e81883aa04d82399afe1ca274621b0f5827a886470b23b848a1c266bb4988aaa46e61d3417887687466b73f9a0e61f966b31c7a2999abe1622d366ab10286a1999cbd299966a706183818c6e0a28c666a325ca6799a7c4de1ea669b007802206c6697279818a0de92138e28a4d1e1c85a0a6a5864848785991cc5e2f1a6457cbcdbe375a1717b8de9e6cc9f2d719df8a81085327b85c4372e9c4214c9c659a4c9122c58b959a3d2d6136668b9408bd26e0a6659a1c2ae09362fb2dda2f99a0c416103870599fdfb27f18b2a746667b27689ce34ea1a599dc322105865233da0a103ecb0631391d903dc0f600080f96adc7666ad66731ad86a23bb86510adc37220f817d042c2b604282fd43ec32a20690f999bc12699ac7660be666709fa11d998c27a1d98301986c846403647f31a832a206a4470a483718afcaf691f42c7313a2bd08ec2c608e8055909cdee048873a13549370f48935029c2220294f8b2e88f893eacbc23ea63e31dca619830cd161085b33149a425417c2a68f84b0f2f09b3108dcb0e08d490b242905d259c90a25947a735387a50e9c2b20e94427052850d0b8c2ca0b843fb0fe8425255c412255559b317a0c1304cbc630443db0f695990fccbde0fc43cf0f3a445997cc5a2b2493b2f28939068c3ba068665b192a16d92aca7e29e897a92a66570c783b60dc4a6f3de8f7285c9bd240b439f2c4839d053cc420538a6d830c3e28304b270ed8b25994c6b61a88eee3d34fab3d5871e3ea664f0cd8fda31b8c41992c90e31aa6470a48b45990c9e6945663f535903a556663b2c589122fa8f662e566373cb900598cc3de20ea25198bc3de20b827a0be8216240650331aa50198ac6521aa66272f18c5284a482b20a8901988cba22ee953d987c9023ae8ca5979caf6979661b1858dea13566172baa335984c75a983c616240660b0a99459981c7ca3106603942857181acbe6243891237ba06997fcb16244a5cf3dfa5cd96ecc762458b1696e65fb7ec9cae15f9f5597dca868c9a33697ce5f22a38aa253865f35428a96536633724389168cd65032f4a50197bcfce2458b1631da5eb0c78c41284cc4a2a389e6284a3fd47ed1fa49565e724389120478be6) (ReplayFast.packedGroup 6 0x87191f221b871e2c3a17e1b380d609484468528efe185875a1358d923ea4f630d5839e0f5a8320dd91fa51896f20628bb24328f62634968662d80e60c6837a81e8f9692d4f6306290ca0e783d62ec96f65a7871e64480e63d856f73d5818a0dd835647e83d62ec8c1621b90d243581c292d916a481924a9348e7640c88e223981be5bd871e832d0ca5af56f71b39c72728858e2b798895bccbb232095ee5758c163d5829207090de1ec924a5848c8e2578bf2475546351896f147ee19e2e291f95bccbb258a99225b48aae0c699821ec98e221b871e094a0c947ed1fa4f554632a78a9658490cb0a487b1290c39e0f583562ec8a423df889240c8e763a590ca322961e2a7999d432d0ca64899b25b4a3e662550cb518829a5a795725b696760c6818a8ff8872432546351895ee64aa3fe9fa9249518c31a374818a0de91db43581c2481924a9344dd30c6962e57188728f34c8b2248f7e40c8e963a3902a30d8c222a18c8a58a953a54d8aae60aa10a6604c8b2a188923df90323a3902a30d8c222a78a964cf9342584a10a60a4a430e783d60d5a832290961e64698da548951e668831a21ba3ce2a78aae667997a185a165290c39e0f5a8320d58a42575946251998b6639831a322a3fe4928616070a48aa098379322ca9e2ab98e25bd98d1290c39e0f5a8320d58dd23f296f22e2a19e4768f562ec8c8a290a2125b456f30e783d60d5837686e91fa476e4d620b91d947ecac297651db28f91fa47695ee64a818a8ff924a07086161d696f20e151db1c78f562ec831a305886e8f390d258ba1c645aa4b62c386ce476998986ecfca3d58bb20dd8a863228a42976a1ba5b465db30d8e9629ea19e977903203188e606c8ed20119f2d86ec71e3d5962a6488aae305886e66090d2871916a2c386ce476c0d61118f4b37b86165b94a433208a9e57b962e0c68c162c190ce434909a29091d9374c39e0f5a8320d58f4a2e2a19e37491fb5a7886e47e4dd32e2a19e0d58dd286ea4d5867c9ea2b0a19d935d92297699b186ec71e2e28b762eca4d658b992a062831a81e80d686ea6d9935c71e2e28b763d58bb23208b06311a3fe1ee924a03581c248b8c16257991286ecdee2b789d9374cb8a0d58a86374a1ba8844dd32a183562a78a964cf96124d08b8a2e08b7631c834231089ee287a23a37489c9884ca862e28b7658a99222ab8c1666090d28718b0e035a4b13d2c39e0f5a8320d593d640a884e3d291fb5a795725b696d20c68a9e8f34f4b0e793d60f5a8320d58f4a58b992a66c989e2a7818a4a28bf68e34f4b1c783760e793d60d5902606f902a23988e221383d6a0c903a05e86d61bf91fa3d2a3ce303831a8e395ee063986547ec37606f962a62581861779c713d2ca9e57b95c6378c19a1379c550e7c35640e8bb2321837658083f663f831a0e799522aa8c4a323924a070987a283c186378439f0c6903a2ec839e63282ba3df987a06188720e090d207091e6492893a65a8b122f4a50209f87b22e5891a651895a2ab89a2035874d24ecc468ff92462a799465bd99610e7c31a40e94d23e1a63e2ec8c820a98f56305886e43481c209e924a0e7996a2f4a6661ec8f4a3c899466f492462ab8bf292d909a658895a2b0a2110e7cc822c1a3ce4268a862a7895a86e99610d5d03a0f7893a9d183560f4893aa0c83de40e98ca5348f865aba63e2838b1231a839e0ca8fe69e18c423dc8b760a48f4a88e9bd2088821e3848ecd0e7cc4a63f8c16070924a0e7a36d283c3de0d5903a24e98ca3d583d2a0c8bb2320996a2c1a4d60ca8fe69e18b762e08b8a2838c1ea1c99622a3a3fe492922e25799462bda76d283c3de65a8c4a27f8c422788212088816699e99462a8891e8ff91fa28368732b5a19d9e7c2220878ed59e1cfe64098e9661ea35665864d763f831a21b839e8f34a1327ba23924ec93a0f7a26124ec9fe24e83de3f38c7640e8846a1da872403a79e38c8a110d5c3de40e8356935a74705b9951118c84611864d70f78356898d03a3c6cfce31d8846444900e52b94aa9e1493b2118f460a4a746401435731283de0f4903a09d83565ab98fe61e928a0e7caa22a3994665892a630d925d0d5c2760d588463f38c760f7904640e900e38ca876284a79d0d5cf7e09d903a2ec83562dea2610d5cfce4098e7631d83de2c4839ea1f83560d18c4282aa4d624e8f1a848687f3f3900e4028e0a3508f1b3c6a87d0e7cc4a2a38c8e49291fea2091e2256839d935c9fe2458fce411a4d627e8022011894e8cf8b4da1fd0463a3a87da20e452292819a61a687f52c94b634041171d9811585be16e6f4687b29b9029a1dcfce52f94ba9e268733f38c7697892a68cca86f0caa59da1ac53676868670188d2210a568334884211e9c71a1c89681024c0921e96813218a811a18cd56254685f48e910d84fcb466e0a13d6adc27a6ad685b0a988620e16857105840e1c3654b14fa549882cc5a88268531cea1e98afc61a8af631b059a319a13c416)) (q (ReplayFast.packedGroup 5 0x38c37e0d5903a9e640db312929d006c29a0c6837a435912e434916a87188722c18aae2ec8c823d5871e2c3909a85f86ce03680e2076825611285ce24284ea006439f3408fee880437f0df83562ec827624e83d62048cbe222a6e2a0c87b63d48e763a5862221f839e63896d2625871e874439f2a7818a0e791da492837a26acbfa323487fa0c957257595c658a871e21d819a1b2887e0e1493b0df82760d5903a2ec8f86321837658083f698f98ca24e99523128aaa323924a070905e61e493b3f9832a31c893a658894327aa7f6867493b31c827663282a65348fe60ca8a9e062839e492893a323996a2fd8b12940a38e3108942284439f06281c247f838692e8b650dfc3560e783d629089aa31a8c4a2ec837e57b969e527949a2aa829a323924a494861607091fe87189b66488e963d899120398b0e62d8a6f3df889240c49b7526949e40f818a2d999120e18e762f28dee21390323b1a84629b437f312831a26d8aaa323924a07091fe305837e374c9e606292cd26dcc4a4cf934255c89b62a88a8e5848f6258a49b74a295c526aca420e783d60d58c4a27f8bb237495ee5a7949e526992a2aa8c8e492924e49486161d681c247f8db2479a1c626d99223d8a7966448b2e0398f9a26a49b70a689fe40f818a8e88b6664483862568e7637b884e40c8ed22dd8f7e26d89d690d98b5374cc4a0c68f4a3748aaa323924a0708c160dfc37e0a6a8325b48f7e224a3f50dfc37a0df818621398523dfa3f66254dd34cf934258a8f625848aa23744f633a5a16649788e69124f4b0c68c4a2798a8e323924a07091fe374818a9ea8b620de4dd355c829a3744c8b17784de1734a430e783d60d58bb22908f4a3df889240c8e763a58c8a587991a667818a2a791da3e54c8b0dd83563df839e22490323a581be39d83d63228f6258a99225b498960c6829a06188720de9cc64358ade423a1e66604f630e783d60d58bb23d8818a4768f965a7829a0de8b662fe90cb47f924a8db4f970c683820de88720a696753d8d5ee55c95c60c6829a21c819a1d290ca25796113d2ca420e783d60d5a8323d8961e64696ca6368c1621b871e3d590d2871916a2c386ce03580e61118f4a65e4f630e783d60d5837647e8f62638962a64896d2305829243487b2871a43a6604f630d5839e0f5837647e9462a0c8bb25bc818a3d88b763d490ca3e598d262da4b68f14f970628f965a79912039895e8ec8b0d3e5cbb2305a4b68328c16434916a) (ReplayFast.packedGroup 4 0x213a24e2ec89b6070924a0368fce444900e893887e24e93d640996c262398d653f9506542950239da33e061801a66549b70c68c169618382061966924ee77a3f39112403837621f93d640981be623980e3a781861779c8121fce4e396a77a3f38b8221f444b038837e3f38c760d58bb22a7818a2428b82112883a40391129de8e5a393887f936a345112cbb20df8fce0388a9e062890a3df903a112887d242d02640a8e7621391da0e08bfa3038c8e4b78a5121fd46e51a8fce31d83769ee93ce0d7900d112c0e22ec831a11284eb2a78c4a323924a07091fe374444b898837d038c37e3f38c760d5903a038832a20982765eaa5ba967911240395b657293ce8cc95f60a9a35657e40e30df8fce31d835640e80e29e683d620ea24e403a3da5ec8efe21388e621f84ea11293d64b992e24f3487f4c193028cc95e1112cc761128c4a2eca58643481c247c924a3238a8613a8e969778ed28cc8d923ea92fd13acfce4c8931e9e2444b3f391124c693168cc9615038c37e3f38c760d58bb203883d620ea24e40397b2444a77a393884e23885121128c4a2a38c8e49281c213a9566305956113ac29a96195b20e1444b0dd8a3e06f95de573956a56595ba1c78de1))) (q (ReplayFast.packedGroup 3 0x9338a4d0d1c61691b40e321c8c89006c37e3f3801a0ca882696ea59e9e2401b0df8fce40e801a038946a51ba789038c01a11280e20df8fce40e8bb20c68f1a3128aaa323924a49381c236c8c160d1902640a8e96213a6a661b43473f38c762e08b8a3df8f723de945251398be4f38e968cca11a40b83463bf884e310838227c81823408a7e3cf8ac6630a7d262e43570e085ce44b90d5006c44a038837e3f38c760d58bb20f5883a893a3da5ec911221388e6006887e3128aaa323924a070893a061905e0e1829a59e493b6169412505a33121fcfce403991621f93d5006d7b2) (ReplayFast.packedGroup 0 0x112c0e607a437f43581c2481924a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,25814925356),(4,14317711826952),(5,4367838971611929250),(6,21640823327),(22,151333),(32,4187376536704610480),(36,32935873173),(41,14388451425937),(43,207685),(54,24202298038801),(56,2787442018080001892878),(61,18151611834377),(62,7516303142908367898),(66,7613658501032071),(68,59093137),(69,42021509),(81,3500503850672786564),(83,4512023838823888015),(100,65398968),(101,261619953289292855430646852),(103,6838846671109777),(104,41755271),(106,3735817413582200452),(107,7588219999860067350),(111,27690344591),(112,211743),(141,14534585141962771),(142,3501489495608208004),(143,17144229513944),(146,33609579147),(147,12252775786643),(154,6836921314907270),(157,95927),(160,17336652554797),(163,55939717),(173,2032822425506220676228),(176,48048275),(177,11968745252885012),(179,6838367111687812),(184,24603868826),(188,31854777994),(190,12665898739848),(195,15146515781258),(197,6836922120737924),(203,23932512403),(204,14246448278667),(206,6838640511356036),(209,31998448321),(213,1015689508846934176782),(222,19657937923086),(223,5173551314386062350),(224,19662099985422),(225,19662099983374),(226,10066995192540174),(231,1107159247597303021520026),(233,13288402138265),(242,34016149145),(243,59081375),(246,115353),(252,34016166553),(254,39209687077),(255,20217631100425),(257,21035958691349),(263,39203129860),(264,39217813541),(265,25009673871),(266,39217809924),(267,219929),(274,4902736167317021198),(276,20210785996294),(277,20217230548007),(278,20217228447238),(279,20217230544390),(280,66450645),(284,30917873286),(314,1750498319345136657),(315,48349106790),(316,8811239545853579),(317,65633463),(318,20142469962796),(319,10492233332577802),(320,25166254465575),(321,10492234943714826),(323,25009673866),(324,31455795371),(325,31452124810),(326,16105367230090),(327,31455794826),(341,31320526479),(350,59093185),(356,156453),(357,62223531),(368,15903245291158),(388,34016166545),(394,16448427742887),(395,24753131276345),(396,21043474884114),(397,21043475932690),(399,8883537140631764),(400,33618519735),(403,5840788570236004868),(404,16655125669522),(407,17142337859763),(437,62740651),(442,6768549872611991),(443,1106771108093971396581925),(446,13081847623334),(447,7470928281763884),(450,1163485694952093436161161),(466,520199608483262426000398),(467,14868009003144),(480,66450107),(481,4261783715721736),(483,3810949247288091113011),(484,39354912271),(485,17005708940430),(486,3029438581263),(488,11052161512006698),(489,4041639283470139961),(492,28642218644),(493,25550747314),(494,1750639122732821512),(496,17144231340728),(497,65383096),(501,164639),(502,13081982624938),(503,924069441108472500740),(513,53569681964),(522,13287601298080),(530,66435245),(542,34016178336),(545,25953124511),(555,4566420599288202402),(556,12674634408300583),(558,14868010840724),(578,2310277970189191233038),(584,11406618723912196),(585,11406619797654020),(586,11406619798702596),(589,28630921873),(591,29045396104),(592,17209451453082),(593,15696548434117),(594,14595962014340),(595,15695473642116),(596,15696547383940),(597,48849579),(601,1895107531884236294),(604,8177645701632135),(607,15833181032070),(609,2143431678293348262020),(610,59085472),(615,4263986241247817),(618,24202298040347),(623,31328406153),(628,15970888681608),(631,17143691576482),(638,16108059989642),(643,10066791182906385),(645,4088820295309897),(653,17211733940890),(658,22967089928777),(659,11757088458443790),(660,11759150178276366),(661,11759150178274318),(662,11759150042745870),(667,62489271),(690,33479309520),(697,30252810385),(700,30251761809),(707,19257708261896),(713,14868144796308),(715,11970670340647492),(716,16865848279194),(717,59091616),(720,1750639122740687368),(721,15147331848340),(722,127701),(723,16797136160916),(726,1126911498020117294097),(729,3085762254072306215953),(730,7642263195390348310),(768,16385888058530),(772,30254925972),(773,38401764895),(803,24202299093072),(811,31858448555),(813,34022474400),(815,64586427),(816,7011619336587609122),(861,16042699105430),(862,1750638641696484369),(870,8883537143515285),(875,48349893192),(876,213845),(881,8777570231616674),(882,8530729728574626),(883,2338007312201352840354),(887,33484294840),(897,65372859),(913,215893),(946,7009925527627107332),(958,17212950832818),(964,17419512153250),(969,8777776389260450),(970,34022468292),(976,8918513877615778),(992,16386434632887),(994,1876493624525753364),(995,2328765536670262053012),(1005,33484296376),(1009,25028816327212),(1019,8847113526539938),(1022,156459),(1025,34021169340),(1029,30256763552),(1039,11757019470249489),(1040,208757),(1041,17413861110929),(1042,9575588389724680),(1043,12806297308811),(1044,25953925304),(1045,5316572067735800836),(1046,207637),(1047,19661164658193),(1048,25028816324652),(1049,219983),(1050,221977),(1053,203529),(1055,207625),(1059,217873),(1060,219921),(1061,221969),(1062,7588219999861902358),(1064,201493),(1065,204565),(1066,26679290678372),(1069,32939022533),(1070,3085761198471216114702),(1072,19662509981206),(1073,65389216),(1074,23034067984409),(1078,10102389892739120),(1079,221983),(1081,201509),(1082,14662523499673),(1086,27563737241),(1088,203559),(1092,34022726332),(1093,20493313791503),(1096,213805),(1097,211759),(1099,217903),(1104,66448622),(1106,7085755747341444),(1107,8811239546653338),(1108,8810551680010906),(1109,12530075127439),(1112,211767),(1113,34010921147),(1114,215863),(1118,203577),(1119,204601),(1121,211771),(1122,213819),(1123,203625),(1124,4566454062845360290),(1126,204605),(1127,65389249),(1128,213837),(1134,29766283436552),(1136,201541),(1137,203589),(1139,31452124815),(1140,208709),(1141,7786378383466204182),(1142,5174009330772516366),(1144,11759152459979334),(1145,215881),(1146,217929),(1150,7297278461426832),(1151,211791),(1153,217935),(1154,2033040360812197000342),(1156,10103422970268686),(1158,207697),(1160,997784500822728020500),(1161,17144223994552),(1162,65389264),(1163,7444104811786046486),(1164,199535),(1165,208745),(1166,208751),(1167,201581),(1168,201589),(1169,24202299085329),(1174,220001),(1177,28103232149),(1178,33484804792),(1181,8918308121838754),(1184,25166254494254),(1186,1750639123141246489),(1190,208749),(1193,17207702680721),(1194,33471153305),(1195,1921962380580192330382),(1197,4367909821395862690),(1198,32808217236),(1200,16174089332391),(1201,8812271682296474),(1202,8600753134480077),(1204,15971963998916),(1205,28507736741),(1206,16040145817797),(1207,181071),(1266,11757088459230222),(1267,17419241620642),(1268,66448591),(1269,65662159),(1296,8883123347114030),(1367,16383072375950),(1373,50691260),(1377,7259819739201039),(1378,6020684891276467729),(1379,14595961211524),(1380,8422831930511404),(1382,59085457),(1383,159513),(1384,8282786502117537),(1424,3716535675418321423),(1426,61429931),(1428,25953923232),(1435,7258430177813007),(1440,39220172837),(1465,15968868846728),(1467,13699912116360),(1470,25953925303),(1472,8883537143507109),(1492,1958964517782580133918),(1505,17209452234394),(1506,32123213450),(1507,59091664),(1508,4530145099213014178),(1509,34022458015),(1510,8178677569393288),(1512,6020684891277254161),(1513,491939214894153164399112),(1514,66421435),(1516,66421438),(1519,65663726),(1520,34018282172),(1521,33484288193),(1522,7047339142091398),(1524,1108699751952572242988),(1526,65642183),(1527,16383207118025),(1528,8706511870202504),(1529,33080048827),(1530,28325467697232),(1531,66450158),(1532,16864779538629),(1534,31320526470),(1541,2069716331871365534252),(1546,4439650133042622114),(1631,7895482424924689),(1657,17419637200026),(1658,181057),(1659,13287462878874),(1709,42021521),(1740,8316454708729381),(1757,14311925762056),(1760,16863704746628),(1764,65634975),(1769,8773574548860052),(1771,7191378926837897),(1774,10990115486986776),(1780,16662251275426),(1783,8813030554043554),(1784,34022742204),(1785,9579986843345416),(1786,17208108749978),(1808,2180108500249846241806),(1817,2254760801407108962349),(1864,16039743163012),(1866,129741),(1868,66444478),(1925,4257882987718301721),(1933,59089056),(1956,1755833598076016681005),(1958,4185967233640484909),(1976,2180108711771348426797),(1995,33749828770),(2047,19735533105232),(2067,20079520532996),(2068,34021163708),(2069,33612211339),(2070,7568867561991580686),(2071,32125832838),(2072,25543392918),(2073,14863981684872),(2074,52790937),(2075,25140739734),(2076,48053905),(2077,25028545501227),(2079,2182033468607962120),(2080,32126883466),(2081,16247378778820),(2082,62487739),(2083,31998186126),(2084,127732),(2085,31186830984),(2086,16383070510219),(2087,11687544483519044),(2088,13353362459780),(2089,7084723748284552),(2090,16455553885338),(2091,29167271566),(2092,1088250721305268557792410),(2093,33733826186),(2094,21516594318),(2095,33479309472),(2096,39219124261),(2097,19662509981209),(2099,17209454072986),(2100,17280587112134),(2101,59095247),(2102,31858448015),(2103,17142344945336),(2104,17140191686818),(2105,8811239537989274),(2106,17209454057099),(2107,605607921918219961953244322),(2108,3753622214583288328),(2109,147217),(2110,20217227660815),(2111,30254932128),(2112,34022746332),(2113,129785),(2115,27295045803),(2116,203557),(2117,187173),(2119,32805857940),(2120,32805065364),(2121,66450676),(2122,16797136956100),(2123,5522757997423781415),(2124,4293630999377502255),(2125,32805067465),(2126,201523),(2127,3970782161138690180),(2128,199467),(2129,20288379341924),(2130,16796599294612),(2131,13353360106118),(2132,33080047263),(2133,20280848440364),(2134,28506688165),(2135,2198555448270330287631),(2136,27432946341),(2137,14251960393890),(2138,160563),(2139,8601441397204130),(2140,17279518606498),(2141,16318114931866),(2142,199463),(2143,1749476389053805076),(2144,50675350),(2145,2999707120820720249348),(2146,30790475941),(2147,16930937323158),(2148,204661),(2149,191301),(2150,25579378755641),(2151,54368966),(2152,8670227170405511),(2153,15696548432516),(2154,2057554399915956258),(2155,191253),(2156,2111702527254995972),(2157,199475),(2159,66447547),(2160,22280833894933),(2161,215833),(2162,62236869),(2163,17137237848226),(2165,4277448942103648395),(2166,191337),(2167,8283473964521114),(2168,11757088458445326),(2170,32125832847),(2171,34016174240),(2172,33481134776),(2173,59093197),(2174,16383070511758),(2175,17419498778786),(2177,22067281671182),(2178,34016149649),(2179,17411977855129),(2181,17144228196505),(2182,50672264),(2183,66427585),(2184,5047132831443332113),(2185,66448574),(2186,33999107220),(2187,33999107225),(2188,30256767177),(2189,59095241),(2190,17005177570466),(2191,7444104398663094806),(2192,33619040977),(2193,17419102954172),(2194,30256742553),(2195,66421431),(2196,13288140259473),(2197,16452047937679),(2198,29039083673),(2199,48054431),(2201,15212555105970),(2202,7506937153662100),(2203,4439156316898143369),(2204,13081841052814),(2205,16797136956057),(2206,65399961),(2207,65663678),(2208,7226151790002329),(2209,17273863615636),(2210,164633),(2211,144145),(2212,18767939905544),(2213,2337916746663771863202),(2214,9857679023157780),(2215,66447596),(2216,33484288184),(2217,34022468244),(2218,66447565),(2219,171793),(2220,7587727005261271560),(2221,11688645606022733),(2222,16864778488452),(2223,27019780750),(2224,11757088457373198),(2225,65629855),(2226,32939020485),(2227,16999530722462),(2228,17211863430302),(2229,1803695023931531268),(2230,33481125529),(2231,66437833),(2232,14500436403843120),(2233,8918925657080994),(2234,14818675486108680),(2235,19662099985433),(2236,29712793759),(2237,9857681042977288),(2238,16998448837268),(2239,115401),(2240,850138314648433494024),(2241,14041896525444),(2242,31595798214),(2243,4402949244878872597),(2244,66427580),(2245,52791441),(2246,8914999502250630),(2247,2310277371435035669518),(2248,1968079662976927599748),(2249,33474843331),(2250,558200063828146558086152),(2251,34021672098),(2252,8916792257378466),(2253,34011716291),(2254,66416287),(2256,5588619561984085017),(2257,4511354647745732740),(2258,17144231342281),(2259,33481142456),(2260,65376952),(2262,4493762873621835912),(2263,115345),(2264,28507738309),(2265,3897946999361966214),(2266,66450110),(2267,24202299088921),(2268,14663201669268),(2269,20217633197574),(2270,8917344433838780),(2271,8916792932145864),(2272,2092772303757417028),(2273,8353081678959748),(2274,171807),(2275,2310277371435572538382),(2276,65392856),(2277,64584891),(2278,64583327),(2279,2273100447006618365062),(2281,7047339143139972),(2282,16313948932740),(2283,34019063996),(2284,5064866169173584910),(2285,24744125599),(2286,416307545857999120638472),(2287,30655221957),(2288,10068163423644689),(2290,59087520),(2291,1750392832935080982),(2292,4367909821669803170),(2293,4422058708693517474),(2294,66447553),(2295,8671741699261602),(2296,33470893192),(2298,16999253881998),(2299,66450113),(2300,65376961),(2302,896327197102511504921),(2303,47270111824),(2304,25953923248),(2305,121515),(2306,30256766624),(2307,2092772303757417033),(2308,9857679029449236),(2309,17417875035268),(2310,48349106760),(2311,15696548432533),(2312,1117615574777223197204),(2313,13837222890641),(2314,8316453904472613),(2315,15969947823752),(2316,7614145052117001),(2319,33619018399),(2320,29175922847),(2321,15146922623130),(2322,62494398),(2323,17419639814317),(2324,11759150178277902),(2325,185097),(2326,970295055904879676420),(2327,25953925265),(2328,15143559839380),(2329,27686674054),(2330,13081841319566),(2332,14112767688340),(2333,4229353912158741),(2334,20148926335048),(2335,55932576),(2336,31193145008),(2337,31192879792),(2338,14252497264802),(2339,8389991567293602),(2340,8354456611145864),(2341,7931630646825108),(2342,13288138162335),(2343,4293278460916555279),(2344,8177439543233672),(2345,16314218419850),(2346,2198916836179791387780),(2347,7614279932783750),(2348,14871377054856),(2349,1356409126571194286091281),(2351,31192866961),(2352,31184733832),(2353,16248989376655),(2354,2004973011832383542404),(2356,3252647643033599254030),(2359,4257037724305607188),(2360,32126884011),(2361,4511354647738386477),(2362,181009),(2363,25953925296),(2364,66443452),(2365,16655125669525),(2366,4404040798633553060),(2367,4259576243158081680),(2368,55937177),(2369,31326309001),(2370,61437099),(2371,1750639124755791386),(2372,31058927306),(2373,11758256689549838),(2374,14389802781321),(2375,10316525698324524),(2376,20079520533001),(2377,17144228180121),(2378,185127),(2379,20286365288520),(2380,32126883471),(2381,14177456430726),(2382,20218436406790),(2383,15968868846756),(2384,39489129999),(2385,24753937369160),(2386,3912690526609957),(2387,12944004434081),(2388,27690343953),(2389,20217230544393),(2390,20218436406793),(2391,25579782195251),(2392,25579782170149),(2393,9293624185197060),(2394,4548371017479828117),(2395,3717731396601003535),(2396,4510297602476296858),(2397,10492439491008010),(2398,150281),(2399,142089),(2400,10310672439315460),(2401,19662107328025),(2402,21043878585874),(2403,14180011031695),(2404,26747192501778),(2405,48847019),(2406,185109),(2407,17205151221402),(2408,6836920775150724),(2409,4546887269033189903),(2410,32123213455),(2411,27425579143),(2412,66450073),(2413,8812404820239514),(2414,66422459),(2415,8668436978551967),(2416,34012239035),(2417,13426108432414),(2418,33484276377),(2419,14871644696217),(2420,33471426201),(2421,29046966420),(2423,54632131),(2424,54363793),(2425,27028959889),(2426,17209452237983),(2427,66422431),(2428,7262026318266961),(2429,8918784988201553),(2430,1811173830294194124847),(2431,29042241177),(2432,4259644135578884772),(2433,4511354647482300075),(2434,7894724098670103),(2435,25953398944),(2436,50690208),(2437,34010924689),(2438,34022742236),(2439,4277344074705498272),(2440,17070935552585),(2441,32808217284),(2442,2254868888900379158674),(2443,25952334481),(2444,34007773329),(2445,34022480060),(2446,33471410838),(2447,17350645350497),(2448,11758256690336270),(2449,59091652),(2450,56732355),(2451,8916104796272287),(2452,2328765360748401608852),(2453,15143559574164),(2454,4512271781109266082),(2455,34022474448),(2456,29033050774),(2457,64072345),(2458,21515020424),(2459,27019784852),(2460,3393263881845549202),(2461,6556824218963076),(2462,1996074744839839223940),(2463,2254040225876890908720),(2464,16929735394966),(2465,182212840132694432024442494014478),(2466,14664681468548),(2467,25953393312),(2468,33074284182),(2469,739295614441812929553),(2470,21244223109),(2471,2898338761752725707290),(2472,1996074744839822970500),(2473,10066997341336593),(2474,12944004433556),(2475,14664677542548),(2476,5048294946381771284),(2477,3970569472207303819),(2478,12426759483957768),(2479,8354667612443272),(2480,13288141058224),(2481,9575653086346769),(2482,13288140271264),(2483,13288141058208),(2484,13288140271280),(2485,4546677825093513737),(2487,19661701529113),(2488,62489275),(2489,32805062804),(2490,29212224527368),(2491,17208512713882),(2492,21043475932693),(2493,16383071558791),(2494,8883537143519956),(2495,16796194261652),(2496,13288408694929),(2497,14041903603844),(2498,50689681),(2499,16317309627028),(2500,62487735),(2501,10068163423646225),(2502,14042574692484),(2503,6019629290723229201),(2504,17350658479828),(2505,14937676148402),(2506,10877042234505),(2507,25550747306),(2508,8812271682297498),(2509,31460258987),(2510,17209452237973),(2511,28323174425102),(2512,2143143165615973404292),(2514,21244223110),(2515,9892312562015240),(2516,21244223113),(2517,14041896522887),(2518,14041900195983),(2519,50672273),(2520,6486455074496136),(2521,7297070828166278),(2522,7894094072544799),(2524,4512024802240328875),(2525,14256553936849412),(2527,2328765677407750408340),(2528,60141781),(2530,34022720674),(2531,65658039),(2532,1443336614530523662),(2535,31736283793),(2536,14501465305652232),(2537,65658067),(2539,9575655502782990),(2540,14183645927050),(2541,1182624552851231319619226),(2542,8813023832140958),(2543,8918576948407454),(2544,16315023724741),(2545,14041767813252),(2546,4457804446957126804),(2547,66421922),(2549,11757019469455886),(2550,11758256690334734),(2551,16248987803793),(2552,3428374985120964127),(2553,3814408644983833504785),(2555,2310156205478112212106),(2556,17341752835615),(2558,28642218649),(2559,115407),(2560,11497396838026),(2561,4511847916963993803),(2562,29577003156),(2563,30248091796),(2564,6556808893985823),(2565,28637741210),(2566,4902735617424890888),(2567,8880637318020623),(2568,10103418794548232),(2570,28509049029),(2571,39217809929),(2573,3500503231390880388),(2574,33618242231),(2575,6020686059509407263),(2576,23025192283150),(2577,16317309628629),(2578,17212935335591),(2579,25550747299),(2580,32126619279),(2581,16930540701334),(2582,19662508932622),(2583,188199),(2584,14595424340612),(2585,39220169225),(2586,3392699272799476261),(2587,33603810979),(2588,27836124305),(2590,17210521779362)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34985,get4 s34985 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34985 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x832c83a0f58c763cb900a30fa22d818ca868f35cc70c794fd64ec31e8c183a1649ce965fb59173178c9925eca7229e897a06c4fbb2fa8fb9641c0aa16284590eac31e0ea58bf7599cd62ca9d5161bc5c28e7586338985115accc763f688264034843210a635112caae11255432aa9ffe41755373df9035549c2763df851e389902551fcb8e0e8541330183894eec3c22624f332a798aa3cc93b749289a94d4c3c281852cb3f99025430c9962484f131efa081376c7729834bfb38a85152d5d3ba4eda7ce5e7496f50486a91d5c31a21683810d1cf4a0dd83462fe83d62d58a862a78aae96c8f662fa953654e998249a8de60bd875627689d29ee896e4b24b572fe83463768b568ff8f12731952a54991d93c4d53654e92a92d5d3522d58dda0d18bfa0f58f4a0dd924a070893a4308296625a63a3d9a2aa9ef8f121d5a6812d5d3523768bfa0f5834651f924a8ff8b5551fc1c224e986d4d4cf4a376947e520834664891db3c4a2a9376c3463d98bfa0628dda476831a216838259a914a3cc924a39da3fe4098fce4d4a7fa55195424aa53533d990263f38b4a66251db06283463d98bfa3d2935259a924a8ff89aa4528f3239d90263f391d94d4cdda0d18f4a21388668da9865476d9129fe9929376c18a0d18f662fe8bea0f591da0c68dda59a8382492914a3cca3fe39d90262d294be52e993a370a215376c3462fe83d6213a36a376a3fe2d29969476cbfa0f583463d28dda8ff98f673198fd376c3463d989b64924dc33768dc285c4b576559cc665849ab0e183822d589a9283d1fe0708a0d2fec34609c81ca32183760fd8bfa2a78aae4764bfb321837607283f688782720d18bfa5b451db8fc96b12fecf662fe8fce64597bd2fecc860dd81ca0fd8f6626d924a8ff818a09c8f4a31c8bfa5a7831a0e0914a2d2a3f25ad4bfb3d9884e40a90323f78bfa21c96753ccd0d647692062d48a552fee3fe4d593525a48f326f449b706281c247f966a213903239d89b50d1c3460d7a3110d1c01a0d18a9e66e434700699ba2fe831a0d1801a062986259a8382492914a8ff98bd618cbfa0d183d6006885a65c4bfb0d183d63d2801a63e991e2a7818a618966a492a3fe649a7fa64392464528bfa0e0586321998610d1c1ca32183760fda21e09c801a5b842730728c860dd82d60fda21e09c42e700e804606c42730b58c860dd81ca0fd82720d182e54b2c93285c40e306180e146ed1ba4984f333cc8bce4b24273321837607282d60fda21e09c58bb0caa6753e5cb9e3e542c72e882c5042cbe6042589338aa735611c6e61ef904e4b0851d60acc768df419f0ee819d5bcca9a92d53d7059a32147ecf7e60a47df2a2a3010dec0661f743473d9a19e5188e964f58b72244897a40c8fde06c88e201189de3f042e72ed81ca0dd8c860fd82728fc83462d282e50d1c1ca0dd8c860fd82728fc8f660a68f4a0d1831a24e8c160de818a37498450d1d906648829a062837a0e18bfa213a36e40c924a39da7e509cc37632181ca0fd91fa006a0ca83781c249290d644b90d287198ba2ed829a0dd8c8607283f62b782723238a9e624a0420d1861637b8e763b580e239b982109ccbb65bc955609c60df0a6a0dd62ee0ca0dd8c8607283f600691fa0a6a0de66e8bb662e9991837c31a8108379832cf4a00699311e5c79640c42e7070924a0b98aae62ea3fe66c42e766082e6662514b2eb98b90b9ca9e8ff427324b828e1ec8bca058825209c914a90c82e562ecaae06298b927bc9ee38b607b2dca0dd641ca9e2ab99053d2cf4a209a311810c18a0619891613c862219984d731c27e8a95997062a842294591739d98c15bdcfe65ef4f4b5bd83d60f4801a3d298d73d9a2793d2cc720ca8fe625099ba58d99722a798d662a924a8ff8f4a67058d721998a5630d02a213818a2a7890a2d58b528e38c0e1d258bf670a7fa66458bb257837d62aca9e59a588f066890942eca9e0628bae491895e492837e47f90b9616cdea3f057e737a84d955ac19a55a56f705b96f55e1d2de29356f732183765bd83f55c0c9ea9bd56f73f9888a4bf902d5bccc4667056c32f3a14959ecd4e28e566b47f81c206283860e08b628b056170a683853cfc7663cf55e3061a7ad577c7660498dee56555cf2f9a5fd56ecfce2118c769e2900e011802a90555b3022a7c5565cbe690b830555ac8660e155671ce84d9558c87262a555f3f9832a1f9a0e61b58b825f955072dda64a9f2550321985e20619c7953fcb165e154633a58de1513c5e607954135c086a14c7ca9e64d531b8109f6a14b9fc54c5ce662b78a394bfc32a0d7817a1b587e54b3c95a867529f105a6a9497c4b23b551f31c896793ead0a64724f973118b2d3d8cb1e2c686513d2cc722c4914e9404f3f049a0a53c6cdee2724de327a955d374c892364c82e55d4c8b182a6c12fdc19a58a4b6728a8a2229c4a434709271284c3623104a0f06289b50b0c26e0b049b72d98b62295493b0c68a0d21fc9ea2af97dd) (ReplayFast.packedGroup 6 0x8c8d123578da249ba17a3b2a5420279d7a11f9b4d141c52a7029de27709dda16c878a3448d5e1418da24639119113ddd214a9e1d037c6361488d4a022817e0c9a22a39c8e0a3838df69bf958e0379dd2693852a815836e78740df0c9a22a04d80de113852a0aa89a67049dee1969e0278c8b2a4c985e60738961269c36e1999a4281549636d384b280e89023ed9965113dc0a7389de277985b22ca989d037c0de7389de6092cd2691b40df04b852a0aa80de695824a78c42ab05083266889cee0db8c41037cee23498906100806e08c8b2a098932642790ae177a14286d8eca33091d2410850618c82aa1138f5e258a1c21938f061e78bba0378aa636589a647791623e786cd18dc52238da88a76d840214a852678a9d5e0d9808a73f817e1a58136795a6fe1999c265639dfe78f82323b889063498b2a01b932609881ce42790ae6d8a1b6474904212c86361938f0679384e63658cc1a22c546150852e74e9da202283661a59dbe3468666766915b737a6fe76fa46e5639da938ddd96777853614e9d3e772808a0d99ce24568e3619986967709de69bfa88a91bcb2a01ba1b1456c366022884620b866619e915a6549dc277186be1c59d6e5b2847e0be515b73886661a59dc2779a6fe08ca46e45680ae870a88b5639dd132dc3e232d6887068a14d8a2e28a235669f1fda69da20e68a252635b2f8a359489cbe23db8752489687f01d8129912e44a0b168770398a9a07850db216871a4368c15a10c136905484b31d8849a0cdaaa6a986be69b4103040a14d912d21e47f8a495f1cf668e54f3b2f38f3a5f1479791287959fecdf29fe66a73d9a39932ac18ea0643ef0fb8ca983de6a683d95e17ffc93a2aa9ffd9a9c8669a947d723587d6831682f039a22223481e91dbc3b61db44633f384614cacc763f3814e4ca900da09c2928474e1f38789f9943c3e694368132dea7759fecbe227650c334490c19fdc3363f9889e1f967eb7d79f0a1689cb59f9c3b682e614785184596cadb2a2659ccd23bdd96772853274f482339a88211bedba63b041af43592064348c82257819a06b8a5918ec63a22086fa1a9847623b470b0f58709615c03a01181b92c9c41610487ed0bfc2b22c984b60bf572709ea6695c4ccea194570f61597125c988565c35713214885e5c4538f0c793924e3a0a1615c85aa044d2b34aa82d610d8565c5886e61067d30ae82b222967cb82a8a5e27e67b73a597bd9ebc32a1f3a0e59eac0e61e1679b09d9862938902558bca4a2eb8c4a58b625b08781fa0e85b33896a42a6cc9f19896de8e7b1852e79a470b0ae875e896a21a2dd87099e5c27a88684a21a8603b3e98f9e80e57df30b90293a2ce8a5f7474b2578a9a0628749963cea66e9632b0e5a58d85ac72e85aa46d891c8c6368873245f9279863c05e34389962ca8926475ca4236a506b1638e8121ec95e2f0a32a4758fa641aa221053cfce31d831e0f0887a2db8b762de9026053a0b90f1c3be23d43af20c8c5a89143a7225882e0ef831e8bc837208ec28a08e407b22583c60ac83a60eba18e2dd80799e1d3ce3a8914158bd2de323484339a88412b2cace2b254133209202483909a43794114b1d2c634053274c9962d9ddcc5e9dd676f228a76d9decc5e2f6a7770f08ca16e9c9de3f797bd1dbc2b209e876e6e9676f0b293514cac31e28d53273f3932a4c9a7898facfce31d914240b8b823dfa5ea229637b8fa903559ecae23998c5a40390068de8c3659e48233f6882240367472f68f663ec60672e18b6e81967373978d019bdcf3634c8fb59b6c5ee44f910295066ab3d990319a0d4025018c0199dd03a5ef983983bcb162c68c2a30ba0ed865cd26865663734e8951976ca06264892196cc6567664cab2f78ca9936c06a93661972ca864e8658f0d95ecb2a193a1963c14ab32918ab186ccee208ca1b1457d15e4108f01936cd22936650f20b88f993ad0f22caa775936c54a418a11681364d798f9551933d8a6628903a61e47931e48429927e4ce778a49e70a64cf933859a16f9d6d933dc0a1639c0192ed93e2a69959749e4ba01a807274964bb740806e7ae4ef33b98ef21ac64b708c825d91bcee218c643b34a806a10a6277019a27603b44ff3458429051c6be0514007443911e116800613f55370b2953690dcc3e0ec64131c5a41190bc19a0a983858fdce9688ea3dd888cbbe88863e73128aaa8db63c722597b18e8c0b2919639f0c783b18dfc9fe2c8891e8d89b55484c19a219838294392118dcc27e0f5a37186bc2322ca8ee2097a1ae3c2635708c82598cfc04a00b817d8c8c04600a817d8c0cd4e8ef62c327c8a818a9c03601081b989de57a0fe6263052851d88be4ea079621713684ca02e8471884c89e0cda3968228b9296a83b1051e17a86da55632e863101ec30a0c080b201e8145880d18a1e861e70c682a621b838908ec35208e61d33428d6a2668da586edd4a1499da1852c0b204a802206e611b3f9a7b5842c14e8fa60df2f4a275)) (q (ReplayFast.packedGroup 6 0x26084e676f869e1a586767379da2766805e0b7854608c9d9611d9d6a02888d91bac0b674e849e19e9d961519da1139c0b674e809226084e675a84761209d9676c85463e89da236b869249c927e73790a241f805e0b79de1139cd1a02d9d3a024898202884e6737805e0b780f241b908248d86c27668666768854676584a676c8fa222c46c308c8145139cd1a02d9d3a02489821a486727689d9a15186be76584a676c8fa235a89a68dd409302d9d3a1b09b3e13984a611d849e76c9d6a7678d0a35a86ea76a8d5602589522c8809276f8fa2318867276686be3c3a55638de17a4ac4c630258d560249dbe3e889528588c628379cde5b082de38d96b9024c09635589522c8809219d9cde766805e0b7823292d814642746eb13980b674e84a676c847675a8d6a1b09b3e028849e767806626586ea76f869e19d9cde76682de08c88db03c814641b46eb2658d0a3e8a18e36a9cde49c8672490a55e76644e77658546768836602d9d3a0229d961519da21a59dbe34686c26cf9cde01786ea76aa8622c8866619e9d9a76782323b882de097909e42b81464109d6a3c1848213946eb01780b674e9d961519da21a59dbe3468b2a1ba80ae49f88da767a1861999d99236c47a12b9d6a76c8d6a2658da51bac05e02d9d3a7658546768869676f8d1a193899676c84ae76786660b7a1ae76646c302d9d3a38c807e12c9db234286c27658546768869676f847e12a9d6a7678d6a3e88da249b927285e91c26419c0607c80b218d812a999836627fa862737a1c276a46c302d84a274e467f870806e2ca850502dc54214d9d9619f9b3e12d853638c911a02d806a3d740b714d8e324468f5e1069cfe14d867e6cf85427658d2238c911a10a90e243b90f685e90a648d9e3e62680b62609a4236940b708580761229d6a1ba812a02680b202da37682e881a20b86ba1b088a676946eb1229d6a01d82d60419e5604e813670180aa8dd86ba1af86c27669da61eb88da1ba83a22295e57206a3560969d9a08b800a10580568dd8cf61ae865178fc5361509d9619f84be6cf5a4f27f8921690cd6a1229d69688c9baa20812919fc41a19f9cfe38c9e3e690806214d85427658d22a1990ee43c90a602b907e9769dae68890c23af9db1688c062446836668882de0968266002891e03c467f38c841a78f9a4214d8d22446868219f86566939a22766a43a2ca8ee243ba1923c25e3f14d8e324469e3e0d99a220b79d9e795868276f5e5714d8e324469e3e0d99a220b79d9e96c8e324468366688a43a43ba1929588e32446854214d83666889d9678f82de76784ba3e69899793c2329625e3f14d8e324468f5e14d8d2238c808e018842a43b90f2429907e77889820998b2298d894a6268e372898e3577fc34e3105de303c800a0965a436909d5173fdd4614d9d9d695dd3a757853a7525a4f76f85367955a4378f853676a5a239379cdd626ddb214d9e4d463cd3a456c08e253a122869511b446854aa1a511b76d853278a4fab35aa1453d7c3667374e372669dad365cdaa91580f1269e52a36a49630a4a6fd23bc8ee7868fa679448ef3e78f9a78444e73e89db10c9ca4236b412f33a8e71037c63614880de04b84e623b836e0d3832685d884639c48ef23b852a86e43270db8325139da3e1499a350c9c3661398d460c99d521499dd1139dce21499cd50c9cd4234c8d06148806e0c99de674f9dda1399b4234a899693a44e701d817e00c84e690e45073ea8265139cb2a01b90ee43c90a602b826619382d6113c98204a43273508d3234185267569d661139b3601d8325113c06e265864e02b927e906432714883669c38d46350852662f93261779d6634c9d5a341817e04d9bfe0759d563a79d623e68e023578da249b82ab48c8e7d04bc0de148863668e9d9674e853e76883660db834e737806a85d812e39c8d0634c8d423519db276f9daa2ca842a43b90f242980ae099864e0b589822659bae6cf412f14f884676840df14886360228d4a05f83260379a3a875812e76aa816869412f037852218d808a352817e68ea1d676881367019d960c9812e1a7868a737a22a0dc9d9e39c8c6a382a72276e8f8637a9db23448d5e368a24649b82de85e9b3e950847e75a412f0379dbe148808a05f81367019d9618da33e8c8812e76686721969cde9bf9d9e2ca932617781ce6cf84b276c8fb63e9989904bddbe3499a3a050832635285220228ee204b8e723838c420da915904bda3a0c98d4a31da22a81586868b99d9e3568dbe8669db2864927a13b40df148808a05f8636352a33e8c880de0d982920da86721a78686907844e04b852a68f9de67709dc6815878a3838e723f6a1fe2408f9e23298f904bc9061008d4a1489dca6929e0277b9e328158ee23498e0e39c8fda87fa2e62408d5a2348f9e86698fa4ac84e633040df1008522022817e04d832604b8636352a22a39c8df63838e0a037869619d837231a90b69c88f8637a844e24185060aa9c1278b9dee789806e) (ReplayFast.packedGroup 6 0x728fa23c182de03d907e4af46eb35586661a5869212884a611d86ea2079e467839df67929b7673d9d861af8fa20b7823285a481f28991591bac47612984a219986961a48dfe1ba9cfa7949dfa6d79e1276282de0178d1a1b080a24a1906e03a80f22a98e391bac47612886661a58692342881e2808b0a7649d722668dae3b886e9207cd0a35a881e6d29b2e6d99b463e8840710190a9207cd6a26680a2874926e49fa17a86d907e0ff845e137881e1af9cea7939e19207ddea1899ce5141c4e208d809214b853a1489e1e7729e0212884a611d9b4e7899d7a35a80a21419e22266a1d249b927e85e907e11786be77b867273b86270b7805e03c45070228226289958e05f926631a813a0dc44e308d809214b853a02d8e3214884e2695849e77244e319e86263429d3e754808e20784e27558a2605f836e0d9814204d9bfe141848674d8d6a16883fe4439236269898236949a72529b824aea13e2bf8b723ab8a81138c4e22079a36342899a0db834e095848674d892a8749d6249ba17a0ff859e4079d4d24acd5e369926e85e85a60ff481f342821607e82267559b366ff899a18d848674d463735a8da694aa0f9189c67a74f84ba7564257023914e8d14237024852e02d89a608d8256189867a0198d1e37f9d3e7568ebe2ff462709580d608d89a602480b61899cfe756892a0be9cd60b7852e74f806618d866e7508232051c1464278259051c48e0519d3518dc52e74f806634786369768ebe755463724698be7599cd60b78d1e18d852e74f96da472a19246fa17a20c881e3c38f0a5a9969232e871a1378456259c48e74d492b0d989a522cc40204c809e3b24627095823626986260d986967949e120199cfa0b788b21999df922ccd1e86b462709589a6024852e1a48066347869612986667719ce27799dc20b7a1ad095c236269809214b82561899b421299b5d189c4b21a59e521a4866673e862677e425702d809214b823674f9b3612f9d5908dc9a6024852e02d82362658366095850719e9d3e138c4b66cd425708d8996024852e02d82567359b2e1289ce1095c236263899626089a62468906024852e02d806e0959d3e73f84e222c9d4219b9d6662f8fa26cd807614b9d3e01b8522280892a6ff896602c89fe04aa1c20b5850524acd6a34785a202aa14522cdb3601d840208c88b28d582d604a8a0202680b235a9bfe83e813241548b3427840786da17a2808d6a1af84561378405193cff63ffa3462869dfd18dc36e2d3425708d8996269809214b86960959de61289b65095c236265809214b82566d284a27714257269866608d899609586261289b45189cd1e91b44e308582266d642572ca806e08d898e2658d1e024852e38c9b427759dc2086a18618d89fe24a4237269809202d8236019806e330825614b84a222c425714b84e26d04237269809214b80b608d8cba35a825608d8d6a32e89a619380b6024852e37f89a608d862635a8a020278d5e3479d36758848673f8b6a9768eae7554b6b474908203c82de33046273578d6a34786262808b6a6ff9d3675881fa030a46629a8bff7558a0697680ae4a58e392dacd6a32e864f127847675d86961939d91189cd6a32e825774f9d6e11e8696771864e7794237269809214b80b609582361899d3e1389d6e22c847a1a59dc67798fa28638366738462709582362698d1e148862611d8b0a7008daa022813607e927205f91c2693462702d825608d8d1e0248dfe6ff9d3607e80c21219cfe919862624880ae49f8fa636a462728f9bfe3478a067558da629a926e758923239e425718989a63478906024840202d813283e8c6249b927249f91c241f892624889fe2da8a0202780f23b282562ff8476330c3667354bff0d99cd92dac09214b80b674f9d6e037847e072a5666d04b0b127847675d8fa21a59d91280ca026ce84766cd4a0312284a274d4627347a52d08dc23623689a6347809214b80b614888b213884a212d896673f89fe248836646f91ca02b9cd685e90a649f845a1158daa002871e09644e374f84aa1a59dc60d99de61899ce108dc9a6347809237f852e10080b614884e216885a608d88b23699272470892227f8a0625980de0869dd5259c4a26ff8076085a30522cdb366d0849e6d286960d99b666cb86273e888b108dcd1e24180a2318926e49c927e85e8cc23b291c241fa5562c2a5da430892603c80ee0a886263d68a022ea8256079908642391fe08d8a522ff89662da4c633478da5269cd1e024852e14e80b638c85226959dca022849e12884a611d9e026d39e2675e806626580a235a88da1689c1204d81fa05f89fe43091be02b91d285e927e420a55636a871e03c48db35a8996347a52e0ff48b301b8d1e139a57a02b8cba49f8d9d1bad2724908f01193cfa23478f028768dad139c06e1934093024898202d9d3a1ba9d9e1399b3e12c84a211f9db27659d6a3428d6a1518da6768926e1a5866685ea1b676f9d9a3b8a12d139c6ea76780b674e8092))) (q (q (ReplayFast.packedGroup 6 0x42698264b3981923fd40a50384e209d8f7e22497d640c902a5e78e763a58c3e60988fe56a8a9e063892201e970a21c8f31248c8aa59986fe4a299ee5c248ff22aa70233086fd06bc4e206b880a222905106bd7ba502940e5f588fe3cd8d4234d983a3d581ae0e9970906bcb9e0a9886e0c6892206b979d248e0623b041af21b82a639d8e96609819a8798f3206b95aa602861e9f748ff5f597ba2c88c463bf940a5038b9e23f983a3d3a7223d58cde3ba8f728fda43e40a9026609970a213979e39d819a0a9a1e63cc90ce06b95aa36c980a3e5891a8c548ff5f5940a50384e287392aa8388f1622596663eb979e6f4970a4a286162484667199983223f8b4a60e48ff199840640e800e1388f4623f97093d1c40640e800e20b801a40e869300384e2983466710184e23f386661a48f4660b93f64fc903a003a3c65bf8f5b31d883a006900e9e189011f0cc4a55046933f38692319a1011a4c666101982e40e8f59199c4061388f665fb8e763cb87c23eea2a24fd93f25968be25ff91da4f498121a486666074ff748390de1d54f5f01990c13d6e3da003440710198353c2ce8638b43c722583c53c1c8929c48e8e47e48ff22586160ef88fd3c0c03e01482d29a441eb039895e0638a9a07aa2ae2954ee38a2a221370cf662f88dc23f04e3b1bf84e21878d9f20b8901330c3ea9c04c6321da42d2ffcc7228e4b6b3d99ba69494b337bc9c761689f19280c91e1f7466731286651a4c6925648aa260349674f093be9f348bf0c7993a02183710ebcb760eb8ca521ee206235481f2b8978d138c73a20783da1da881e1c488be1388c5e5ee96663d582a22f0a35e88da0d656a980a60980e68888c7e2578a9a21e90be2c191ea60c89a2246a645138c8be5ed96620a8896660b8b062ea881e1388712317a35e88da0d65699806608a22231f895e2a690b248b91fe3d4903239d958a5e74967501940220784e22f1a8269e08f226f4a68122fc81e31684e28898fce2dd902e3268e9e4038682400481f22f8fce20793fe4fea789207c4e222fa36a1d6881e00349232a18ed122fc76a1ab875a00344e31d6876a2d584e21d9873a003892225988a63f98c5e206832a96794fe22fa35e28095a922fc81a3f9a0525ac866222f4a03317a236835a78a28097ba5c2980a6098bc23d582a25bc905d2c2cc7e2a680e621e49671c48c5e0f0a7760c78b762de8b9a2cc83a28d7a40a61589664bca32e56a49671788965269c8464ca496707281823178ca62a19016902985685289a628080e625981ea6d982a24228f9a8ac97ad280d34a9f39665269d3de8cb9809259c0e69d3a221248c00e1c497b659882a2317a35e56985e288d9806039a22242c90be070908e41797060f0a7760c78ca62de83a22a19be522fc32a96d44e31da800e13886ad207c6ae141d03a141479f2a7872f23599ea8ff46eb3198fce46446af60d903a60e46931a48a9660546936008a8e5fd466b3128c8d199d0ca29244e3138850750094069f344e340e84074ff93fa9f3436f4df93829f3434f9dd9709097c09e26580ee9158dad08dcd1226391d6248414725e81bd02dca26748409302d8092097823675484e273f852e74f8e3269585221419d56051821607e9b366ff809e072836605b9cd60b7805e03a8366735805e0b7907242090a248da356750866e759918e7568fa22668dad051c0b6024825e08d9d521389cfe14b9d3e38c9a5614881461419a360db834e0d9882e21182563e99d5a34e866a19b84063aa9d61101c406199466b3e79d65199cf861ab8eea3d3a0fe93344071698965051c25e02d852238c9a56024852e74f84e273f82367548506755890e68d866675081467568d0a0db834e0d9882e2068256735866a7588d5e101899a0b7805e367a59a8d5466b4079d4e22f879e63e946a87344073578405051c0b602484e20978e326959cfe08d9d52148852e74f8666750836605184be6cd4147735823214b9d3e0b7805e0514667023866a735881a1999d5a12f88466cd82fa0b796e22d28de698d46671419d5619b9d66346866a735808e68d8dfe0db834e0958ef619986ea49b92720b7a17a48f9b361229d3635aa0fa6ff81361a446eb346866649c927a48f917e1cb86ba19480421a4c17e27f8e39199cdae368899a35a8a01141c08e68d82262899d2205f9d5a0db8366206804205081368159cd62699bfe26089ba6cd82de017809e03c907241e90a245f82668d58b2275090b63bd9d666ee8651097c4e208d809214b85060979dd2782869679084a678e8fa20d99cf21999df208c8ee2346869245786311a4c6be11d9d81097c506138809214b80b602586921a586661ba9dc67799ce27708d1a3b882322079dd62c29dda12c84826d09d6e0b7805e1b080a241b909e03c825e2608b22a184b0b08c8ee23468fa22c29b4211f9d6e35a86be368863284e92712c2cfa208c899a0b7805e36b92724288259207c0962899d22858958e94680de77689822c89b42) (ReplayFast.packedGroup 6 0x410c2b298e41134438ce2044803e3d9a5ee42d904211c94660a887162d2954631187ba03590c253e8d7a4d08dea1868809443c1129de90df97b9551432c1ba82e50c31da926942dc3c62a58a8697da32653e50b32bba32513ac19a50d411342ca0c6070924a0c6885a22a811284184e942bc3c6012803e0728a9e06286660d181b68ff9c1e2b794e513ac2d60f1804a00f95522ed866a548816e06d934206284e919aca8e19a44eb55481ca2a784ea19983f654894fa2b79c1d044d0b283190d642390d287183c62f68c5e48a81122a1a1064d090ae88d94f942ce1064ec50af0a6818aa0b50ab2f6a1f541ecaf68c94bff24389162ff5043228804a00f82ca81c81ba8e74f6f317832a53f496f3db90a920ccfda20c43c70f194b625b952e40e907a54c496f317896e4d983c652d904254c953a96ea5ee8d7a23652093a24c8a7aa538504325b805200f8bda3d9a6929dd87360b450172b8a33525bd0ae0f194b640e953254e8f6697b8fce974a5ba9ee48330cd94fd0f1c3c65ea95390f1c3c654e461320b890e33d875e940827a25b43c70f1953242c9456520883254b83f231693661c782a20f397b24e8884e96183e643490168718612538a2224c8483320c83c654c86161d6904224050b3893953942bc3da54b50ab2f6a691422c1ba9f9507b84195390f1c3c641e4f3b4469a550f1c82e1d88f3a0f193a13cec77e467952e20b87623ce952a33d80520c68f664229456194886e42a83d69e5890142ad4560a983763c08be28f394e297c8aae05b9321422d19e54b8f3a54a8c462e7882e1d8889223d83de4c883465429ffe50b507b3819481410c01a0ef93a12e5cc2e2e5500337e8d2238fa1169484fff38591cd3eee22e3234fb37188fa67154faf7e78f9e7f44f5b3e99fa9005ce620054f4723c890208083969ca4e3b2de857932ac68a3ec4c9704da75691942870a1a269301cdea3b14b5713197fa13649a73108a1a8d147373db87521cd49473db8dea1d48fc1248c6223d586c9246c3d26ad480b1da84d51cdcbda616470b20b870918ec2b29f944e31cd880a18e436f0398bba0a697a63e98cc10d3d6f24268c068f0407b2488b56003836e01ea7fe6098f5a88d834e3298c9a2dd8bde3eb8caa38e84e26018a9a03983c25c2818a33089b6234a7a1138c07a0db8b560038f5a88d980a0d38c9a2f78fae1c88ca69ff982633089450d3c07a0db8b560038f5a88da7fe6098a862be8ae238e8f461388c96246980a2698fae1c88cc20d34a57228a711246c92201e8a56248836e01ea7fe609a236601895e2ef80e63ee891a247982e2d182528ee834d3eec0e62ef836e01ea7fe609895e26891de47f903e251c3c25c244e3248836e01e8ae23d6a2368928fae60e807a2cd8f462d5800e0db84e21c889453ebc36e5994f5b3178079251c94660c891e6024f470db981938ec36e56a4cc30628a9a257829a8eca22132ae35e01e494778297f22518d3a23b4b57185807a0f984e23674a570f69661269c3da01e49673e99c210dbc07a0db800e0ebcc5a15e83e60eb436f01ea35e01e836e221e7762db89a50dbc07a0f689220db9662569970622198220628b566018bbe29589652d5e2de01e488701e8c5a835436f0db807a316a0d64fa93ee9f3436f0db807a8b793de4f6a7cd0dbcb56221818a0db4b572d588852c8cf562c8a8592d5ca562ee836e259ca9a257807a0f68fce25990d6481903e2938c0e8c78b763d4a1f65bc829a5954967a168965295ca9a257807a0f68fce09da78e2d58e76295920e4379096a0680e658e87565934b6b103840a1324b230a996f1248c07a2f684e23d9985923fdc761bfc39606f4693868986d199c18a45298aa4ed45073da8db63f0440718783eb0f7890101ec07a141800e20e85061998b220fa86fe1a443eb01e8506003a3c68938fce10184e283283ea5ed93be4f08f5a5ba43eb01e8506003a3c610186662d5836e13888320fa8fce4448c462e7888655093e24f9a7cd221d2f24bba7cd0fac3ea8944507101807a141a10601e46af84583f906bca8e8f3407b101866631184e2503940a01e800e1ab8f6649a980a2218efe06b95aa4918aae492924e49891fe36c90963e5891e60688fe2da9ba65998fc20398b72867982632a979d23fce763a598265e8979d221c4e206441af101866601e800e1ab84e2502940e06b8fae83841af101866601e800e1ab807a00384e23d98fc22dc8efe49a980a502940e3c58f366f4a67630da8726098a968ff924e36c8f9605b891e606407b22a8c462c884e223f97ba06b807a59986fe248970a225888691097d65e7a2a221a983a1c79e05248c07a5998cc256a8b2231188fe5ee82a213889223d48f5632f983a5f5926a21b831a6028aae8f34cc322a8b2238e807b2c88c4623f81ae5ee940a50384e201ea5ca5c2983a3d5892298b95a9248c1ca24897d69b88e763a5979e561982621d8f31248c2a62e78b0631e886e0c68c168f390d22a78aaa)) (q (ReplayFast.packedGroup 6 0x1e90ae0718c164d350af06b877e33b804a0f1884a146831a0dd803e5eca21e21381c68bb81c2492866a5098c1706684de701470b1c290160068bb2184837606b83c633b8cfe4de946621b871e305a17e0708252492882e19a952231c816e0dc934230f818a42b8a9e54189091c2d016006837606b83c633b8cf60128ce2334803e22481c651088729f8461306b81120f5877e33d80521c2865220b827a886861288384a21d7a671443c18a70b470b2248709437c092709501740581ae00b8b1643793b231da21e3f3884a8d150df4ec90cb1d6a631405c1ae1e9c04a00f83be1e9861e3c6c1ba0eac8960ea47a720b83ef0efa4990f3df5a7c9853e79d438b0f381ad0c4c18e4e141af0e281ae40e831206b83ee0e287a61c0936e3c6890e2bd8f7e81c93a61e180d655489d24508c763f38e9a9864f1b0fb87a61c083123c6a33a5544f1b0e2936e4cb81ae1c883c6012803e4e983f606d818a1ce9c0d1e9c31257383ed0c4c1ae0fb838a0f1831281a8702516936e1e98f1a4cb8af61df890e244955297b93a69ef87862dda4313c6c852554a5ee21293a64ff831a06287f61798879323d34697b93790c4c1ae40e838906bc1120e290160f183ee5528c8e4dc8f1a54f890e245a63e31d8fce97b931653f93aa5468312216829a06b4c8f3c6953e5528c462e78be6979933a2a78c8e49281c298fa5fe97b945e30593a9405e2fe0fb4f1b3c6954a314a2353fdc85a0c6818a21e4f1b3c6890e9404f1b24389164dc8bb698f8c664c5951a19aa5ee49293aa070a0c51d2c71688843ef0e281120f1802e012803e0fb8f1a8d790ca06d874a405884a05f474b0f6937a1d2a62200b803e0f6812a2438ff64ce93aa1938a9a039829a0628ae26ca97a53fdc7223fd50cb012803e0f0a7762de90c93fdc02e00f83da04a890e4d0954642d8cc24ec83c28f29b562479521193c95e546933a4ea8a8a1934f5339a80793c6c3ee3c6a35e4c44f1b0fb838a0f194fa405814e21294da4e6807a2a4885a0c6818a179a7913c0c2929b944eb215a69d0fbc38a04484ea0fb903a43744eb0e281120f18f1a3c083c6044838a3c6903a4cb955253b93a6985895e54589e62a284ea4e983c63fd8a4d3c6cf1a40e955253b93a63f38bba2578a9a216831a06283828c78f523dfa60a5bc4f1b55293aa53c8a9e21686653c0d54a4ea933a53ca63e0c68a96985951a2798c4a484943d0fbcf02552438b04494ce0f1890e0e2930e3c6935a0fb94c62eca3165298a9698fa61652b8c4a5faa61652b8fce243a316529895e186877e47f91e29908e769e38cee0128ce200f941e147847216f859a16c9ee50fbcafa0fb4f1b0e2930e04483c63c6a35e5314f1b243a3165298a9605b94ae3128f024e4928a5074f0397ba63d294c8a254d474b2f1a6491c0c90e24487490e2c38a1c094c51d2cbd62bb8f191c0c702535464f0c6864d1c0c3c600b89162c5803e316a2de3f3901631094a652b83122578a9a0f6938e4d6864f0a6a6950e2c3c60e2a06a52994d63f3895e2a789162c58c7697b8c424e48312062914a8c7a1e63df94510e2c1ca19383c62a7811224389124d6a36e0e2924a03580e647f94a637b89d62748b762b794ae279a63e3f390265078e760638a51193c02e2c58c4a53594ae212a3128cd864e8aa438b4d683c62a78112533a36e49292528718b0e5148f7e07283c6012803e26d939206e837f228a2c60b2a435044c1120e294d6635837e8fc874a072802e00f812a338870211ca3e11c0c7723d988921c096fa19b81911d2cf661d88b7a616438b3d9837e635838a04483c68da97ee2138e7644394c64dba24e5e5945a4e98f020a8831a2f8874a53b510f3d9837e07298d604483c600b8ce200f910e446a24e5e584723c08be204aa3e1446ca9e5fb8e764d6a3e649291fe914818e507510f0f197ee39d8fce3d9910e52b8c6e630a5c653f510f0f18a9e3f38f6689397963c08b9a887939e430d88e50950b74de80e653e50b341e94e50dfd0b21d890b242d838a63592e60f1804a00f837e4ba88960ef81ba0ea437f4cb8f662ed926a4be93129b7819a2578a960df50b742c83de20b876289450b38418112535508b492866932ddcca71a8cb671388de15d9c8532ddc9672986be7134b5b0ac804a00f90890e2c3da044838a467a77a4e4438b04483c60e290b29978a86467935a2d68cb64c34b5b2438f2a52f8c4e0a689e60c68b5a6658fca39d97bd42cd19e5354b5b0a68b590e2c11242a919e52b411342d8bda430910e04483c6446838a25bcf663c0438b0c6885a25b829642a90b24d8935e4d389e62578a8a0668a4e8e28389446c3da42dc11242d98d64db510f42d93a604483da4d150b7430910e1df90b64ec8bea22a8b162448f66973a7bd42dd0c2443885a0c690b6446a3ce453c29698e511b2448b162faa5ce3d988aa1df890e9efa502551510f04490c24d183c6243937a42d8f2a4da8b9e3d98fce623934d430c11297b937a) (ReplayFast.packedGroup 6 0x618bf5463d446463943e4579436464903a50751938f181b301490b22b58916244804a00f81b23a58a81463c0526499445457e7fe01449272658925456c13607f8a6a03081b9453c06e865514b5c398410bfc3b60bf4f0b3f88f09443cf7e9e650fb347a5d93ccc18a3cc43c714b83c5430c1f29d44e8b27c8e89139cd2613950bb316a409055c1569ec4bfb0558bf942ce5de014508b978805141ec5e2177800d405cfe69964f6f388a7713dacbc29084f2b007a7413c6c3ba4ab46ef15286ed32dc61a9094c671189829314c33e9ad4b5b31392212d1cbb68a64a4b316a44d26dcc52925496f0a4a6ad218dc0a1099d9520ec4ca0bd84cd032c472032a1a120ccf6a35fa525204ccda11c47a7421908e070925626a4777345806a91e841d1d7c2de03c470331c8c6a86944e3023a1ca28ca4a28ea43f3348a04d0f1c57e04ca5750ebdeaa3e69eb10e2cd2294843830e09d8e1609d690e0c58e15d9db90c4e06e2e4a151080c19a2198381044c4323e340530e280520fc805208083120eb801a91f80529c2811233d83123e18cd23d382020eb801a0dd83c6012803e06d84e24439341138c2021c0803e0dd804a06d811233d83123e18cd23d383ae0068bb201483c624384e2548866a494a1c64d095464de9466062a6b22ca9c191c0e75e1c0805204483123e18cd28dc83d6204802e012827a1d7817e9948562240470301483d643e438b0e283af04495520eb80510e2c1120c48f8698f411396e8053080831204483c6014948e527a2de8d78389014c112014946e40e8311014c2020c481120f1870252387764c18a9e00686160144777044870252382020c4801a18781121c0948e0f1816e51e8a8e014c31204487025238bb208083760f18cee33d80520128ce200f949e071941614797b28938fce066988e701884e408944a1948472702858232d47038d78702080831204483c60e2c3da51d93062a6836e4d542030448776080948e0e28c5e7318fce52747771dd820296e95511ddc38aa0487751e0cc121a3a6251decb928e647770e2889e4d4420308083891cdcf560a8922d199e12a1a78b45080c3123e181120f1890e2458b16244804a00f903a1e9946e98f83369938fda20c889e8e6902e52b8c662dd8b9239d8a8e81b83b206e82021e0820e273438b044938a96e93b10c4c776044831219993890c4c3120eb87360e28312044919e51b47370c4838a1cd8312044877a0eb9449208cc5a208477b1de811219994151dec03e33884720128776071886222a838a0c48bda0f18cf6014819a19986522299c9271286be727877a25b46670eb83131dd83120e281120f1948e199889a50d93a651682a60668fe63d983f254589e68e38a862a2a32653b46670c4811252397c60e243470249ddd0c4c38a0d18312199883a9a981120f189b641e947526dca8e58b8e765fb949d20ec1129a99479199c3120d1838a044866620e83c6044838a0d1831219996f641e947a51d8bae19a924a47fa6420669415199d07a97c81120f18e7619989b64e7962e4e649b741e89b65368bae97c83c63d98fe643049b741ea5f20f18b4a26d91fe492866a8ff8bae42c49b739d907a292a83e508478352994be29292de8ff466751e9476193cbae29291fe42243130d1838a04483c619987761e0831226d8b5a19393892d6ce760f18f668e5884e3cc93b126dd6f6527483b5bd9389193ca9e3d989b6492864d1e0c03e01281b61998c8604483c6243891220e8afe2f88de627580d62d687824e24b5b2438f2a1e08a9e51e94868ff9262425904920ec90e3ca8a9e8c9883a0629cce96e947a521891e51d483b96e93891ddc38a9a9811297b949d1b1cbe2275466704493064d0802e012a4165ac431306283110d1c38a0fc816e04493060f1802e00f8f6e51d883a51b86664d5812a03983460ef8f190d1c1124c183c6012803e06d938a06283466c746670f181124c18a9e243804a00f87762d6a5020f581b64e294860628666311a5d270390ba1b1944920ec17a4f18f6e51d85e6193883a5218c46405935645290424e2514b45390b920ec90e20e464f2a7890e8ff864d405d262425844a06394153dbcade8c9483b3ca949d193d49e3ca94850fccfe62458b160ca9be90ebcfe63db438b044949696e955906bc3363f9889e8de41130eb81120f181ae19390160fc937220e838a552a312546943e312a3f90fcc3f2552914a456a24e517515b0fc954a0c6890e21b82a68f3a50254f464f04483ae556438b06b83e631783ae04483c60e2a35e88da3ca19394f1452ca9e2a5933a97994f142bdc0270185a670a4f1b012803e3c643af06b83ae0f9a35e8f2802e01290ae446c60a05f50af0f98c1720b870b1d68901184cc5e0f98ca22dd8ca640c8eae94343af0eb870a55443af40581ae1c286120dd877e0f18cee012803e893884a14781c601e83ae4db945a50d871e06684de1d69c551c2c61240583761df83c633b804a00f8bb2006870a212851a)))) (q (q (q (ReplayFast.packedGroup 6 0x11786be19d9a81159c0a203d9a5a1a79a260178b12856898219d875e1b89a81106c2f603d9a5a2c48b7e2db9aa2106847612784a669a9a866a58d0e3e885664b5a15a28989d9159da9635a99d202880f66969a8e2658daa49ba17a11786be19c9a81106c0f6696841a1279a85106c2f66749a2601780f66968b120b784761299a6a6a580a235a8d0e3e8a18e6a3a15a2608d950bdc0f61289a5903dd27a03d841a6a184b61069a8603d82f6682806a1599a9669f8bd2438a17a17a856b35a99050bdc06a1599a9603d841a6a181f268e82f62f490f648d8076494a3a6103898215a9a6917ac49269a456b3458d61159c0f610684c26a144538708aa613940f703d9a7e1069a8612e99d26a585ea6a599d20188bd243d923634584526a485669519a9d114d9d20188bd243d923603d9a7e114841a6a1856a6a6a1d217e456703d856517ec48669a40f767480621069a862f490e243da17a48d8ab66a480f66a7829e69a84966a58d16266a54503dd9d22ad9a9207680622f490e644e90f648d90f2486907e11485226728b022549a9626680f636b903a17e49536748ab66a481da0188bd243c907e2c48d7225492ce103802a69a80a203b8982264a6366a349536748ab66a480622f490f202b84522c48b7e2db9a9a43e9a8e34e808e254817a99e4ab76748aba17a8ab52aed9d22ae8ab76a58ea66a599d22ad9a9d2aec0622f490f241f87fa68290f648d8d162ae4d6335a8da52aecda635a8d5e69a915a6a74ab70188bd2438a17a1069a860a7849669a429f163a55903dc1da0188d1626687fa3698dae2ad80ee03d8aba3578d663588bc2279829e42692022964bd3114852210745eb2c48bd1114cc2e17a8452475cb821ebcea240945eb01e91d61159a89114da7e1159a8a14f8079106c41a1149a6a10384566a2921269f88c614f92b235f928643b90e645f913a1eb85ea4959a0a1669a9e4af92cf2c68b1634ca3d1495da8a69f88c615586ba126872649599d11ebda3a69f92ce68280c26a288c61eb52cf073849a67447af35f847212686ba67487260b787ad4acd21269f84566a2853e10692b24afc57201e52b368e8b1287292b26749a966a3845269a80ba4849a7e1159a8a14f8d1610890ee45f8076084835268992be260812a0b5862d4afd21269f84566a2853e345842243c80ae1149a6a1038b1a2c5a54a1399a9e6a88d828f552b3484871210680d613652134849a9e1159a8a3a891d64abc60201e52570b79279484ce76368cc2e9e94bd326089962669a8ea0a9a911fec09e07380ed1ebc352689473320f807918bcfa62348731115c35e68e44532c492ae4958456114820a68e44534a184521af9a824958b1a1ae8b1e19487ae6a2877e43b919a18b44574a1925611486be6a08b1a1ae8b1e19487ae6a2877e43b919a115862f69f88c614f87f9115c4564a18da26a3807218b44574a18da26a3807268287926a780aa674845607481ce6a485673ab9a7d115cbd249e44534a190e286da17a49584461c4841a4849a8a1598452674a55635b9a9e4ac85d6131445312f9a7e4af84561148cba00280aa18c9a0a6a0841649452bf1629a0a430839668e45671118c3230b8c1a6a58d6a8dda55602680aa6749a0a04d925207c81ba1328566250a321484d21268e4d3734d8d99484c7f24a18da26a3807243b917e438a17a23287260d49a2648482de674925268280aa1e4a3761149a9e6a5858a4acceaa69f4da343d923643c907e2c4808e3689a9626fa636674898201880a21d79279368cb120238d6a3698da22608fa28ae9aa14a1d2862c492af34b8d226a3a1ca6a6528710a806a49eda26499c35268e52572e097dd494c0762c58b1e04da83518bc4be6a58d1635a84fe43d923618b52131c4929d477d1d6699853a69651d715285326a6501b68b82de6784c9368a82de6754bd301882de96084292acc1d22818ab1299e85e3a046e31b0906d082c39623986e208291de89588a64b28b823f9a32a298832a284489b2c4a6ed1b8c89a0e588e6082a32a4778ace1b88a628958a868fa8f86484977e933996e58c91d664b49f710fa1711b8e32a4778a660e5820a8958a8627d88e606086e240992ca45088a62b38c2e0fda2da9738bd25e099726718c9249281c21d599311b8e32a4778a620e588e62e08f668b38f7e406832a3108c7231d8c6a1b84c938ff99c11b8c396239820a4778c925e0a4ce1b899aa670963663b8b9e1f046e332499c51b7c6de1b88b95488d93e650801a5d151e32e2902229c51df0828396239a32a48883f64788c3640791dd478c76647852433de8f7200551e309e8e964098b762e491e1488e7fe8ca521704da80147ec91e67051e39d4830527dc396082a32a3af8eaa478a69a47e89f6180817d484c01a40e975947ec3960828ebe3aa91de8ca51eb3089025478c9ea477c13625e51db651891e65a51d70c6a0f5473e78e22951c70fe83f280751931f3a6052acd0fa26491c64858ab12fde81e) (ReplayFast.packedGroup 6 0x3a2cac63a253933a38e863a58052340538f5fb8e863a3992601488ad22fc3be22f4f47260a37d052c14a3d146fb43e86f9307c58a9b64737307a7c91a0cbc21cd428783786820a147b31ec869a84d538b48193614e1d4124d853833dca7b94dfe0425c7818e5dc53734d8a2aea1d487b061887927cc9f28fd52433a58ad64b292423b353632799361415e7863ae90b12c9d6e21c598ed19ecb2619e8dd6415536f2448916495536b7fa9f3a16c9c994d9c0522b590f94d8ca8a878535f3c9a0914b1cfee4b14a7729d80514d6ce6e01e46f72a786f54b4caa666945c317084c9379cde62f892d14d5c95e2a291fe4f2535337ba7dd4d3ce96823534b06085c54d1d8ee21798a54ceccc6375a2153e2c95e2a28f894b3c6024b34657195870d4cbcf7e228a5bd4cac58a75e53233f8a2614c5cd664094817205a7f54c4dc768579f194c3c89e822530740c902e2e4a4354bee39a2278b9289c47ef22783361fb52f308889cd4bad2ea780509f15c909d4bbe06242c52eb2349dc908dcd5e08d402b00e840e00a840a82584ca18681294b9e50a1b852df85c97bd4b3ce623758ed5208c82201e52bf8a481e14acce328ad4b5b435908e0784a3b3b58b5a28e49bf26fa8794a4d8625ef528f1df807a05492871378da949ec8a226fa2c5499ce529cd52572a08051373cdce3ed467b13584ce19ea571486e2129fd5213670903a65a51e76689512543a7cd1dec77a81b4a4f3f98a4d2c0cc5e0f08ca50dbca9a0db4a4f0cd889e8e68b0282246f70638a4d1bcc15646446931bc86f61a4519b0f9a3c945cc02a00e8bea2f88129456df3a1689c99069ce960ee81a52f9d03a52441a70698ad629ea1fa30e947d24dc5267da43cf0f3893614c915924dd1727af411f059811e2f9a36624da6a1460c75a0fa4d0f01880a235aa459231cd0e3e688c545fcb722dd8d8d45edf661669c59097c0660974e372458e3545dc3de12b890145cc3ce14a9e95456df5a1499fb5452d106452853214f9d95452dd3e14a9d39441dd4a768852677250fb244891629c8051427c07a426db32426909e14a854679f509f7a7853a798509b6cca42a1529ee1416c4aa240505736f8d013feccae618900d3cbc0721e4cd2e1e44d733b38d723b54e372448e360144f0f36fa2e53bec58a7ba4e4b34f8d4a9314e372b58a7536ac09276d4153143842605483a12d6c08e98d463f2798b590c0ccc618f42af0c082ae99c4d971a8a6720dc803662e4d6730d901e2a04d3b1928ef9346cfe6a1e433f1458bfa144833e3104bd35c3914a2f4886a21d97352f4d5625ca4b177d38f9a7d14b032e0a10929acbe23d9a349268cf428b9a125081cbbe479a1c68bd89a106ec0b229a820605281b92aec1fa9194ab714b81ce15f83c63fe85f1290c86a5c649bf3f78fe26f4a48d254cb8a40c40cb17080c9231c0aa35a858a85147ff354a1711d7c86621597411cac5a216c9f111c9cd4a92446e315c9b3201e46c340e99311aec59a17c463302a905517ec5fa6c4462f68c9b162ca9b0917edb163e89ae5115c4122c68b163858d4a34042f70169905092c44201e4003115800103dca42369400349980026a282f669f80f6696824a6a6854617e9a86231843200345fb689824a6a682f669f9a8a15180f6696865a6a0868a6a8807a03d85fa696424b68980f66968b128729a8e18b865a1a29a820929aa118bc0f669680026a282f669f8b822e19a86231862e19d9a8218c84b211f9a9669a87061af98ca3cb8fa6631463368980f6696862e19d9a8208c80026a282f669f9a862318b128729a8e01b8b862db99d20c182de5ab8f2e09696aa4278fa61b09a961209a6918bda8a0bd9a7e6a188c62c4a1ca6a380026898b862db9aa218b8b2a34996a61ae8305000da2603d9a5a30b8b122e18c1a2db88aa1d69a8600086766a8862e18c9a8e2ca8d261ae830640296d91aec2f669f80f6696840a49484b211f9a0a6a59a6a3e8856a38d8f0d18cc0f669686766a89a8a0bd9a7e2c68b122c792d687289fe6a685463468e4a4a3929245e919a1ff877e19486ba1c9462f6a89a860bd9a7e03d9a5a1028c2e2c48b823068b6e0b799d268e92520849a0a18b9a8e856a1ca26f89ba4049a963ef9a923e881d658d462f6a880f66969a8a0bd9a7e18b9a9a15185e918bc2f669f80f6696840a0b799d24949a0a68e82122c48b2a4c981d66a482d615b8a2a12c9bae6a589823e8914d000da266a080021d69a8622a82f669f80f6696840a0b799d2494847e12c9a0a69a9a961af856a441917e3e98729000da266a082321d69a8622a862e69a86be1c9917245da17a86d90a218ca35632e8002117462f6a09a261d69a860bd9a7e03d9a5a11f84826749a96017a356416918218b45fb2c4824a6a3817a4b545eb10c8079159cb862db83060c2c3520c2441b2c48b7e2db89d62768a264b542f70bd99d203d9a5a106869e689805e11d849e1299a6a6a19a960288d6a1599a8e265875e41ba17a)) (q (ReplayFast.packedGroup 6 0x2ad9f3901cd17a160857e72f40637d79bc680c8ab672d405b1b8813e01880726ab9ba2016852225380761b8a7060849dc9016cece01880726e89fbe7f08dfa7a3825a08b9c763b180b61269fb20169ef1096cd2227f8a2639086ae7ec422f01880726e880b208680767ef9e8e3489a227ec83fa43d929a298407301c8ecd052cfa67fa407301c86e204f814a148822e698894d08bc52234b414b400807301882aa7b28a666f3807272f8ec602d849a8089f120fe858a439913a17b88d21309fe901cc0620aa9bce02c821a1b8813e01d8a667b284123b180b6271a0228e98dbe37a8dd613080720fe82d60f6814a43b90a60e28cee015826a08b825a74b438b104851e5ac93e50aac0620aa82220869b4d0aac0621b882aa01ea70601d9b721509bc90aac06214882aa7b19b720e29c3a16684fa7b08d0a0fc9ea21249e5e95090fe48f8fc513ec49a7978c1e23484c27a8438b01882aa6dc9ec637e817214886e23b1838a2719e5e8e984c235b858e0f69ea22bf88d228f85ee3a0923a45142ab148806213e82aa3b143f33578fa623497d10aac0b61408d120aa9cba807805b950805a0fe42ab1638d6e02d82aa0fe83f274983527874d136df9f0271183fa16690e644e85ee23484c27be450302d849a6ef9b260fe859a439913a17b88d21259bb113ec5020189bca14886e23b1838a02d9f0e80784c216383fa13e9fe5140c0621b88ec60e2850234442ab37e82aa438450302d8dfa1488c7631a836a74991c643892321409b7e1308dea0444d1302d81721b8813e1048d126ef9f029ca89c602c858e8e9918e09aa655344cd2237e85220fe90f630ad29a38f438b4f78ec5018c06230a89fe7a39fbe7f08dfa0e285226ab8d11400c17a01e4c2b4009a621b8806205e8c29400c06205e807a34bc5426be8d131b88c2b04f894f31c830d164c912495438b348a51e0e24587260894d15cc99634440633b180623b3438f07681ce72c40630e3806215c9aae34b86e1018c38e02d85861648061299e03e1509ec9164c0b616186e207f813e1648a3e325483b1ae9dc91e4cd6e299a5591aec3620d08c41018c6ba72ea03e7b1a01e01887911aec07a1508839164c07a1b8859280f8c2a37d8515164c5427b28dfa30a457302880b61b885221619e8e6ab9fc201891c6438a17a950a53a71d85ba7eb85727724587148906216186ba72f9eca1629002018859247146bb0a790fe85e90e644d838a1ae9c39418e03e7b1829e018805a4714587161883b7b28dfa35b829e1638839161c5221b8806247190e2439a17a44e829e6bf8586804857278b4587230858617b48830b7a35510ae2e66f8438f0e3842a79780b67ae80667b29e8e1b890621259c3a7a8809e073859a234888217d442b0e3807a41d807a02d86e21259062455842a6ab8d2f04f9dca0d8830d10ac06201e81ce1509fe680fa01e234859a34b85f644fa11210a515771d854272e50777bc85427c3506304f9526455500307385f13b6c13e5494a637ef90627f0457307f86fe29883620d0919215c438f148838e7979f0e4009f110e3cdd637a8dee36f852202d84964f8838e7a39eba7b29ea270e81ce01986ba027888344f907603a82de7408352752438f14888820e381ca0889c124fb9dc90e3c5220fe90f64a68d2e1b8838e3b693ea37d8e3e7ef81ce4fb53eb5aca509220c0628079fda7ec9cae34888d24fd438f018852234b88820e388aa4fa93f61489fbe4009fc10e3c6e2389850a33b85220fe90f241f806210493ea02789be473838e03a93ee7e482de772835274653ef0fe90e644e8d2e01886ba8b588d27fa438f1b8850a0739aae772838e0d885714fac5223b6dcbe4009cb9220c3fa438a1b634b80621b88412942877e4fa88aa24088f2611888211c803e34083523b693ee4fc93f7073a2d54fcdf8e9bc9d194fbdc8e9bc9bf94fac4124f98ace0148d022c6a48e31786f14f9cafe935a3f54f8c6e24f7c13e5498555223c88e23c53db38893d103dc0f63d7492b26689294f4c552592523794c827687a4d130198d121fea4569514ffb31d96b23fe400715d8d6a36992360014c2b0a7a85e30a46bb07386b94f2cd468ef53c70f987094f0c52205f53175888a8a582511b3a593150eac31e0eaa2f2225837223e808604d9119316cc5a8eb53bf4efa56e061819a57e53bf55e974e0639715047caf6047457315ca6024edd89287753ab5d497494e9c09278a53a301d898504bccce04b539f1679f194bede2e1699da1195c2ca2288f7e19552cf10c860213351f310d933923bcf4223b4e7f38080a235b85a6346c45a20ee85e39f481724799a519ec43220e454f38c854d0cdc71a47c41bb3f9a39a4c392fa09d889e0cd8d1a2058f723a1a1ea4b381ba19e4657195932d080c202066938b4e290d541acc4a7ff4c2b35b90691cdcc2a1cd539b96ea7cd4d4d0fa92a504718693512acc0662ac492734489253fad0ca41147ef3f987ed34ecfea34e40b702380b5) (ReplayFast.packedGroup 6 0x6f9b820aa9c767ec81860638a065d94a973a99fb637b8dd63a58d6e7f1a16e38a84ae7e48f9e66e99922a599c538ac6e21ef8d2d37ec21a1334d6f10284121b84d2f1b88e224b9400793c8005348c19a2a38909284c52214440070168006284817a01e86d634b9099344c3f64e94ab71ae93a5284c05a0018a1237a8ed5284ce960148e8e3a18d121028d2234483f23a98e960148e8e3a18ab69d18a1134bc40a3a580523a38e864d74a13284a4fd344ce960148e8e3a186e21048d12348cf2629a4d133a18e961b5816a1048ea60148e8e93f8c1f3c9a7452adc40a3c94a1305a82224e98079156c31682e43f315686d5018c5828b687f9001c05a0018e960148e8e3a1817a05b807a1b5909a10280622848ed634f84b288ea172120a43e06f838e0fc4a1305e807a1b58ab63a580620bd90990fccbaa57142f71d6816e31c890223c901e0fc406305e807a426816e0188ae23b58b0212b84b206f848230740630aa85de9334007018918201682f60018061231ce960148e86102a23a32f8a11001ce960228d1200184363548c9605f803205095761d68892407890281788c61ae40074f18d1293f89823a580523a38e86102939288ea1722c6a43e06f838a057800638784aa346c6ba240438b022a3461d68362240400756c85220578e1e1ae890211e8baa001838a5714d133a580523a1840a34f84ae7cb93922408b1a32ec362346406301680620bd49f705a8079190c6429ee422f196868a85b406327d8062086925d018c9f68d7a4ce05a807a17686d6411a16232e8baa97e8ae6120847a018822e2658fa66504cbb05a86d601e81f64e94a3f3a580523a38a3d0aac2aa5804a3f4e4a17226f8b1a28f462b443862928fc6f23db49f73a595b227d847e8e88baa9338c5e0f6a23628f49f756c8cba3a38e863a58a660188d1208b847a2ea868a571845e56c8baa9338c5e014840a23189f6346e8061ae4d13014840a2348fa657f9876657907a0639c1210d815e68483620d0a1729fb4a673a58a6532ece963a984b212b848256c8a66307c38e08b8baa23495b52eacbaa7168576711400772d9c5a72e9c4637f8d0a0014bab15f8ef92b9db2615f9b892addafa14b8001299c4323254a3f10c9bad284c43293842f701686e2388813e0bd8e961b5a602387888a32f8fe60ca88fa2e08a110e3c38e6f081d66c947fb1328d82885445f0e29c11108cb360e7c35226d42f71088c5e88da35e1b8813e38884123a58e8e1b5a6020148e1e1488fe60ca8a4e117889a8338c420e781be8d88ca269883526849aee3758a3e7499af643c82f641f849267889961fe42f76989af669c9a124718d6a0bd4a3f0fe968280748c76bd9a7268488c66c045834e884d9108c6e204f8e223a586d69808e1e3f984226be86ba78a44231b88e221b5a60204f8e96387877e05a8522933a4d6104845e160a4fe2608a3e1d9868e19881ba0fd9d4a7899cee77b8d22108877608c90e232ea59128fc6e238886d698084121d98ed63a5a4d606ea2560fd9e327899c123e696368109781160c32a1b5816a3a38e963888412375849626f839e227836206f932a704445f0ca82763a3813e38884124ce89be0e78f120da86a10fcc08a05e8342269405b3018ece160845e0168ec60fc84ae2408ac20149aae1028a1a7cb86b9160c45e0168ece0fc9fbe28f8aee0f9a1622409fb21a185827464a3f01683f27f08ece3b1845e7ef8dfa12b8dee12c848224083ea6e89ef20ef8afe28f879216985be7c69c769a6a7c5117cec63b383f27ef9fc237e805a1178ac22ba805231c8d3e7f09aae10284b21209ba27bc80a226f9f2e2988e7e40985be7c68b762e48b8a88e9c7638a81be0c79209117c05a3b183f212b845d160cd1e01b868a1969fc61609f8d117c45e8d78ec612c84826e89fc27bc808a9f18e7e7c6445f3b18ece7efa4f212c9ba21209ef20288dee34f9fc237e840a93589be7cb8e7e4099f1a2e2a23a38a845e2bf8a6216f9c760839dc9298cd6e346445f7f084827bc84b26e88e7e7c68d6e0289f9228f8a8239e92a2440845e1af9f8e19d87be19ca6fe0448425271c3e22b9499f3f98fe285ca48e11a88a510ac31e22943f33b383f22b080520168ec631c8a2628684ae10a46674098b821ae442b1028d3e36f842a37a89be7cb90269e38b762e48b822e28f7288e8666482a7220ca83220d2a62925bcb722dd86af363a3dd166c96e4b5458f2ea8c4e0398a010fccec60fc84b201643f33b183f20168d3e10284ae1208ece2bd93662b58afa36f822207f89024ba842a37a93667cb90262e48b8a03493d665b997265a9946658899e65443f30fc8059160cb2a86c43f33b18d3e0fc936e1028dbe10a8d3e022a7c61028dbe83b8ece0fc84ae08b88d24db807216093c661e458337a8dbe37ba4ce2bf89020d083627cba7328fd45030e583f513edb026bb8b2a68b43f3022813610c817d0e2c1ce6d342ab58d903a58c425b0caa0b108bdbb27269fe6))) (q (q (ReplayFast.packedGroup 6 0x4f6840a93c849e18685aa0648d52343cf164e44c5b4569ef916ac08a05f813601ea4ce3a18e9616a45b7001861616d44370de879632f83ae307843516dc00606ba4f23aa93da180861a01ea5ae1e585b6360848611c8e863a582761bb8fa632583ae0df8d12635978281082a916dceaa4f6860201e879632f861a93c837a3a18e9632583ae02a8d0616ac5aa16d8c5a4078cba4e94d079338f863ea4cbf3428d167b147971e5a031307c37a0eba7ea30785a23459b8a074899a34345b70009a121689a7116ac5aa711859e71645ab16d85aa7ba4cb36dc9bca14d9b89316dcaa7bf85a27d44c1f79a9e5e1689c3906be4f206b463718da0292a5d7c23c346ef7a886ee7f94a677d49eb614da00d298c6e216ec5ae08285b906bc00618581ae022800615884a63b0822605f81368cfa71a00184a6102847612786e293387ff3d997be3eda07a36387fd294d6f64c897bd281d0264b2986127ce08a618902d23fd6f64a4437b0de9f0d1e5dec214d9f5d06bc00618581ad1cacbf65c845530dca2fa47a43af1d39cb906bc0061ca8ec208988fe96ba3228cf807a15481ae0eb98d65efa6aa34488a21e584b63709bad1e5cf669aa97be3e18ec22818afe49a848627c86e21d3837a1e580aa32c8d0a298a035281cc36359a76625da172341879627ce03e7d89bca39f9f0d1e5c6e21d3837a02a8faa80d9bc639f9f5d141c50611c43af1ca8ec2089a5ae04da74a05f831e02197be27ca6a90c2c20a0dc41af23f8552001a4ce28181ae80f9f6216c9cb906bc55200188fe281a4ce1ca8ec208986e212284860aaa5ae01e874e06393a60d4830a02387962bf99ba0a395963448a5206b8472336830280e86ee0eb47971e58a3e295a78e34496ee3594a3f9d9847230d8d86409430b23f807a15480061ca8ec208982aa281a4ce1b8848a4e9818e0618486368a5ae05f81423c2830a66e8cba28f93be40e976d28fcfe6294904e953474f70e8536716430b050a09a9d98b722e38a56344830a1d34a07933872a3b0822696ba3228cf807a04da74a05f831e295808628185ae08293a5281c4723318d86300902627cc20a8a148ff1808005231db8a6f385b26c947cf1699b7d16ed2fa75e45af16e85ae7c4859e7d945bb7d4a0121699efd16bc5ba16b9ee91b1ca821b18afd154c0061ca8ec24f48226154a5ae9c6808601d88c602387ce1cd8cda12184728d689462bf8b728b048c7965832a04fa0b62fea08a22687be9c886b11f3c552965822696b930e9d247371da84d11cac61a1caa03e1cd86167d8848e37a9f0e169a4cd1cde71a021855204fa0b61cd472b1ca87ce231860a01e902e23993a5231c7ce1ca8ebe43e860201ea32218d8dea3758dee36f82aa144902640b89f2478483b7c19b7e0749c451f3e71a021872a1cdc5529658bfa0ca84ba37a889a3e346e31b89f127ba85b2711472b1ca86028c8472b3af90fa7cb46e31b8872a1699cbd1b8df6616f9c59193deba14d9f5518ddf5a14d9ebd144d97e65e83f32ab8a9a666437b79785367ba40070018c5a096405b0d0a0aa32e4007096805a0de800635b8e863b58ace0148e8e3074007016825a0de8ed62b38ae22bb80067ee8e8e3a180526ab8d6e317864e85885127ec86367f18d520fc464f1b88d2e0ca86f284646373e6863647e99a918dcf9a6644513858a6450dec25a001805a3a58ea65e38c868d78c5e2c0a23606f9c763a990b27ed9aae7ef8d6e7cb8dd6144a15a12c9fb26e88d1e28181d20de45133a18d6e1b8833e05e8a3d096c05a0968e960148e8e3a18d6e4d7443702a8fa9018c06248987f90fce17232e9dc90bdc1d271d425b001805a096864e3b582f646084350bdc3f26ab82f510dc64e3b583f27ef9fba3428e963a19aae93f898210d9f1a2999c7618d9ef211e88f2240901e32e44373a188c610d85121d6a6c1193ce96014a4f23a19aae7ef8d6e3758ea637b9f2e4e48f0688e89be7ed9b9232f8a9634b8eee12b848212c9f8e7e483ea7bc9ba21af81be38f9c7631c81d23db8b3256b43f36ab86e234b813e1b5832a05e87360fc87ce93b43f31aea68d096c0066ab8d6e0168e763a1a4f23a58e8e9358e2a3b5883a1939fc6354867688ea17226f88fe9f783f2096808a05680a6086a7ba1a284d60b0a4ca1a448ff35ba4f29358e8e38a883a39d8e961939fc6354a1723a18ed66ab88fe390817a2868ab601e4e4331c84320cf48ff93c82aa39d8e9638a883a1939fc67eea4ce35ba4fe23f8e427e48fa666e818e2999c75390c47a2998b3123fcd523a18a3e31a92d677284321a795de144921a0fd464f7eea4ce3e699ba671997219388fe7eb9346215827664c464f3b5a7de2ba999219399a923fe4ce0aa818e23f483b3a59aae1b88d2e1b58fe605e815620e4e2b93ca4d63a58e867ef8d6e3758ea637ba23a26f9fb62a58e2a12c9ba238f816e0aa81d223fc8fe7724e3f8589fb2281899265e4e2b93ca4ce7ef86e234b86d68e6817205a817a) (ReplayFast.packedGroup 6 0x25b8caa03d438f08490590e2c4d20e283aa0e388390eac3aa13496e60e3c38a0ea84d245d80990e2c4d20ea8da2001809a352840a15b957622581b2319838e12c8ed228a8e7238383890e3c006026840a13483aa55d889606c8c661d6856e35284d63ac87fe0e38e529d64a6b352840a131ce4e26843ab026800629f93660ea84d207d81f229a84c60e0a4cd131c4c67bc4a7f0ea84d2001809a352840a022856e2988136935817e3948a2a1ff8ed10eac4d24db83a929ace4e352840a07f8c5a3b44a63022a8411c2ca7247889768f746e331da345134c0061858a6216e409b134809a1b88dea37e8ed11b8c09a1b883de134870a1b8483b0868ed11b8c09a13493660ea86af07d85af05a83ef44180790eac0061678bfe933409b134809a0018a960ea8e523978e6e2888a2a01e8ed243e83ce1ff803a01183ee9d2897a167942a5718a9e50c43ab134809a0eaa53d144e23a1ab43ab0ea84d202680062a58dee3ac84c2941905216b889657190c21b8851229e8a7e30d97d90eac4d202680062a584ce1c98eb243e838e04d8d0639587fe0b983be0ea438f16795c620e838e131df1a7f08e7e6e8409b13480060268dea5ef98d63b484ce28a8076131a3a6921a3a1131cc363d98da2001859e4db8b8e1318be289b44c704a8afe02f8a81041dbae39c8d4229a409b13480060268e6639ba4ce0aa907a2ea409b1348006307a4ce0aa859e131809a13080768e880b29218d11026cbaa13381063ac81da0264d131d981291ffe23a1ff4c1f39a91428c8a33e4f345af16b8d1216744c71348baa16b84c630790c1344c89643084c52a5ce6639a8d1201ea3228cf802232f8c768d18a9694f4d07341817d344e416341c0761d684c5316cdbe26844d318684d12f3e0a285d46e37c19ebe80b9cb23cba0150c1cb860c145bb9338bce41544d30018eba43e8eb613486e2180800618585ba31646e30018eba43e8eb618086161b88c5a134c76a3d984d29bd8fc245c896d2e3cf665fb8b7a2e3823e363841a85c4c5b316a4cd32fda626ab85260004c674f39141316ce668c89055307c3960e04bff45093ce2f3d432506903a50e4bab7bc9f1a1699fc12ccc8ae8a54ae707d8ae501cc0724c44ae703083969d24ab73e6997127bde8e6e89fb227ba275097dba271d9f927ec9fba3e9825d27bdfb22659fb9255cae66e842f70e382f66e848338b6883211c493f72e852e71647ff7cb90251f3c0e66d3473740989ee88e42f70bd9fb5117c45e772432726583263d740ab34280aa3e985be3ea46ef162a15615a459f2ea8b31106ccfa33c94410ebc12a134425b4f6a6e225541af4069ad905edf3a7f985367a840c723a8f39026df067d685a680b40070968616001817a01e816205b825a0268eaa3ab93da06b80c6122a4f211d848618d8d1210d82aa3a581d216d83ad031c1ae001825a0268eae2ff93da3aa817a01e80c61028e8e12889d21068a1e24ca1722ad443781ea7f9031c1ae096809a4f68eae3aa800605e807a05b84362f880c612da34d10dc00605e825a05b809a3a593da01e8eaa1e5a4f206b8eae0aaa4ce10d84b68e883ae316818e3e999b910dc17a01e86362ff816e2748c1e24c81be6158f3a0e589bd031cbe23e186369fe843624f80c691941af001825a0268eae4f68eaa05e807a058816e05d859e11d848a12186361e58d1293c8e9616d837a0eb8f863eda34e0748bce097a2ba06b459f09680060268eae2ff93da3aa817a01e816e1bb840a1278c663a58e863a3935e933837a7c1a0267d69fde16784de1688fa68029cb240881be8e699311bbc25a001809a3ab8bfe4f68eaa05e807a05b863693c8e963a18e8e0de98d61bb84b63ed802a3c946ef05b87360dec2aa052c14a2ab8a9a66d414b35999362a7993d026c0060268ade37b8ec1026c00605e807a0588c7227f825a34b8ec2289809a11d84861228d121bb879606b8cbe2658f5e02b927e3698dae3578149026c00634b8ec22b0816205e8c72026837a1bbcda20c3437b05ea4f2096849e014807a05b80f693386e216b81be0e593a5041db8a1f39bcd03dc40a1ff409b096800634b8ec22b0805205e807a058816e05d8c7202680f68e8810612d86ee0de8412145a59682880563328cda33a8b1e4b1437b0eb87960de86e202a8d051bbc17a01e8ffa1bb83ae02a8379026c25a0018d2e3b08ac205e807a058816e05d80f604aa14a12d809a1bb8da225387960de86e2341ccbe34146ef05e807a44491663fe8fd61bb87960de86e23e98cbe3ea40f70018d2e3b08a2605e807a0588c7227f8d1203da59627c8da29eb40f71e5837a06b8cbe35a899603d4d6f4888d67664903a6634d2f001817a01e816231c825a129848e37a8d2e9338da20c385ae1b8820a3ce4d2f09680063af8c65344d9e22538cb12aedeca14d9f65193d11670e45b70308ab906bc64e8074007001861606b45ab16aa01a2669bbd16ac98e2649bc506bc5b6001847616d800615881ae)) (q (ReplayFast.packedGroup 5 0x48c83fa39c8df61069e2e7049e2615c9b4d106e0224a0a0190fec07e1038c66001422b08f80f638d807e103800635f848234c8eb208a841a0fe8e162688e71106cd3239487fd0fec07a0018cbe34c807e35f840e0fe8e7285c8e121ae43fb01f840e131800508fc0f601f823e0fbc49a20e423f0018e5639880f638d807e103856e1ff84d905ad13e44da112850816a0fea02272b91167d5416b7b2864e79a40f738d807e10380063828d823a68e9e03d847a124822a901816a01e83ce0f783ee08f8d468c585aa3c6935e35b423f0018e0a08f43ef38d8d82382840e39689a10eac5f271d9ba202789ed0e3c06624940f70018e9a01f80f6136816a01e862a0ea40f7001807e03d8e0a352843208fc16e39c411b72d857e7d740f73a58e9a3608e0a38d840e39686ea49d80f626f8b1a08fa1ca1fe84da8c586920468bed08fcd82382859108be6f64b741072dc8b8a08f40f722b8fb501fc07e3a580f629f822e00140f7001807e3a8a40616786ee0e38e9e42c8e8e3a58e9a38284ce01d841a01e8cbe0f388961c983ee03d8e5a397a4ce635810503dce962258e9e42c8e8e3a88e0a85c86e239c8a360d080f51b8ce661b843ef5718e5a0fb48974bd94322a794291c9c0061bb8895106c07e0018ea2901859e0e38e9e42c8e8e3a58e0a39a8e6239b95c6106801685c8b1a32e80f51bbc07e001a4063a790b23a38e963a88e0a1028d4a15b8a6a4e4a17239c822e4d78b1a2888a7e12a859e346a4cd16bca922aa99590fbd5c656f95b631d903a2cc95c10e3c07e0018ea2901822e08485ae001807e3a8a40608b81f216782120e38e9e42c8e8e3a68e0a10284aa4d792ea93388ee61d422f3a790b23a68ea21338726930822e135438f01f80063a68ea20e384ce08481f2001807e3a88e9a0e3a40622a86ee0fb438f0e396e529fc1f28e84a770fd80f778880f677246ef14886ed294e0266f0899680546ef7899c1277286ee75e489701f8ea23a6a53d164cd4a10289a1134c9122458a750eac21244142f334c87fd01fc00601f855e0bc438b0e283aa294a4d50eace16104a23a4b2a0d90bcc00601f813e0bc438b1048c6639a804a0bc40f70759c1102fc0325f2409b00f80be144407f02684d20e28006352840a3d9807e4d99ba60ea407f5ef8c3601f84b212a98d603da1f28e98591202c56e04da385134c4d20e2880a0e280060268d4a1028eb236d90fa4b744d30e2809a0018d4a1028f663ad8eba43e83ab) (ReplayFast.packedGroup 4 0x58480ce36b927243984fe7b282367ae411b0328ea200140cf72d9bc6074a025032c592020807e001a406033807203295c693382f629b8eb228a875a136856e0fea5ae20440cb001a40603380724db8592020807e1038f665efa6aa4b28da230d8e0e3f78dc63b48a2a0fe84da1dc875257188a611783920328b722f893ca1b140cf001a406164808201f8d8217c8e9a3a782f60aa95c6255811a17d874611c80ce13889d297e899658445f73a68e0a10388f224084da4078d4a0fe9392288857117cc07e3608006382840e3a784d24d7459301f840e0019056020800639a8e668cf807e1038c6602080063998e6a96ba33e396807e1038d823a692768b98a6a11c84da3dda84915ccb1a1ae411b0469fb9131e0166f08326809441b39aa41601e814204e8cbe67943fb352856e39c43ef4db8c650eae27a49a8581097cd4602387022f38e7108fccda39c4083186808108ac9fe28c832603de02272b85b27d54083001a40601f80f602084963b4822208a807a11e910508ac0f601f80821258ed22bd8aea124847a0728006148855e4f2807205a83a9020c0f601f83ee001a4060018e3603d823e08a84da3b48aea2bd82220728d4a020825e4ba807217d9136))))) (q (q (ReplayFast.packedGroup 3 0x2080061fe8e9e018822a0aaa4ce3a5837e9018a76049814a0469fb508ac07e032849a11f84929b487f9046df5a15f9cb1018c07e032849a11f8492020806103dc07e032848a01f840e00183ee0018e6a39680ca01f847e020840e3608e9e134a2e618a807610640cf331823d032c592020807e1038006032848e121811a4db82361808eba18585ba0aa80ce368a406231936a3e9822a96b825e23189d203d8996359994108dc11a4db807e032848611d848e164808210380063e1a6f681e86023ae861610d822e5efa34e3368c3e2678b7a39c83a227f84e20d484c674985aa) (ReplayFast.packedGroup 2 0x202406301f80ca12280f6018811a020a4ce01ca406001408301f80ca12680623b4849211f80f602e808200188aa240a40628a80729b4a21628f933a3368d5a2bf8e7226089ba148816a0d485ee7469fba1dd9e8d046c0ca01f849211f849a0208f660ea4063032807e124847e12680f6)) (ReplayFast.packedGroup 1 0x12737a8192001a6f6018807e10381fe3438ed1046c94614140f716a8a51032c07e0188772020c8f22b9890101cc08a)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(1,31734200380),(5,8530935482505890),(10,15969810466456),(20,105667),(22,4512023838824437921),(24,30114126908),(28,16314610819215),(30,88108),(31,30114139196),(32,6803527817055887),(36,22859012653),(38,2199386092487343411847),(42,3912969832648207),(45,61186757),(47,13764334261897),(49,2180199207008914196525),(50,8776327766302780),(51,17349178398892),(55,7189729393057837),(56,5444222691562503697),(61,4186672297880359484),(64,7085412149961353),(65,33482459847),(66,13834129844359),(68,2328765536670262057620),(70,17140189056646),(71,7191450601730705),(73,4493479472212812348),(75,17349985278124),(81,4294759097229713034),(83,34016172191),(84,6556135951777430),(85,27702433451),(94,2180108993246312558637),(103,13357122403985),(105,54345361),(107,3807665411737024537),(108,99998),(110,6838642395137183),(122,1984368424414622225),(128,1425851704158207514),(129,7586881547922321928),(130,25682068111),(139,4493975426855170210),(142,13357122403989),(146,60115500),(149,4511354646806213776),(150,50684587),(156,7223873141223953),(161,7755224517259926),(167,20218437193225),(170,8883534311792656),(171,1021768511407348290499220),(176,93843),(177,23376050819604),(185,21918982287),(188,8390198541255842),(189,3753621665647458321),(191,14867205272212),(192,17350658477780),(193,7614348917024904),(194,3969900830213613711),(196,31992922271),(201,8260450028041),(205,3357092140101694521),(207,8812202962802859),(209,8315629299851309),(211,1018473647945519507741355025),(219,4262747667444241),(222,2328765219600209092689),(223,48053902),(224,8385585190298159),(226,4295781239597651599),(227,22279225379337),(231,15490524221601),(233,26088916127),(234,4494256552055752848),(235,1097437018934350589267076),(241,20493046666767),(243,3753621669412905005),(250,13288140267665),(252,4042487276439114257),(254,17349179185317),(257,25953398929),(264,30254930120),(266,13219823971483),(274,4903334301642531342),(275,5357938585176137),(276,11407787625294353),(277,16317441463973),(279,3392910383481124881),(280,129749),(313,22280832846357),(314,5660818100069358106),(318,4402950633113561660),(320,4041993812634050703),(324,2199386092491646782626),(339,10571606208305706),(340,4294054173108417172),(342,3500504195612087428),(345,28368253576),(346,20217631886863),(348,33618236577),(352,4186389996666695824),(353,15695472822345),(355,2996110820127249),(358,27432153765),(359,3392911073898690607),(363,4042486451805650961),(365,27695337103),(368,2143991252886201911446),(378,84524),(382,4403832719413408364),(388,59081406),(393,9293629689696774),(395,4403831274281687125),(396,2722085075703178204164),(397,2180469421953995798573),(398,41759374),(399,1948551218833166868),(400,4512271783122007198),(405,25415208095),(409,33616925857),(410,24202298039885),(414,8174892215779993),(415,8050397425685),(416,7444210364093853209),(427,3392911073631084092),(430,33609585825),(432,8883529186574906),(439,8846147426546359),(444,3970570573867480747),(445,6020227425048747537),(446,17143155499170),(447,14181890072719),(450,2199277160233087631010),(458,8880639222766607),(459,896201130673089572912),(460,96812),(461,2310138755266369901730),(466,5046604515971968017),(467,1737062170685143538190),(469,19662509981198),(471,8879264812531247),(475,65355417),(478,49103007),(480,30254926009),(484,3912760047455753),(485,2180901767518229657645),(487,458854960890223351848977),(489,9612010123181582),(491,33619040945),(492,28642218685),(496,1750498178957590033),(499,3392345774979297809),(501,600638190227451559449),(503,1660426326808758280),(507,25145463967),(510,8425032591696036),(514,8353080739438212),(517,4547523755417834053),(519,59091661),(520,34016163372),(524,8776876308640390),(528,66450093),(530,129709),(536,3356882413488722958),(542,307526753290352192140305),(543,31998188233),(544,9714810557305348),(545,66437791),(547,6803527818895519),(550,33610372250),(556,7009926146103710212),(559,2032823588930186980496),(566,3842321375841801),(575,33482692779),(582,78481),(584,5590769863936208406),(586,2003299476452429321),(589,2253895473235128244773),(590,19661701529105),(591,2180108498726996433422),(595,14458649925258),(596,62492350),(600,32805066917),(601,8173788531552782),(603,4295605316798205090),(606,4294759446736347274),(615,2319361843490033845406),(617,2309813579989415174276),(618,6351137682297994766),(621,15490524221588),(623,30652595362),(625,59087505),(636,31993714859),(637,74284),(640,1660426739395105288),(641,33080039595),(643,14538715573272081),(644,31455794733),(654,2180686441777914810544),(655,8388129960303750),(656,4040791002454978078),(658,17419641125037),(659,29581473439),(661,62484127),(664,17417880543375),(665,2180145162780820404269),(671,54075017),(684,3912966614556169),(685,8883529997144640),(686,2198555244319261095981),(690,33479309519),(697,25679446671),(704,59089055),(706,1118156606040701152273),(709,4403688677870694442),(712,572219426876885858787854),(713,4548366676044841529),(721,9858297498448404),(725,6486455074492550),(726,19733231705096),(729,16387099433670),(730,31186837667),(741,17281662946454),(756,13219151821887),(761,8738528003654202),(765,17344994754063),(766,53303467),(769,33482725552),(773,50684064),(778,27983484602412),(788,7755018500404875),(792,19664387989023),(793,17418033661090),(802,13288141058221),(803,26212318232),(804,3807240723739467801),(805,14183637786767),(812,2180108500249028352520),(813,27025820817),(814,8812201619593377),(816,2784589441151505),(835,17144095819938),(840,2310277970189056499231),(842,39222266377),(845,8883537143517845),(846,33081648827),(856,24753130737703),(857,8883534313852993),(860,31736045744),(868,99006),(869,1040657977338826871351428),(871,25952346272),(872,122067),(874,16240655489578),(883,2338007312199601189026),(884,98999),(886,33470904480),(888,31998188174),(889,33474581188),(903,16451657373322),(910,59081367),(914,15764589464207),(930,61710025),(950,62484139),(952,345333391439504313953297),(956,17006375028884),(960,64072388),(970,4185826495343698055),(972,3876957338484241),(974,8316453934678061),(975,27017948308),(977,5638856811778568),(978,14112633700895),(980,66443820),(982,4401999271676662320),(983,22279223282185),(984,28368792755),(986,2182033468608229908),(994,3665026476184084),(997,23380216818244),(1003,4403688678676025392),(1004,4185826080065868814),(1006,1750639675715887630),(1018,34011444369),(1021,729819441938946866705),(1023,31854777999),(1024,105004),(1029,8672153738770082),(1040,33471413913),(1041,61969041),(1045,34019304098),(1050,1750498179494460945),(1054,13217237851665),(1058,99985),(1062,8316454741559341),(1063,16243075667108),(1066,65389261),(1067,4293419617457036814),(1069,8880231874044425),(1070,34016173728),(1072,41492105),(1074,66421393),(1078,2182033334934986783),(1079,8315215636093454),(1091,48060587),(1094,16932826349198),(1106,6626779440693293),(1107,8262059592213),(1111,115395),(1119,16386434642598),(1123,99886),(1124,7755020111804075),(1126,59087553),(1134,24268725297672),(1139,8812474077639838),(1141,33616668337),(1142,4547101280957663808),(1143,8318034482592301),(1144,17001682408639),(1145,28507678796),(1148,15761504034989),(1156,8883532701155924),(1157,22455853199),(1165,32122949263),(1168,3735819133857907857),(1172,28362481289),(1177,8530935485400226),(1182,15694126990495),(1185,8315215614336557),(1187,4257460776733275695),(1191,25281250964),(1195,90668),(1196,11697510418521677),(1199,1443123926271269896),(1201,586208347883935445650588826),(1202,64609467),(1203,31183948936),(1204,4547523755416785425),(1207,8777294815528098),(1211,3516226442926765078),(1212,3898195769643311752),(1215,8812544541685409),(1217,31993708174),(1219,62486175),(1221,2069753349131351661072),(1222,2254760801820231104557),(1223,1903624281370101055505),(1225,28491950096),(1227,24744119455),(1234,5445383982134613030),(1235,54366862),(1236,4294759441364491396),(1237,28391767314958),(1238,62233132),(1239,17142617048226),(1240,22962928652814),(1243,62490254),(1244,2784866599182862),(1247,8739901728104975),(1248,8812817673710750),(1249,285722791715617888622357518),(1250,19733113246222),(1251,34022484642),(1252,32543459490),(1254,66418338),(1255,1737170462747014487591),(1257,8316453933578285),(1258,1959036859198928617502),(1261,8283473960326810),(1262,59085471),(1263,7261196034015247),(1264,14038136850477),(1266,31863181509),(1268,61432491),(1270,62743211),(1299,9575655502258702),(1304,54368910),(1344,3428937933191396881),(1353,31991879306),(1367,15143835629228),(1369,15967526668424),(1370,10068167992557078),(1388,27425327760),(1390,66421904),(1399,27029222036),(1400,9575655502790161),(1413,19662099984910),(1434,14536653850295825),(1438,17416282282684),(1469,65395899),(1472,16383072345223),(1476,16174089332370),(1481,42021512),(1505,12425591528131598),(1521,65371323),(1529,17135891990664),(1555,8738247345995295),(1560,33737496747),(1584,4512262555086634513),(1589,127641),(1605,59093200),(1609,66450127),(1769,17143154705570),(1939,21043878585877),(2062,8600954972960825),(2073,28360124552),(2078,33481133752),(2107,4295746193206367394),(2176,14676151837156394),(2180,25143891615),(2181,8178604548120740),(2184,9856648229432337),(2198,12184728448145),(2217,27687461007),(2240,32936923333),(2248,27425588880),(2255,27431622800),(2261,18973426985476),(2279,25543126158),(2297,24202295128593),(2308,9857680237408788),(2322,3876132708717076),(2343,8385997507206191),(2350,2069753352429886537745),(2355,17350652952622),(2357,17350652954304),(2358,7642507659797),(2403,17142477325474),(2473,65369759),(2474,65395902),(2513,33484296417),(2523,59076255),(2525,59093151),(2538,2182315153502777873),(2539,7755018634352811),(2541,65663695),(2548,13219823956631),(2557,25282040991),(2572,3807524265697766960),(2591,13764334260870),(2593,13353363514513)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b44117029882e206993265c963604598a621584de0c796e217980b2671955a55587f20ad8b2663b88d602f91b6359925a8f999aa31c84e21ec99ba1e799c10adc7f2144833244a862288041175b8997258d80b264c85225e083f6831831a43390d6462912e629832213a80e23f28e7647340a7029891a04540a7029903a02c96de02981161fc872262885da206992e21587d65df83ba137828714885061544117029903a02982820ad852202c9632628881a64b84de0ae977e0ac83b6054a25e0a198ea1c680b266f98a2206992e137827a554954e1d9811699b97267c5998e12f8b1619ba2ba8a088167cf42bb02c881a64b88561fc90da061893a63a8f7e0ae85a9144c8a20b286568e784464d242b702982b6206882e02c87f2935903a0aaa4ce5b7992e55385e621584de1c888d646991aa46b91b244991624619122871908e1e886220cc98ea02f8b0e0498d66035844637b854e66d8e963a28ac625a89d23b08d46144454f02c992e137885617987f206385ce39d944e2a1854e3b043331958a560dfa8528ed42b7029882e02c87f2206903a0aa96de64b977e17998a29da87220c68879029c82e16482b620698fe61e84de0ee94d653480b265b8522069850605b99626548a8e0ee80a676b42b7164831e15f827a0ed82b218e87660459726998a2fa2dc8a7e3a58332867902630882b515fc0b220b9602164831e20698fe65b8bb253594d214896ae61e84de41e85ba632871e0a885d2658857e6548c72138457f3128aaa1728d7a060857d174c82e02c996e16496025ab987a20698fe2ec84de148907a16e98ca21a82a21c78a9e06385ca65485d265184d22fc8d79174c2a21c780b265b8c7a53594d21ec8ade37b996a2c18c468ff87ba49280d6449868227485c6173895a24c844639d896e27645cb3128fb916ec0b265b86560df8a56111818239d8e96172996244c8a9e4969066934459320b80b265b975a00685926ad881a63f975a0c680b265b801a14887f25ab987a137a6de21c832243390d68b388a6462920644b87aa3028fca4a990266588e76066a51617499461118cb5164c0b220b996e5d69602006881a63f85221fc85925ab987a137887241e818624e83228b388a69f485ab1cfa685164d75a63f831a148987a137a6de21c907a061832243383568b3918a39d90263f287a915fd34e6514557345a4750dee4ce4a39d963ae8ea276b90268348379154c61a765428731a8285141e4e20548b9228144ff228a85649e44e31488e9608a8de28678942109850225d8fde4999285134c2a23d58b09126ce9608a91e24b24323137887208fc4c6769422b3a5895286742032db830e618a0e9071c1c665140b38d7883e02c807907cc0e61f740b3126835e2cd884620b83da02c96020c896ad02cc49a0d79e362a18c5e82f8b3688da7fe206884620b83da08f87f213880b29ff81f2584820258a41f39ff81f21348229138cc5e0d78ca22dea7fe20f823e325a0b9071d60207196ad134c20240f818a8ab944d080d5ee0c6820257141f307c96bd02cd64656097625e080e602c422b65896d258a80e608a44c793889f1126c23e0d7882e211881a78d84c62be8c5e82f898a0f6961e1269979131de36211823e1318ad2014951e0299769131c98a206883e211882e0f6823e1fc9952587976a646807a5b2997a89785e602f98d9126d9aa654991a9ea96c910dd35647b441b5fc92da3ed43ef279895e2a2922e47b8a090e6c05e22040832e880810e2c18a59a90865134323317a2366518bbe03983210d3c3c29dd8b7a82e81fe2c0432365a8c5e02099620d7a40909ac95e2ee8c820a98f560d3a059097cbba0628b2108fc35e8f24237267896d08ad9ba1e1992107cc5e69ff999266099121c88ff5071d972658836e5d6416b2b88b0102fc7160a888523b840b35de97625da97762e98081007c01e00fa87d007e87e02f801e00e80b2156414b96aa469049cf568d0411b214885e61940833138a0101fcc5e0f0a0ae3274073219a07d018c0926d8400700180723a88082018807e030861a180a74a29584723318d8a032ceba3a885b62d9a30a39c4083001807201f840e415407301f8062030840e0018072032849a124808207c807604d8a7e430811a935a4863a580568e983220ed826a15440cb01c807e01880c2103800604980ca04da74a919811a9358e969228a5615584723b48cc63368d863008e728908ae60e68c2205ca5a20dc411b030a4661038e6639aa33e31da331032c126032807e01880c20464127032806201f800604986ae3ff8e6248d8389049c1fe07d8902125874687a8ed1046e74a1d6888e9d840cb01f80620308006120808a032880a920a465032c13603081fe07d8ed287aa25e3a581c501cc07e01880c237a807211f849220c811a2f881f216040731da8dea0188006136812603280723b440cb049a1060648dea136807e01880c2046867620c80ca0018e0a87a83fa9c9a74a31c85021a7a461) (ReplayFast.packedGroup 6 0x15f9e5a16c9c3115fc5be1699c35155c53a70d43470d1852a36a45539659e99138c4e214f854a77744e374f854675744337f19ece9658935044c112181875a20d83e9044c84a04443233eb8f9a3d642cf2078321091e822585411705c82cd044c836044875a138410b04290e9044c112381875a8d4811620d875a17fa68e10c82460d48379091c036009812a2d5411720d875a0f58bea09e882a1588115044c75a20d811215f860a9b0829210c82860de803600982462d5855604a43030069731044c75a20d85fe10ca68e15483028858352044457f0f588369a345572c48dee2f284ca3caa4ad147d3b614742af0438971090c2b609082ad154c80e1544513144973a144985e21d98ad154c75a322454f02c88f50a3d59e049410b09f828e042a0a1144c5125cb8872612451321b8a4109ac18a09a450788ea39513fc0be00144eb3a59775138c60a9b4449b105840a0ab43830e0a1310c0ccde0c083a9122c2ca09d8f7e11084fd11cc4320bb444302f83d33328442398a6010c4caaa172414b0c4814a9fd43af88485050e2ca920e243ab02fa4f90dec0be99c41271c781250d5cd0a951433302f8ef10c8c0b259e42ff02c8a490bbc0be1ac42d702f86a90adc0be1ad42af02f86a50a1c0be1a8428328c93c908fc0be4a74153a028d95046c60e490411722e82ad044c0be04440cb02fa77d003c00e99440bf211800d029d10e22984c500fcfce4739d31003c23e045800e22a803e20680a602c881a523948a4aa969604698ae1c582a2617885e02f85da3d987f21daa09237a823649aa0e23c5869a19b990a4e4832e4b7896e11ba14e3b895e502fc0b2054403f08f800e22a803e1df80a763581b20a1403f02c800e045823e046877e20f82b66358f66029876a8248dea08d926a8d3a07a3c5869a19b869600a803e4e489be4b78b7a25b832e356846e85380be59c965e176835e82e84de4a180ca76540bf3d9926a37a877e0ad80b201e828202f984a57498ce13780e60b583960079b3d0b5d84a28f98de0639b221229c5102fc0b21fc87160bf84de56f80be620428337a85d60ea42371da8f36377411700388aa08f881a0458236526949e0184237003823e045881a08d98d622a93764de806108dc2360c6800e216823e0458b4a20688aa0b5829a0a082873d9876a37a806249a80290a0d2ee5514237003823e045881a22a93ae4ec80634aa8f661da80628248dea9ee8f368d389be4078235045c23e2d2881a20f800e1fc876e046807a045969e64a986662d8bb621785da0a88716235872e46a91ae36ca1c60bb8f661daa09249a8efe64489923e5411720f800e08f807a1db828259d85da1378b4a5b68c464dd8376323881a04681163d9876a8248dea49aa07a8d3a1ce3c58f361a6866e5af939225b92de0cb844611ba14e55c924649291261718182063911a5b44283003823e206883e046807a04582820a184de0a1800e08f811a206883e0ad876e2d28f66029876a8248dea49aa34e3c58f361a6866e1a5803e00a939225b832e4b78446356846e0bf871663998d2311a14e5759246492912617181820638a3e63842ff7d19d0a1559e650a1cbb6003823e0468b4a1fc989e6148c460a88716235872e46a91ae36ca1c60bb8f661daa09249a8efe62289922cb428320f800e08f807a20682b623482821daa0920ee9d9e1a58526751411b1d0a3b619ba091045c11a2159851018cdea0a1400f20b806220f800e63581150aec41610487ee51a42b793888fd0acc9ea126406320b80620ad82b20ae82871ce8f7e824926a00aa34e3c58f3606c82850aec2b20ad80621ce865e8ed42b737a82b30299971018c82e01842874e482365ef406302c996e20b823e1da8f66018828637aa09249aa34e3c58f3600a93924b297be51b82350a1c06208f876a1f18f668e698f65a2946a51b8c4637aa09249aa0e23c58f361a6866e1a598f24e4832e4b7896e11b8286175861a5768aae03991ba8db406308f876a3d9877e018a0923c58f3637a926a00a93922299031018d6ae20f823e1da8f668248f163cd869a19b86960cb8dea49a802a4e4806200fc03e338802e42284720eb40635ef8fe230d88fe37a8f6649a802a8d3807a4b7896e11b8286186848a0188eba39ca51205881760d7a46615640633d9926a01884de0d78da9018d5c661a80e60d780610a1c02a853858108fc1161cc40a73e180a61cc415320f881a5f34117029882e2069932045815262984de65c85da0ee8285054c0a620b881a64c978262984de65c85da216811614887f2054827a0f4823e229873e44382fa0859d95054d93262984de65c85da5e0885a0c685225b8a0c61f590ce4358b26462912e44384ea1868fca7c791ce4a98e7666e819a1734117029882e206993202c99721489636179811609e82b60ac83b618e8152629818213788620bf8f3e2dc8b760de42b720b80a665c9636179881a64c97820c6885a62984de061893a0d590ce39d918a13a8fca)) (q (ReplayFast.packedGroup 6 0x2db90aa0b386424098e761ae9612560962a57184ea278829a257956a8e28a59190c5d622a8fe625c86421d795c5190c72223591a607095822fd96150b0cae287d8b768f28c5688d978e4008b6e42a82ce26790263a1833e268a18a02c82ce42a8c5687d8ae25e3898a22aa3ca88d90022678b6e2dd90263a1833e26881620b089ba19087010b0cb762db8676045843a1a2a7ba0b086e1190c70e19049a30b390aa8f28ae25e389ba02ca1f62db909e0d089a126ec416335840a33e835226e499f30d8fde28e8e5e3d3899e105840a0d482ed097c9c687d8bde0b395728f283c240089da26288aa271a1f62f78c5688da7fe42a8ae20b380b206f89de59196be5b4825e2a6968672c827625c49df590966e58f49db87d8bde42a82ce5b8498b2b882ce262919a2c09759262e3ca0f9898926fccfa26ecf4e0bb49a70348055268ce5e28d899f1d486c64078ed1262e1f62f7837627182ce42a8c5688da7fe071421308484e125de2a6253417b05e8976799854a7d2497714c853a7ab497307187f65d095ee64c969e648836e64445431509a5e69985466984543150853e1529abd150dafa1509aad25bd1de0009afa14d9a6125ad9522a99945256c69234e428b0a2826e0154957256896a2559b6d25ac5421519b71256dbaa6de853e6f249571529ba1254c97636f8f81253c13603080550cec33a1fa43072db8305052c89e05249472978e1d250c1c249290d6481866a2d4a7d924ed0ae16885be76e49378209525249c66e4b24917265898e6ed42f33a682f1244caa22a39605243cd0a35847f324387f27f2852a7db47f315187f1243e00e7d4852e7eb48ff1a786760cb48ef1b18ec5215df1a0d79d95172c8569fd452331d80be8eb404b148804904bc52204b411714885c901ec11601e45931488591154c522154443314884310f4c3d201e48c747c8079044c11201e447311c8079033c52203348bf148a305110c44201e40a714880a5122c48a01e414b1488149080c52208044c714884c50ebc5220eb48bb14889f122bc52296b4897148894d19ec67a01e488f4b3807906ec1ba01e411b04680790cfc5220cf4883148a595005c01601e487b14889a5095c522095486f14888bd212c84a01e4863148a7ad217c5224434857148a211214c52261844271488425211c5222fe4843148a32120fc52255742ff0bf807920ec52283948371488cad20cc5229c1482f148a4e120ac5225e248271489bad1b5c5221b5481f148a10d206c52282d456f15b8079158c56201e455f157807905cc17201e450b1428079143c52214348173958079204c52239c451b1488519145c522145480f39880790c3c5220c342db2a2891e3138b06020a09e47b91f688f8e460b682c5202c3ba1de47ff00087fe14a852669847ff6ab853269747f314e9f1d1fbc7f21fb9fcd1fcc52a1519f7d1fbc53a7ca436b0daa739138c4e278a9d4a1509dc900bc02ea21410b00b8109045c02e04541ab00b81a9141c02e141406300b8061122c02e122411f00b811d0bcc02e0bc422f00b822d1c2c02e1c247df00b8c651cdc02e1cd47d700b899d1eec02e25b47b700b8c01156c02e15647b300b92dd1eac02e4d747a300b92c506ec02e06e411b00b81191e7c02e85b477700b92651dcc02e373476f00b92791d4c02e26f401700b80151d1c02e49d473f00b8f41040c02e040431700b83151ccc02e6e9472f00ba58d0e9c02e0e9472700b95b91c6c02e8c6470f00b90151c0c02e6f746ef00ba7cd1bac02e85946e300ba4c908ec02e08e46c700b9f2d1adc02e5e4433b00b8339067c02e06746b300b8dc91abc02e87346ab00b93cd1a9c02e4aa46a300ba2e51a6c02e838469300b8f251a0c02e277466f00ba239197c02e85c465700b92b5193c02e828462b00b8fed183c02e82c460b00b8d01015c02e01546071819eda14c9f7d181c54a14e9e79180dab28c39a2917fc0be37645f702f9f5d176c84a1fd807906cc82606c42cb3df840e10588a20b2870d173cfe6a1b407f07e822601f41b33f6a86d057c15e01e417f0628b5a9c540db0a6961609190d2234a2e9014cc5e02c83c2918404b3f6986100bd15e06c80da9358112014802e2458912012a872867817d13dc84e13d8bd106ce5ee06c40db4228052244a19e03685ce00b804a554884205f45cf17f8051036c05203699264d040db18286022ed8c8618185f61768cf633f8cd218394d642d95221739392036936e4988182425a81a463460f6498051182c052244a19d181c0522438de5180c5da01499264de45ff3178ac917dc11200b804a17d817d0d1c3464e945f731c890e17da08601445f78fb81120148cee2448cd28678e7117cc8ce00145ef14c9da5176d04206c45d37c79ef61689c79173d5522aa9521172cfe60ca87b69eb87e9171cc6a02fa44516ee6ea42f45ab82496f608d8d0d164c0b20f0889e05242b32b082b113ac4ea3a5872913ac592560818e13a45933a58bf509fc27e995457f) (ReplayFast.packedGroup 6 0x6838266098800a08c9aa61969aaa32484b211f9aba69b8d6a1688459088da2a13980ae4a58d2615ba0766af41d7040800202f81d621b9aed075c0be260895a68b84fa13991be85081d60c8822269241d702f840a2c48b7e2db93260f189ce6bc92520759a110f1cb124c9810202f836e0f182c217985de01698710f1c00202f840a2df8b6e15b824a6be83c61999a1249489d5256c102000886f14a85e9040c0be0db840a30c8b1e2df8c1a2db95b20dc81024bc47df27589ce199cea636ea0ed198db0e6c58d1e6c59a1e37f83c630a911d0dbcade0c8cb7e2db89ce12c89c90b6d9aa247999108bc0be452405b1d680be101a40601683e6317a61d016c22e01683fa3848e0e38286661f3405b044822e04b805a02f82b60d4a6ca9b383a908bc05a02f822e0ad8352983422f31d805a02f900a3f4866212682da86f811222b808a29889624b593c218595769838dbe01083d60ef83520b586521b9836e135812a260800608b852a0c8826e2c58fa6195cf9e7e0432371b9bf23ec914e717422f0c8826e7229bf64539c7d016c0be0448d4221b83ea1f7805a2108b1a4e4405b1f7811202f8d4208b8ff221b83ea24088420168f1e19547df08b80be21b81120fa88421f7486f08b8ea221b88e674c486f3a8822e21b823e1f7486f044869e02180be08ba4063fc8c764328eba939a1ee21b800508bcd42044881208ba7222c48e0e38486ba1f3422f3828cf204480ce08b46e31b89d69254c81231aa175253da5268d854a692493b05a8bf656049236fb9bc614e9b95245c99a2459ff5235c09278540cb09e80c9231cb862df8b1e269474f1d78a65155dc421d3854a155463718d88c614e854a79d48c77dd85327b548ab6da853a6de45571559c41221cf3a044486f000853268d482b7e1a03e14c9edd014c23a01447cb22e84c640a882a2e08c5115ec84646484f1080c11202c83e6317857a08088f51e5dc6614e854a7a146071818795080c6fa1f282010fbc3e602ca611065c1963e483ed218ce1635288111f5e03a7f88f9a7fb44f3211885213c850d1f3c0be98447b701080264f047734e79fad1dbc53e79b475f1d7853a14c9ed11d7de6e1529f6d012cc76012900d0b6d00a0b69005055c156929909d1d1cfce31d938e40246fb0dc808620c41079ed8c363a586fa0418a71134e7b630d8e962b5a8721be810704184d11cac9e62a3886606689420e189aa2d897851c3c8ca001470b33e89591c0c40e25d46e311189390f4d2ae0f446a34ab88c509aca9a09a46631268771190e50a427463f0b2876d16ec40e253427f31a827d06cc1b24e643ef31f83ed016c362016458f10387d506ed2ae06e415302f8151018c5aa01844d31c287b510dca922478082073843682743cb06683c34e296150dbce9225442db3f487450b1c7461a8900d09bd37e589957e06695c107ccd765e641e3335840a33c8812426401f09b81f201482520f08c5e2cd8ca2329a24a2de8a8682e8182078801e4c982c60b680e61c892bd0b6c11605396d90b1c3c22cd801e4c9811601480863178ca22dea0ba22f93ba892826e07c82c65ad401f0f08c5e3288b7a0458052021a0ba22f826e07c93ba00782da22196110b6cc5e0f0a24a4ee81160b1814e5af42c70f08c5e3288b7a82e81823298a862e6805209493ba212a76e62298d2178a4128a381e5007c1e20f08c5e3288b7a0458052021a0ba22f81824eea24a007a40a09482da0db82c648791fe4d883ca21296d10dbcb0631783c2892a40a045884a9db96ca66784d263642db04582da053961d0b6c3c23178ca22dea0ba060805290282520b1921e47f93622219629078c11601480860f08c5e3288b7a82e88be06093ba892801e3298a862e6a40a2cd826e07c825282f80b20db85ba078961a55b96264cc933624782da3e2863e912a3823b7a1a9078c58e5b180e61f381e2232a29116ec1164ee8c5e0f0a0be0539991163c2c648791fe4d896ce0f2c0e63d1436f4c996d666191e64dc99ad09bcc5e04580b20448e3a21b41f331783c282f93ba09b81f26509972045994e0f290ba2cd96aa657858e65942cf0399bd507cc1f20f081160538b3665a41f309b93ba0458ba60b38886654a7fe0f68c4e247996207c96ad0b3c14e651426f045814e58041ab09b81a90b0c002097c25e14a853a6af425f6ab852e6be424703985ba88841c35c89896622836e59d416b07286421ca411731590aa2b882ce9ffa23687d8b6e2dd8bde271898a09782c205a900209181165c8988a0db9895045c0b2190866204580725d88a9a5dd41171c885e622a80e65d8829a219961643481c245a91a6235897209d8116248a6d5198c72206f85e622a80b27289c8272c849e12e897270f9cd28e5811621885323e686627de46432fda5a5091c98a0b08c5688d816a40085e69ff825e42a82ce4df978266498a666e88660398a9a09142c38f283c227190aa0b396360b0a7fe87d8b762718bde8f2898a315a236400825e))) (q (q (ReplayFast.packedGroup 6 0x3aa90060fb800612380560318241123c0be0c986364278022010804604d848e4d48556291989615f85be16c854a7bb425b02f825a185909d1e5c0be1e5486f02180c60ad425b096886d22cd96e5808aae65148ab3098c320ca84f121bc6d63b144e302f84e11b4c0be3ce451b1b487be1948cea146482b0c383621384577702857670147e3147a08236847df2868945141ce2214147ab2dd97e11e2ca2602388311d8ceba5e346931dd8059092c096178967508dc0be9aa86925f1823609292ae02c424b102824a1d442371a4876208d8752354a0911d8c69210280be08d469389fa6aa3868ea21a4474339787511abce8e00542379aa97c620b804e001a36a1d388b61ab94d208d87511abc76223d835208f86ad1cbc4120784707428a3551b7d9f615199e11afc54614e9d051a5c6be1a546c3744852a74746974c686967f546bf4c6854614a9f891a5c53a7cc456b1a586be14a85691afdc8a71f8b2a6fd46977179c6e2ca9bf115dc576700402f0cb802d1a4c76a37a8e8e2da87a90beca7e0be46737e69f9e2659b9d199d78240e977d198c0be91c465704f830d190c81a21186b9083c20e14046331ce865118bc40a104909d0ccc2ee0cc8651183c942318410b999a502042a30117ece12226432302f8321168c7f615bc6c264b456b7309cae2ca9bf9159c08a22f432720a832614e854a7a045630d8a17628d8cb914cccb222a854a14c9b99153d94a0629749139c8b6001447f1a48fb5116c36221e44575d69972006996d0c0c30263b442730da51219743c70db8306580436f1fd95ee6488a9e64b43679c882ed0d7c41626f43571fd94990cdc17a3ae9fde7a985327d043272ae88290c8c116001430b02f870d0c1e4ba2ab931d0b4c0be18142c36dc835e6cd42af1859971097c04e0f68971088c7d6048853a1958b15075c05a0f98a2a78d41af2778095048c1228018f9a80041233e98f9e81241030f9854d02cc0b219040df7e988ce7fa40b33888e0a42740af0878af1013cf662f680b29ff83da317a77648aa0be88d80ae00e8ce6013897e0378eae3af97be40ca34e2e586de0b440df104840a013803a3d9909e0d4a24208f8b961d082d102bc0de2f6919e48aa77602b872e9d18f362298751037c0b23f9a86e3d996f63a38e861a4870a1a0a74502bc7421a6409755c92e21bb409312880920d7849e159809215884a6022840a30b8b820d480ae025853a000847604f93da231820a40d4097024835212980de025849e2c4800a8569b0a6b99b1267d9a3226582de5ad40af025849e2c4800a8569aee67881ae6bd89965ad409315880de04083661a7867202b825e0888091040c0be075409702580df30b91d5025c09619c80be2c4800a856809619d84fa30b80de2e0856214e80024f682221ef9035037c0962c4800a856867219d862d025c40a30c8c2e306808a02580ae12880be1fa87e211d813e0c288c502bc562129808a127800a1028c3230b8b1e2df8b8630683661a790121fa87e211d813e4f6805612880d207e88be082827a27f81026948b822db8fbe2c4800a85680ae03741032e08b861c18c2e306901267c9ad20c8a6d65a140af04081222658f5e02b927e0d59b1a3e89ae9048d9de3e899f9040cb822e187060c999de67681226734097158822200080960d9869e097853a0d98101097cb822db849e1298fbe30b8c1a40482220009ad617e9afa1e29931025c22200084a61278b12002a15a12883060979b0a6b99a326b5862e6c499f61a589960b780961e2968d097c56202f853a0254223158808a102847604f842612888c5025c4a61278b12002a15a2e08b866b69aee6b29af6128847681999e206b870669c89961af967d01bc90601b838e22c91bd002cdee00280962c492d61028b1e2db816228982ae01541ff632871e5ab41231af98ed002c00a17a41030d49a49037cb822e187062db8fbe6c39ade6b39a766c186be3e898ed002cb7e2db8122002836e2df8b6e37b89d6272835208695b2037400b02f836e30c8c2e2df8b822e18b6e00286761a281fe08889d682985ea097810212980021fa82c26aa9aa61208df20168c921e287065a683365a2425f0888b6e2df89d607f80be1299aad088c00a19d81fe08884a26a980be6ab868a354840a30c8b7e2e08b862db84b211f89ca69b8706a0c8e9e6b08d8e115860e000878a169983d088c0be17a84a204082c107fc00a19d80be17581fe0408002088825e17a43236b886be69e42630578055088c40a494840215b852a12c847e68b9aee6bd9aca6849a7201b890608c813218c856907fc1022db8b7e27389d617580be17a8eb20b041d730c8c1a0dc400b075800a04080026b180be6c0852a15b824a1028b7e2db87de075800a04080026b180be6c0852a15b840a4948661075cb7e2db812312984a2275400b04080020db8982075860268a9ab2139806e46f91ca474a17a4299082088800a072832204881fe675a566683400b68a800202288be) (ReplayFast.packedGroup 6 0x183a609c81923cd840509cc3be0f588920c08272006871e59142735b898a658d97822ed82721f099a90e6e6ba8f9435b0e6a57e189404b18580be374804a10281121bb875a24083d610f8406671851220b825a21488aa1728da220e835a0b5451302f80065b798ea1c783a5101e0923c5939230143a716b853a14a9fa1012c0be37481120128406427861e23a88de021874e1a3851291c88420e944072208111012cdd2044804a220840617f404b02f8112374804a3ce840702f909e04488e60ef85121d3404b02f8112101808601285cb207885228488aa07145b302f888516bdf161519f4915fc966703456b02f8c6e8eb455302f9e21152c0be28a909d0f2c6da1b98285065c0be21387da2f440470fb8045025c8660f2404701183da0658095146cfde4e043c39be8eea3b9a7b9065e7fe317a236007811624e8519025c04e9ff83c238c8046317a2360f6809600781164c295f657f95fa55e95f22f0829a06593262f1a8461d4884e15243c30118c5e88d83da025801e045a7fe15495f657e957a57c893a56d83c221c8876576827657245530118116587804600795829ff804658a83da0258c5e88d8046007a7fe036961222d854b24e83c1011c0be31780468eb41972a289e62578b06313891e065404706c801e011453f02f87727bc44ef02f909e02c8ed9092cf4e366a5d507ac0be18b88ed071c89a9c841c302f8006036c0be0fba7fe00783da317a236036a4f201381c5036c0be317a23693c83da007a7fe04581ea03684ee06f893a1469b2607085265b496ca0929645149c0e65d8998265e824b219838a4ab40db02f80da317a23693c83da007a7fe04581be24e852671d851a6c985e209280e662241eb02f80da317a23693c83da007a7fe013811607a426f34d89b63d341eb02f81be09b81ea1499b2666480e65b8452702f84ee71d8ec623484c272644ef20992ad07ac26e13b40db02f8c5e88da4f20f6801e9ff804e39d80da07a44ef025960e586957e58984ee57041eb58d98a666e96e266485e207a40db02fa7fe06f811613a851a036964659d96d209296ca219838a4ab9c75036c7222f080da5da999e3309979036ce76036988a5d8998217888662a48a0e8b840db02f8aa60399cb23ab9c7623085e20369721146c096571961e560962a58484ef21983c110cc0be10c84fe317801e9ffa3ae06f893a72e44c728984bf02388bd03ac5a6956910a41f8e0202880f203a8a9a1e444b301d8dee04a443302f84320f88005123c0be5e3800510cc0be78a43af02fa35e001434702f85c90cdc0be3f987c90ccc69e901825d0abc0be7a4852a1db404702f85963998f523938c763f3803e4028ea23a3873e02f8e963f380461028e1e1ff86ba08b425f0d4822d032c0be9fd8cd6097823a1a980c9097c0be42787fe3f9832a34ca4be158822d032c0be9fd909e3518d423c0823a1d980c908ec3f608b422302f87523338cc608d8d4a3548d3e35590061a58ec63a5823a0fb88f223e800691786860ef83621fb8b4e0888f9a24e856a670423b02f87523528d3e3b18e963b58d521a590061fc823608e82ae0458aee1598052097893a0c9c0be24f9c750abc0be00184e62ad87ed08ec0be9e78345067cfde3f384c607886921dd80be1318fce07887523528d46350823a8d78f020ab9e9206780be00188b613181e21d48d4a08d845608b42af02f800614a853e17c9e72654a316476423b02f84c63f381e21d48d4a34c85523508c2208d88ae08e80520f6a2369ffa53625c84323e6826e71d9c5a1499c3908ec0be13181e21d48d4a1ed8d323508236001a4ce0aa85de7a488b665482ae3a7a71240c8bd208e83310abc0be0f38ed23a585ad078c0be10281e2045822a28a80060f38d92534816e0db422302f82e606f87521a48e4a427412302f82220488fa614e8b15085c1360a2421302f8345074c0be08589f612c821105ece269c8836a0ad40c70bb82b63bd8631021c0be021909e04f854220a4087021813e206884622093da36888ba0da87be0bb408702f80c64018086824a4ce0aa80061e5817a14c81d218d8eae3af83261818d5e3e684ee65c92721c384e64398f3a0cd874e34a8486082857d05ec0be12d84be05e86062328fa60ab41d302f80061e581d23ce85560d4820a0ad874e12e84e61818f9a0ab408702f81168a7801e22b80862a19e360d482b60eba74a12e8ec24f684ea15540878a783ae02f8c5e0218636326813e2db830d021c0be007811622ba74a3178ace3ab893a155813e20c830e02199fe6849a16686a4da68143af02f8c5e4278542195431736883ae0d68839096c50e28480425c442434b4998d031c0be031813e1858542090889620c424302f861615080c602182ee0ad80be04f8026146864223e40c702f909e09682420318499096c0be21b909d090c0be096909e3af8eaa40183ee001848e4f082421528316860454b02f854a155970224e454b05189ea06f424302f825a4278ebe)) (q (ReplayFast.packedGroup 6 0x7839ff20829ca1038c0b23a687f900accd633e802a126823e635a569005d2ae17a80161e4403f141803e13483ed00fc03e4e586ee5d8403f14183ee8d7a7fe0f981160538046062803e51c99020f689e62a4968e0a684e6644403f011803e141a7fe0f9818a1d590d648190d245a90ce0c6885a0138116320997a66483da0e289e62a4a4529f596be39d8b622d78f6a09480e23f280fa26d9989038c0064ab8506216831a01399920f696be3da82521c894f60458376053a78e40998d21468f7a1b280161888ec611c8dd609b403f0018506011a7fe0f9818a1d590d644b885a04583760538fce00f82fe39d838a038987d053c5060fb8116053a7fe8d781b209d85920f980465d8850665ea7f20e2414f14183ee053804e174414f27d804604585ba05385b2317832a14187225d8997a9ff8fe609d829a0f981be2fd988a9fc98d20e189e62a480723d590d28e3852645a8b8254086ca1bc862215c45d327d8046045814e141975e65da7fe09d83e64df98866138a92178966a9cf45b316c83da21296bd053c89e141888601483ed01fc16e01f89f6053872d16ec50620883ed16cc3ee141c006141457b0638311141d4a21bb9945139c5223f386aa8e344d30d3801d0fbc3ee13f84e60c2857a134a6a614144d340e85b264499921fd823622898d2134900265e44d32d2998a3118b0653d86a65af988a64485ba0f984d23a5873205c92ae17a876a26145bb0a88bb631e866a279924a45891fe1e386ca27d8b5e1bd961115ec3ee40e84e613f857a16c9912664976253d87f61a9831a2d296be662829a8f38a86400810665e8a8e0f945b321287f651c8746643457b06c97620fb903a3f981b2664988a5efa7b63d98e760f998c21ca961205b9979141c1b235943ef66394ea1bb426305c82610f9d98253786ed0bbd97e244997e4c541ff00181fd097c2a21d241971a48606264882504bc12e35089529be410b04b865209783329be83e60018c3e30e8c260a187fe10386ba0c7810a065808e059878208e419700187fe16ea4e68af819622989b60fb425f04b865209782ed0fbc2ae13f43e7350a6fa2048e0e17e43df2848791018c00601842b70f8a209080c2de18783521dd41d71dd88ba08c86761c740ef1e48606027818203b845e0d4877622e86261a28301071c3da04596c905ec29a8884113368902685d866d040d30e227850622640f717c830a7e5409317c85d1016c8a6001c0060f787cd001c3ee001805a044888a1b5a089016c05a03d8092044879223a86d103dc0f6040800622288bd03dc10204481d603d813e20681c503dc112024805a040861221181d603d93d20808c1a31a8179080c09201681020018612239832a04482b61be41d704097aa00141030f9805a02485b2080805a0248c56075810204488e615e8b6e32841d7044a4021508579016c1d601682b70018c7218041c75948352001832a1cf809290080f604482b64f48846071461304f811215086423674603044888a20f452b6718f4a5e0412304887d5024c0920fb888a001433721c833614a4093180840a04486121e8813e0ca8c721d68516024a4011e8c8be18046130448602022883222f40933328cda33a80921e84603184800513ec60215184f903dce0600140bf02f80f51b7c0be1b7472f02f872d139c0be139462f02f862d02cc0be02c454302f8541037c0be037410b02f8109238c0be25348df02f896d1d1c0be1d148c702f892114cc0be14c415702f81550bdc0be0bd48c302f895518dc0be18d46fb02f86f90cec0be0ce42c702f82c51ffc0be1ff45f302f85f1173c0be173427f02f827d22fc0be9cb43d302f83d11f5c0be1f5414b02f8149117c0be11748bb02fa67d13ec0be13e43cf02f83cd167c0be167489b02fa7f5224c0be4c6483f02f883d221c0bea13455702f855521cc0be899486f02fa0f1219c0be6bd484f02f9f09210c0be72b483b02f9fd920dc0be6ef482b02f9f55209c0be7ec481f02f9f011fcc0be6bb47ef02fa0211fac0be7f047e702f9bcd1f6c0be80d47cb02f9ec91e5c0be7ae479302f909d1ddc0be746477302f9aad1dbc0be6bc474f02f9a491d0c0be678437302f83711cfc0be1f9471f02f9f8d1c3c0be6f146db02f9fb91b0c0be7f846bf02f9fc51a5c0be7bc469302f9fb51a3c0be7af463302f9b7d187c0be772461702f9b4d181c0be6e845ff02f9cb516bc0be70e457302f87e914ac0be1f6451302f9f65101c0be7d643eb02f9f350f5c0be7ba43bf02f9b890e9c0be6c9430302f9f9109cc0be6ec41e302f88823ce400718580be93b80060788c16352840a0168a2a2888e520bc8ed24e4901e15c41e3001861609c8302044805a74a822e23881e21d0430302f82721858112001805a2888a321ff854a36788f20d495a21ae823e40782f23b442730448836001c616001404b02f804a10c9d0e14b9d19064c0be7ce852e7e4404b1af86c1001c11222080be1d6890223c83ea18b85220128112) (ReplayFast.packedGroup 6 0x21e829e01780a2289859a13540a31b6869610c83a607680ea0eb882607e88da00f859e14f85662af86fd017c4320e9829e1a580a2215804a01781da03a862e02d84ae34f819209b86b61fa85a6069429f10c83a6012805e07680ea0eb804618b852e07383d60c984c6159882a0b889fe12b8d3e064826e1ad867e14488920a7867643f87060fa425707683ae04f889656c41db1e4813e150864213841972b684fd03ac3ae01182f604d82de101836203a85420c3879103ac3ae01182de10183420d88352065898210c862e00283be0e9804a076805e21583fe12b84820c081921a580a203a833218987ea19d907282a86be47086b2114826e09588250ffc3ae01182de10183620bd85660ef84320e981da215835201281960028342260862e02f8932095842282a83fe11e8d8209b86090ffc6da1a584d6243868a196926e1af871e85ea1b679384de0ff442310c83ae01182de02282f615983be0e981da1b68d0a215819621f87ea24a87021a5440718581da18743bf06583ae01182f61598c7200281360c342df0eb80460bd813610c86921db855214b83bd065c3ae01182f604d843200f819614b82de1db85520efc64210142df10c83ae065852e01182f604d81da1d0832222583bd065c0460bd819602184bd064c4320e9804a0b781910fed59a13f43a7181852e0ef420308083010e7c82a26484050d6c7421fc8996219434f0f884fd0cfc9c613f43331dd871e0d683010c8c432230852e56c83bd0b8c5e607280be0b884fe20d81169ff8aee00788ae00fa53611783a60e7854e1aa891e06284710b8c1ce17981ca02f832222b84fe9ff8aee0f6801e00f842294d80e60cf8842247842907ec60607e86d906bc5f62658829068c4fe068811606b80be123894906bc08e02f41a38bf84fd059cbd664540ab13fa35e9ff83da317801e88d803e02a80da04587629f040ab06f80460a280be0598eba3ab843206880aa03981ae17f899621040ab1c380aa0e9428b13f8eb68d780d9099cc4a35e803d07ec99620941a71a587ea94e90fe428a356099871e19d88b9068c7e61fb89961f6416718c881e265884d02fc9d202f803d056da3e1d38546694407f2bd803d00bc02e01f8cf227d814a0c7815a05b84fe069810e27e8c7688a8fce148a10231083322e1a25900bc9f60528882056816615681fa08b815a27d843a052816615681fa220816e00b83fa084402f068815a27d843a0d3814a0a2802e059855a07e88820c782e23328cda3a192c21ec838218d443b06887190aac99600f404701181b20aa4057015843a0de404701184fe0aa856a176852515ac2aa17886ed149c2aa4c085261d18569149c526011903a57944f30ca8c723d283710aad33e13c804613f82aa63585aa37a876a57ba1f21fd85ea4ab85811bec76a5f946d388c803d15ac04615a884a0aa456b0aa84fe15a87f606c95e9141c9167fe433f14180e60cf42cf8bf803d083c03e0d586d20ce86ba0b34007001820d146c00614643c300183c11bdc00622c40cb00180c908ec00608e454f001854d0c1c0060c1445700184551b4c00625a44f700184f50aec0060ae40a700180a51aec006476458f001858d0aac0060aa450300185011aac0064ea46a7001921119ac0062f4465700191cd18dc006933461300192a5180c00653445fb00194b1178c0064c245d300194c916ec00653043f700183f516cc006632459300194a915ac00657f452700195d9141c00657d44f30019601139c0066574473001995510ac0065a943ef00194b90f9c00665843c7001996d0e1c00665a435f00199710d5c006654433f00196a10cec0065ab433700194690c6c0065d5429b0019759087c00663141c300198fd051c64a0ce40870519d2a021811613f832a0434147087808630f81463518e5219b87ad051c29a0518e960018086289821e74a8c3e30e8c323098116186a5ea06f832a0d283420c6863607085560db93bd0c6c1be0c641470a6808604e8a260878c3e30e8c32309861a97a834a0d0814625e86d20c6c49e128a66a23581ae437429b22a8085087c21e28c862d087c08630f8c3a30c8c260878e523a18e2e13c821e3948e860218c3e30e8e2e30c8c261f491920cd421f0218c3e30c8c260878e5e355833e1e4421f001808630f866e087875240993920a68a2628c8ed61e48dee856a83a10a429b0ca8085087cc3e30c8c260cf410f0018356534408705b8086102810e28c8a2608786c63b5421f0218d560438a3228984a63b08e8e102865d021c10e28c80863538eea0878b3a15aa2ca2f88f4d087c00628c80860438c2e2878a2628b8116195856a18d821e2cf892e058837213f8fe60f1822a3a58a7a0e58979087ca32021a2ca37b810e3538eea15aa3923d3410f28c8a1e289808e28ba0ce0a68b7e2c78b120bf88de087841204f8086015a2ca043a4b1087c29a08782ff2c4800a856421f28c854208788e10a6ca1e454426f3ba8ef60b5414f335840a0d740fb)))) (q (q (q (ReplayFast.packedGroup 6 0x29831e180804600a87121d480c63a88eba1ee8002060820a09185c69af803d000c0021b886021d4831e0d8839285d8112204865e51881f20f9803e0638245031c046078853214080e6155803e063934e0f940c300f8dee1ba870222340bf001856d029c0121ce80a61d983f5029c05a19a800618d8012011802a6d480a677385de0739c160b983d21d440a7016866a13f849e75392ae016866a02985ed02dc3823a581be24e8575004c73a00440a340e80b5004c9f602f80a216c81c202884fe1868012001863621a801e01680a608882ad02fc0a213f800616889f5028c4fe004800618d880a02480a219980be66d800605b803a18d84fe18680122028092028866602f88b60ca8fe600a871206680c263a8f560a98c6243490d645a92061b286ce4d88622111803e15c8dee41184ce218888d030c00620280a2199863613f801202499c602fd03a05b99aa02dc72a66e40a300184fe004880a02486360f183e6026821e0c68c6205b819a2508039026c00620284fe00480920f986362ec85b20a6816e3d582a621d819a00e809a00f811e0ce8942585409b2579385024c61a3a5a4be2b5802e3b38b8a8c282f1018c61a3a5a4be1848ad63b38d32109402b1ce802900ec356669903a66a402b00e861a086802a0748ed500ac03a08680623a38e8601d861a13fa40602480fe004802a028409300e801e13f84aa165861a19a805a0ab89f5018c61a1308ed100ec71213084b612a84921ce876601883f602b80b20d0835201d80060248da23b48a2a00e845a04b87b6031403b28a83420d88da285d83f601d815e20380b62b1812a00e809902dcda229f8afe27e930626b89c20e49209024c0ae16583420d480063a58a7e024901e1588b122c687fe05386ad024ce8e3a5800618d80ae165834213f83b22e185623f7819e1ab860222d809102bc3623f9930e293889e4bf406300184fe02b80b61de8636430806292788ce3a5893a7089bfe830880643b40b702b80b215780b60018636430866a016806215d858a75f40b302c8ec502dc0ae001855e4d680b617c9d3e75b9d961e6863615d83823a58a7d02dc046035835602d8aaa312833a2d085b102dc07616e815e1568a7e1baa3a502bc1da02b859608b40af052a40608e406370284ea92740071da800500ac32a3f989f61b580ca1968571004c5ce04389f5001c0120c298d602b8f6649a803e1f184fe00a869a2dc8dea3ed80b63cd8e8e45f97be1638f820078046001a19e40087f602a836e64a969e62d8c460398b41001c0b63a397be1a6917e11b8f6649a8fb63cd858e007a87e2dc830a17c80ae00f87c608d841a0188672041911a4ab84763ae80060784063011803e2bf80620bb83f1018c50621b405700f8aae090402b37a8f6649a8029004cf6649a801237a8029004cdea02d8e8e1a6917e11b82361a68b723d980622de80b63a3917e5ef8c2230f80be0e5911a0d4801e3ed8f3618f80ae49a8012010815e058837a2bf80ce11d8d71004c0b63a397be308869a2de80620078c3e3d9926a635a87e3ed8f3618f917e01182362dc80be0e5911a0c183522db80ae00f851e015802623f832e1be92ae0ce93c2039801228a853102fc3a20dc80c208540b73ed8f3611f8e861ec40af17396f63a38f663a1870a1a0847d02ac7f664b40a3182862a051409f21188aa220881a14585c6970836a0d940676fb8992811404b266898e6f6853a6e3402f4b2805a40c401f0ee802d002c00a007804a12980be11d849e13f80aa2bb827220e82aa1b0405f05087dd007c00a0078eaa002801e0128eae02f401f017801e01280be04f84fe3178aee0c3835a00f405f0a28009007c066007804a002843214c853613f805e0e7816600f405f13f805e01bcaee00f405f3af81ad007c04a00282c21e587ca019805e10c8ebe1a38ab226484fe16b803e02b801d017c04a1e580660b080be0b48996017404b13f806e01280d901bc08e01b83fa0cf894901bc00a089834e83f84fd019c00a3ae8eb6068404b872800a1d884fd002c00a019828201283fa01b404b00280660128281019c3ae019806f01182f613f801f04d81169ff801e22b81b5019c00a3ac80460b881fa017c03e012caee13f400b0eb80ea076800a017848202880b607e803e019804a06595b1019c0a2076800a017848202d81fa00f80ea0eb8196159404b02888560c98132181809e0eb8046117840202d81da002805e1208352012815a0288606027885602d882601981da002805e12081fa1b680ee03c806e0808232196871d056c606209806624186da41b90723b291c2075838d02dc0a218181da03a83ae01184c6289878a117832685892d61668352027898226ca11e19d8331028c1da002805e12080ea0eb80460b884c6289878a0c981ce0c8400b07683ae011843218b8b6e3068b122c687721b7800a0bf85e60b8803e0568d3e0d480e6819842a37a8dbe0b1824a13e405f095821209581da02280ea0eb83520d88342) (ReplayFast.packedGroup 6 0xe906a1f081c209d85b1009c61a01181be0f9857e2a78ebe707401f3358cfa1268d9a08f401b13f87f602f401700a800618d801200780260a6801600685d20108046061803609d9002087803a1f0905e2eb894200f86ea1394037005802600a80060a6801200685d201083f6011801e0f480361d4901e1b1858e19e40430a6800618d806200440370f484f61d4865639d8e963cc83e5005c02a009829a007800618d801240089f6057817200e80460618aaa005827624d83d202d840e119846a485875201e864e098865e6809c1e1b9824e9e3805e0da401700a802600789f6001863600086a201685ce00d86461d487be192826202d846e00540373f9832a15c850a001829a004900200e85ce24980a619b8e964e48f221a98b9e00d8d221394037004809a01187c216c4027007800201580268ed80363f78f72024902500dc002009a3b6007805600186a217a828636683a9009c01e0158006000841601c88a23d8808693d865200d804200982be27d84420c785ea0038b5631a827e147812a00584b22f285c1024c5ea03840873f78f724098002007805601c88a2038801e17a407310584421d4401f00a800618d801200084fe02780720d1835e07084de0078046177808602486f6028831e0d1885e214825a20b85ca0c582d5028df167c98fa63e7854a7ca9f323548ea63ac81ea1cd40931ba8ade0f981622a7850e7c9408700186360078046177802a01c834600484fe0d781c21378bb2027803a02186ea15e83e5021c03e021827e0ce80e60e640878d886ba2209f21007c01e01cc4fe027802a0018636004829a01c806305b803a31280620f98a8e02181c24a2891a0ce40870a6819a004800609d809a183821d018c06209d809101cc4fe0278072021409f173810d021c02a0a680460018636177818606f8456702407300a829a0048046001863617781863a586ea00f8bae0c4803a01ac9ea2b0816225e402b0018636004800213f88b617c830a40e80f6771955600a87f602f827622798ee199852a00e80a21ba809200f80462eb87c100ac006004903a555863600a866601a816e00e80a2046806101ac00600a8666004903a555800217c830a771863601183f60619c7206fa69a40086ea9a2894a1a982da7e6402b001801240e955600085f20c29dc613f88b603d863612283960ee83b663b9c7201196e206382a266e90021ba826600e4013000800613f801200a806a4ab83c622d85f20c280f61229dc6671954e63a83960ee83b618d9c7201196de06382a266d8e961ba80de00f85be0a3a22101ac0aa0f1402b00a83c5016c17214685ea0ea805a0548c6a1a8800d016c51a0a48d360f080b100ac006199802a001801255399c613f80aa02f830a17c88b600092ae17a9f9613b88160bc956613280d60f2878609e96dd00ac01255384fe02a800201686a21d44013004800600a8666015c5ce030402b004827600085ba0a683461a88101004c3c60c285f21df800213f801220092ae17a91967719e8a844841e01a8352745401300183c60c2827663a99c60dd800200482b205b808606f893a66d8046703826a0fd803e09e95dd004c0060f1830a17c954e0dd863609d80020048046186809277199b606681f671c4013001803a0f185f213f88b609d98ea0dd8636061905e0e290d666d908e3a595e2077802e2a180560358dee1ea400300184fe1c4802a00480460008fe609d863603183c663a99c655388b63d587660ca96de2f082a203086660fd8186417807243480e6871916a00f82ea1b386ca37b82521118622a02888e15c8c1a31c813e56c809d031c00200180c640e955603280c25e040cb031903a00187665b88bb6000827663b863600480461c4905e1f090d200ea1c613c82522d140c7001800218d82763f98012011802a031835e16c81862ec87c200e82b20f9826a2a7803e2428dee2b787a9031c0021df829a0ae80c30d181b9029cfe615c879e1428925000c0c2001863600084fe02f87f617a92ae1d9873a029831e17c88b6004804600a8712400815e05c803a03198ea671954e5b7855a0d887e21e488160bc888e111812645b842e424825e00f86ea66d8a9206381e5031d03a312955663b96e20a88bb635e831200f818e1ba99b9030c00213f80be1fd876600185f20048046060900200e80c240e83122ed96e1030c4fe00080be1fd92ae05c81821d9873a17c8012011802a1c498ea55396de0a8824603040030f1860200480461c480061ce876616c833a0a880024ab85ea400803a2aa8c4a8f98d7a493803e4688dee1ba80b24ac83e5000c7660ce80121ce81c2180804600a800600080c61d4863622085de1379d966e185020399c5200f818e1ba83e5031ccca10f8dd628483de1338e5e1ed8109000c7660ce873a16c81c2004804600a800613f849e12e8636220886a00080ca031875d032ceba3978d423518f02274820d000c1c20018636137888212e8486004849e17587660ce873a16c82a2)) (q (ReplayFast.packedGroup 5 0x58eba0018022022830e00c400700280020f690c62cd8c5e006803a04e813e0dc80321a78005005c00231780422cd90c678d8a863288b9a004801600280029ff802a00d83560e1835e0f98f9e903401700280023178ca22dba7fe00a85e618787f622d88ca0169dce7718686005822d018c77e147405f1df8441005c6f2005405ba038015015c77e16540531dfa081012cfe600540470ca801500de7fe0f983da134833a3308299009c276005400712784a600485d604880064df8026079908647f936266a4033010a7fe954855627780e614c807600f803200e402b00a8001005c00201380460008c5e00d8016004802a010a7fe09a9921011c04600498b500dc0021348051005c00200584d25cf401700d801601198b21c580029ff991e0b38cc200a40470008012002804600da7fe0b3804a014c0125d0404b005991a6488096619404722882ca014800100dc012070402b00d802a78d404301b86d1005c016004969d00fc1ca113403b07293c100dcafa011402b0f88045009c01266e401f3138435006c98225240170f68001004c7260ad8001002c116000400712984a2002804a2318066264853a7dc4003001a106000400700081b200087260008fea00180121bb948a2f98335004c0023f38c768408efe1488e32186846274a84fe1fd86ee102841216e85920fb85fa2a383ce285807d001c84a000c0164ab80023a584fe001801e0d788b600586361868046004801a4c382b25e0803a0618aaa0094003001801e0d7830a13f88b600586361868046004800266e818e2a780fa3ab92ae006930e5e080271e9a6c5007c0160008026007802a4cb85b60df402b00d801240e80060008016009801e18680460f98a9e010833a18d818e17585b207f82a200a803a015803e2b780fa21a80ae0704057888a28e112402b004903a0018016007861a01183e618d818e2ec802900dc01240e80060008016009801e18680460f98a9e010833a18d818e89785b207f8f560a89a467838b0a00f80362b78039010c3b618e827a0be401f004903a0098e9629585b22ec8016001801e0ed833a07f804200e8de20828229010c2a2005861a01185d60048c4a35e803e4d381820c4401f0098e96295801240e8006000801e005861a011804200e8c4a00d818218e934e82e833a07f803e0a58d79010c66205d81aa37840370048bb2005861a011802b1758311009c0122ec903a001801618d861a0118002115829a06180263a5806a) (ReplayFast.packedGroup 3 0x31780420068c1213480125de401b002808e006858635392b9005c0e62a6817e2578016303a71d005c0e6480920e871909605e88d207b400f40fa2ae4124007004800a000a7fe0058006317815e3288b6e17a815600380460128c41003c00617a801605c8002317815e3288b6e4318b3678d80420f6802a017802e008800e3ac834a018879100bc00617a80029ff84d200aa5520058172317815e3288b7a2dd8b722db9e361ce80321e48e9e00b4033104805601480623b1864e1308496034402313684ca02e803d005d2ae001c00a0008c5e3288b6e78d80420f684d29ff802a))) (q (q (ReplayFast.packedGroup 2 0x66e87221e1820600990d205aa7f2585400f00183520008c5e010801a30483da00a8a9a008818a005800e40f80e64839096079801e00496d9005c00a0088002317804200a801207180160d54023002800231780420f684d2008802e004976900bc02a02080e60049645008c0060d48002) (ReplayFast.packedGroup 1 0x280060049775002c00a00380029ff8012667400700380060d4800231780420068c120f684d29ff802a2a980125b499b20f980e6247804e)) (ReplayFast.packedGroup 0 0x84d29ff800e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  intro h16 h62 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34985 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128),(zp false [27,51,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,59] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(zp true [21,35,47] [] 0 0 (by decide)),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z174,(zb 18 2 (by decide)),Z174,Z174⟩,⟨Z1067,(zp true [37,38] [16] 1 0 (by decide)),Z1067,Z1067⟩,⟨(R Z1677 u128 128),(zp true [28,35,37] [] 0 0 (by decide)),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2521 113),(zp false [9,17,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z384,(zb 38 2 (by decide)),Z384,Z384⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (zp true [7,31,61] [] 0 0 (by decide)) u62 62),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1949,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z614,(zp true [7,28] [16] 1 0 (by decide)),Z614,Z614⟩,⟨Z1409,(zp true [14,21,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2102,(zp false [29,57] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u90 Z927 90),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u90 Z1563 90),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [6,17,53] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 23 4 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1108,(R (zp true [41,61] [16] 1 0 (by decide)) u62 62),Z1108,Z1108⟩,⟨Z1774,(zp true [31,35,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 44 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1284 90),(zp true [11,14,38] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1997,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1997,Z1997⟩,⟨(R Z2757 u56 56),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (zp true [7,61] [32] 0 1 (by decide)) u62 62),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1443 90),(R (zp true [14,28,61] [] 0 0 (by decide)) u62 62),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2202,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨(R u90 Z2990 90),(zp false [20,27,39] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 3 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1019 84),(zp true [28,38] [32] 0 1 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1599,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z300,(zb 27 4 (by decide)),Z300,Z300⟩,⟨Z1152,(R (zp true [7,14,61] [] 0 0 (by decide)) u62 62),Z1152,Z1152⟩,⟨Z1837,(R (zp true [35,38,61] [] 0 0 (by decide)) u62 62),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u90 Z499 90),(zb 51 5 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1346 90),(zp true [11,26,47] [] 0 0 (by decide)),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2048 u111 111),(zp false [20,24] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u56 56),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,21] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1467,(R (zp true [14,59,61] [] 0 0 (by decide)) u62 62),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1035 84),(zp true [31,47] [16] 1 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u64 Z1634 64),(zp true [26,31,41] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2505 49),(zp false [6,29,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),(zb 33 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1168,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨Z1881,(R (zp true [41,59,61] [] 0 0 (by decide)) u62 62),Z1881,Z1881⟩,⟨Z2662,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 57 5 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1365,(zp true [11,37,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u120 Z2078 120),(zp false [23,54] [40] 1 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [17,29,51] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),(zp true [21,26] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1504,(zp true [21,28,35] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk43.2.2.1.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3103 u128 128),(zp false [23,29,54] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zl 61 1 [60,57,53,45,29] (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u78 Z1548 78),(zp true [21,37,41] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R u84 Z179 84),(zb 20 0 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1090 u87 87),(zp true [37,41] [32] 0 1 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,35,61] [] 0 0 (by decide)) u62 62),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z390 70),(zb 39 1 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u84 Z1244 84),(R (zp true [7,35,61] [] 0 0 (by decide)) u62 62),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z1967 u6 6),(zp false [6,29] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z618,(zp true [7,35] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1413,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2973,(zp false [18,29,54] [] 0 0 (by decide)),Z2973,Z2973⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z957 u20 20),(zp true [26,31] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1573,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87),Z1573,Z1573⟩,⟨bk109.2.2.1.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 24 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u70 Z1124 70),(R (zp true [47,61] [32] 0 1 (by decide)) u62 62),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1781,(R (zp true [31,37,61] [] 0 0 (by decide)) u62 62),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z459,(zb 47 2 (by decide)),Z459,Z459⟩,⟨Z1306,(zp true [11,21,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2020,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z2020,Z2020⟩,⟨(R u120 Z2763 120),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [11,28] [16] 1 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u84 Z1448 84),(zp true [14,31,41] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2999,(zp false [20,29,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1023 84),(zp true [28,59] [16] 1 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u127 Z1605 127),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2476,(zp false [6,24,30] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z315,(zb 29 1 (by decide)),Z315,Z315⟩,⟨Z1156,(zp true [7,21,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1850,(R (zp true [35,59,61] [] 0 0 (by decide)) u62 62),Z1850,Z1850⟩,⟨Z2628,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 53 3 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1350 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2053,(zp false [20,39] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R u120 Z2819 120),(zp false [17,23,30] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z756,(zp true [14,31] [32] 0 1 (by decide)),Z756,Z756⟩,⟨Z1473,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1473,Z1473⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3057 64),(zp false [23,27,29] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 14 2 (by decide)),Z139,Z139⟩,⟨(R u84 Z1039 84),(R (zp true [31,61] [16] 1 0 (by decide)) u62 62),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u64 Z1643 64),(R (zp true [26,35,61] [] 0 0 (by decide)) u62 62),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z360,(zb 33 5 (by decide)),Z360,Z360⟩,⟨Z1174,(zp true [7,26,47] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1886,(zp false [3,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2666 120),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z559,(m.conC 0 (by decide)),Z559,Z559⟩,⟨Z1387,(R (zp true [11,38,61] [] 0 0 (by decide)) u62 62),Z1387,Z1387⟩,⟨Z2084,(zp false [24,51] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [17,30,53] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(zp true [21,31] [32] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1509,(zp true [21,28,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u127 (zu 62 1 [58,54,30] (by decide)) 127),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R (R Z905 u20 20) u26 26),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1554,(zp true [21,38,59] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 21 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1095,(R (zp true [37,61] [32] 0 1 (by decide)) u62 62),Z1095,Z1095⟩,⟨Z1754,(R (zp true [28,38,61] [] 0 0 (by decide)) u62 62),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z394 70),(zb 41 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1254,(zp true [7,38,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u70 Z1979 70),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,38] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1432,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87),Z1432,Z1432⟩,⟨Z2155,(zp false [3,6,20] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2982 90),(zp false [20,23,33] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z962,(R (zp true [26,61] [16] 1 0 (by decide)) u62 62),Z962,Z962⟩,⟨Z1578,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk109.2.1.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 26 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1133 70),(zp true [7,11,26] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk43.1.2.1.1.1,(R (zp true [31,38,61] [] 0 0 (by decide)) u62 62),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 47 5 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(zp true [11,21,59] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2026,(zp false [17,29] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u120 Z2773 120),(zp false [17,20,23] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [11,37] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u90 Z1452 90),(R (zp true [14,35,61] [] 0 0 (by decide)) u62 62),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1027 84),(zp true [31,35] [16] 1 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u127 Z1617 127),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2484 u111 111) u128 128),(zp false [6,27,39] [] 0 0 (by decide)),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z331,(m.conC 5 (by decide)),Z331,Z331⟩,⟨Z1160,(zp true [7,21,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1859,(R (zp true [37,41,61] [] 0 0 (by decide)) u62 62),Z1859,Z1859⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 54 2 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1354 90),(zp true [11,31,37] [] 0 0 (by decide)),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2060,(zp false [20,57] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2870 120),(zp false [17,27,29] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z772 u111 111),(zp true [14,38] [32] 0 1 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1487,(zp true [21,26,28] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3067,(zp false [23,27,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z152,(zb 17 0 (by decide)),Z152,Z152⟩,⟨Z1045,(zp true [35,38] [32] 0 1 (by decide)),Z1045,Z1045⟩,⟨Z1657,(R (zp true [26,38,61] [] 0 0 (by decide)) u62 62),Z1657,Z1657⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 35 1 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1209,(zp true [7,28,38] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1890,(zp false [3,29] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u84 Z2670 84),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,11] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1393,(R (zp true [11,59,61] [] 0 0 (by decide)) u62 62),Z1393,Z1393⟩,⟨(R u120 Z2089 120),(zp false [27,51] [40] 1 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk49.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z818 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1515,(zp true [21,31,38] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [27,29,51] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u90 (R u84 Z920 84) 90),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u90 Z1558 90),(R (zp true [21,41,61] [] 0 0 (by decide)) u62 62),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 22 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1100,(zp true [38,59] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1769,(R (zp true [28,59,61] [] 0 0 (by decide)) u62 62),Z1769,Z1769⟩,⟨bk113.1.2.2.1.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 42 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1278 u26 26),(R (zp true [7,47,61] [] 0 0 (by decide)) u62 62),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1988 70),(zp false [9,53] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2734,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,59] [16] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1439 u20 20) u26 26),(R (zp true [14,26,61] [] 0 0 (by decide)) u62 62),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2177,(zp false [3,9,39] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2986,(zp false [20,23,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 3 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z988 u87 87),(zp true [28,35] [16] 1 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,23,27] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 27 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1143,(R (zp true [7,11,61] [] 0 0 (by decide)) u62 62),Z1143,Z1143⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u62 62),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z492 78),(zb 51 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1341 90),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2043 u111 111),(zp false [18,29] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2785,(zp false [17,20,33] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z720 78),(zp true [11,59] [32] 0 1 (by decide)),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u84 Z1457 84),(zp true [14,38,59] [] 0 0 (by decide)),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [20,33,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1031 84),(zp true [31,38] [16] 1 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1627,(zp true [26,28,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zb 31 3 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1164,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z1874,(R (zp true [38,41,61] [] 0 0 (by decide)) u62 62),Z1874,Z1874⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 57 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1358 90),(zp true [11,35,38] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2072 u56 56),(zp false [23,33] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2878 120),(zp false [17,27,57] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [14,61] [32] 0 1 (by decide)) u62 62),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1494,(zp true [21,26,47] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3099 u128 128),(zp false [23,29,33] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 17 4 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,(zp true [35,59] [32] 0 1 (by decide)),Z1058,Z1058⟩,⟨(R Z1673 u128 128),(zp true [28,31,35] [] 0 0 (by decide)),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z380 70),(zb 37 1 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1224 u20 20) u56 56),(zp true [7,31,35] [] 0 0 (by decide)),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u84 Z2674 84),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,21] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1403,(zp true [14,21,35] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2093,(zp false [29,39] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z822,(zp true [21,41] [16] 1 0 (by decide)),Z822,Z822⟩,⟨Z1519,(R (zp true [21,31,61] [] 0 0 (by decide)) u62 62),Z1519,Z1519⟩,⟨bk45.1.2.2.2.2.1,(zp false [6,9,20] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3189,(zp false [27,30,39] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zl 61 1 [60,63,57,53,29] (by decide)) u128 128),(zp false [27,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,59] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(zp true [21,35,59] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z175 84),(zb 18 3 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1068,(zp true [37,38] [32] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,35,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(zp false [9,20,23] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z386,(zb 38 3 (by decide)),Z386,Z386⟩,⟨Z1241,(zp true [7,35,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z1955,(zp false [6,17] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z615,(zp true [7,28] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1410,(zp true [14,21,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [33,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2970 u26 26),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z936,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87),Z936,Z936⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 23 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1110,(R (zp true [41,61] [32] 0 1 (by decide)) u62 62),Z1110,Z1110⟩,⟨Z1778,(R (zp true [31,35,61] [] 0 0 (by decide)) u62 62),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [11,14,61] [] 0 0 (by decide)) u62 62),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2006,(R (zp false [15,27] [40] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R Z2759 u62 62),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z700 78),(zp true [11,14] [32] 0 1 (by decide)),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1444 84),(zp true [14,31,35] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2203,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨(R u90 Z2991 90),(zp false [20,27,51] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 7 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1020 84),(zp true [28,41] [32] 0 1 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1601,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1601,Z1601⟩,⟨Z2435,(zp false [6,23,54] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z308,(zb 28 0 (by decide)),Z308,Z308⟩,⟨Z1153,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1153,Z1153⟩,⟨Z1841,(zp true [35,41,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u90 Z501 90),(zb 53 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1347 90),(R (zp true [11,26,61] [] 0 0 (by decide)) u62 62),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2049,(zp false [20,27] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [17,20,57] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1468,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk107.1.2.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3052,(zp false [20,53,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1036 84),(zp true [31,47] [32] 0 1 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1636,(zp true [26,31,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.1.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zb 33 2 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1169,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87),Z1169,Z1169⟩,⟨Z1882,(R (zp true [47,59,61] [] 0 0 (by decide)) u62 62),Z1882,Z1882⟩,⟨(R u84 Z2663 84),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 2 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1366,(zp true [11,37,59] [] 0 0 (by decide)),Z1366,Z1366⟩,⟨(R u120 Z2081 120),(zp false [23,57] [40] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [17,29,53] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z809,(zp true [21,28] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1505,(zp true [21,28,38] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3104 u128 128),(zp false [23,29,57] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (zl 61 1 [63,57,53,45,29] (by decide)) u128 128),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u90 Z1550 90),(zp true [21,37,47] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2312 45),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z181 84),(zb 20 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1091 u87 87),(zp true [37,47] [32] 0 1 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z391 70),(zb 39 2 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u120 (R u84 Z1245 84) 120),(zp true [7,37,38] [] 0 0 (by decide)),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R Z1969 u6 6),(zp false [6,53] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [7,37] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1419,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [53,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2976 90),(zp false [20,23,27] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(zp true [26,38] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1574,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,20,27] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 24 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1126,(R (zp true [59,61] [16] 1 0 (by decide)) u62 62),Z1126,Z1126⟩,⟨Z1782,(zp true [31,38,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z463,(zb 47 3 (by decide)),Z463,Z463⟩,⟨(R u90 Z1334 90),(zp true [11,21,37] [] 0 0 (by decide)),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2021,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z2021,Z2021⟩,⟨(R u120 Z2764 120),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u78 Z709 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1449,(zp true [14,31,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1024 84),(zp true [28,59] [32] 0 1 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u127 Z1608 127),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2479,(zp false [6,24,54] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z318,(zb 29 2 (by decide)),Z318,Z318⟩,⟨Z1157,(zp true [7,21,37] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1853,(zp true [37,38,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2636,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2636,Z2636⟩⟩,⟨⟨Z512,(zb 53 4 (by decide)),Z512,Z512⟩,⟨(R u90 Z1351 90),(zp true [11,28,47] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2054,(zp false [20,51] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u127 (R u120 Z2821 120) 127),(zp false [17,23,39] [] 0 0 (by decide)),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z758,(zp true [14,35] [16] 1 0 (by decide)),Z758,Z758⟩,⟨Z1474,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1474,Z1474⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,20,51] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3059 64),(zp false [23,27,30] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 14 3 (by decide)),Z141,Z141⟩,⟨(R u84 Z1040 84),(R (zp true [31,61] [32] 0 1 (by decide)) u62 62),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1646 u16 16),(zp true [26,37,38] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z363,(zb 34 4 (by decide)),Z363,Z363⟩,⟨Z1201,(R (zp true [7,26,61] [] 0 0 (by decide)) u62 62),Z1201,Z1201⟩,⟨Z1887,(zp false [3,23] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z565,(m.conC 1 (by decide)),Z565,Z565⟩,⟨Z1388,(zp true [11,41,59] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u120 Z2085 120),(zp false [24,53] [40] 1 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [17,39,53] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u78 Z815 78),(zp true [21,31] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1510,(R (zp true [21,28,61] [] 0 0 (by decide)) u62 62),Z1510,Z1510⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [23,53,57] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z906 u20 20),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u78 Z1555 78),(R (zp true [21,38,61] [] 0 0 (by decide)) u62 62),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 22 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1096,(zp true [38,41] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z1755,(zp true [28,41,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z395 70),(zb 41 2 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1270,(zp true [7,38,59] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨(R u70 Z1982 70),(zp false [9,20] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,41] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2174,(zp false [3,6,29] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨Z2983,(zp false [20,23,39] [] 0 0 (by decide)),Z2983,Z2983⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z970 84),(R (zp true [26,61] [32] 0 1 (by decide)) u62 62),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1580,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87),Z1580,Z1580⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 26 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1135 70),(zp true [7,11,28] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1807,(zp true [31,41,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 48 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),(R (zp true [11,21,61] [] 0 0 (by decide)) u62 62),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2029,(zp false [17,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u120 Z2774 120),(zp false [17,20,27] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [11,38] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [14,37,38] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [20,29,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 9 3 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u84 Z1028 84),(zp true [31,35] [32] 0 1 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1619 u87 87),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2485 u111 111) u128 128),(zp false [6,27,54] [] 0 0 (by decide)),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z335,(zb 31 0 (by decide)),Z335,Z335⟩,⟨Z1161,(zp true [7,21,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1862,(R (zp true [37,47,61] [] 0 0 (by decide)) u62 62),Z1862,Z1862⟩,⟨(R (R Z2651 u20 20) u56 56),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 3 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1355 90),(zp true [11,31,41] [] 0 0 (by decide)),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2062,(zp false [23,24] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 Z2872 120),(zp false [17,27,39] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [14,47] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1488,(zp true [21,26,31] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [23,27,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z159,(zb 17 1 (by decide)),Z159,Z159⟩,⟨Z1051,(zp true [35,41] [32] 0 1 (by decide)),Z1051,Z1051⟩,⟨Z1659,(R (zp true [26,41,61] [] 0 0 (by decide)) u62 62),Z1659,Z1659⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zb 35 2 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1215,(zp true [7,28,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk45.1.1.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2671 120),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,11] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1397,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨Z2090,(zp false [27,53] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z819 78),(zp true [21,37] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1516,(zp true [21,31,41] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(zp false [27,29,53] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u84 Z922 84),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u78 Z1559 78),(R (zp true [21,47,61] [] 0 0 (by decide)) u62 62),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 23 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1102,(R (zp true [38,61] [16] 1 0 (by decide)) u62 62),Z1102,Z1102⟩,⟨Z1770,(zp true [31,35,38] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z429,(zb 42 3 (by decide)),Z429,Z429⟩,⟨(R Z1279 u26 26),(R (zp true [7,59,61] [] 0 0 (by decide)) u62 62),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1989 70),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2753,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2753,Z2753⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,59] [32] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u90 Z1440 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2178,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R u90 Z2987 90),(zp false [20,24,29] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 3 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1016 84),(zp true [28,35] [32] 0 1 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1589,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [6,23,29] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 27 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1149,(zp true [7,14,21] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.2,(zp true [35,37,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zb 51 2 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1342 90),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2044 u111 111),(zp false [18,33] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,(zp false [17,20,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z724,(R (zp true [11,61] [16] 1 0 (by decide)) u62 62),Z724,Z724⟩,⟨Z1458,(R (zp true [14,38,61] [] 0 0 (by decide)) u62 62),Z1458,Z1458⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1032 84),(zp true [31,38] [32] 0 1 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u64 Z1629 64),(R (zp true [26,28,61] [] 0 0 (by decide)) u62 62),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z348,(zb 31 4 (by decide)),Z348,Z348⟩,⟨Z1165,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z1875,(R (zp true [38,47,61] [] 0 0 (by decide)) u62 62),Z1875,Z1875⟩,⟨(R u120 Z2659 120),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 57 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1359 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2074 u56 56),(zp false [23,39] [40] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2879 120),(zp false [17,29,30] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1497,(zp true [21,26,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,27,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3100 u128 128),(zp false [23,29,39] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 17 5 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,(R (zp true [35,61] [16] 1 0 (by decide)) u62 62),Z1063,Z1063⟩,⟨(R Z1674 u128 128),(zp true [28,31,41] [] 0 0 (by decide)),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z381 70),(zb 37 2 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R (R Z1226 u20 20) u56 56),(zp true [7,31,37] [] 0 0 (by decide)),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2681,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z608,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),Z608,Z608⟩,⟨Z1404,(zp true [14,21,37] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u120 Z2094 120),(zp false [29,51] [40] 1 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z828,(zp true [21,41] [32] 0 1 (by decide)),Z828,Z828⟩,⟨Z1521,(zp true [21,35,37] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.2.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3191,(zp false [27,33,39] [] 0 0 (by decide)),Z3191,Z3191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128),(zp false [29,30,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [21,61] [16] 1 0 (by decide)) u62 62),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u90 Z1546 90),(R (zp true [21,35,61] [] 0 0 (by decide)) u62 62),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z176,(zb 18 4 (by decide)),Z176,Z176⟩,⟨Z1077,(zp true [37,38] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [28,35,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z387,(zb 38 4 (by decide)),Z387,Z387⟩,⟨(R u120 Z1242 120),(zp true [7,35,47] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1964,(zp false [6,20] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z616,(zp true [7,31] [16] 1 0 (by decide)),Z616,Z616⟩,⟨Z1411,(R (zp true [14,21,61] [] 0 0 (by decide)) u62 62),Z1411,Z1411⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [33,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z954,(zp true [26,28] [32] 0 1 (by decide)),Z954,Z954⟩,⟨(R u78 Z1565 78),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨bk45.2.2.1.1.1,(zp false [6,18,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1113,(zp true [47,59] [32] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z1779,(zp true [31,37,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 47 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1287 90),(zp true [11,21,26] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2017,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,21] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,(zp true [14,31,37] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨Z2204,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R u90 Z2992 90),(zp false [20,27,53] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 7 2 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1021 84),(zp true [28,47] [16] 1 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 Z1602 127),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u64 Z2449 64),(zp false [6,23,57] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z309,(zb 28 1 (by decide)),Z309,Z309⟩,⟨Z1154,(zp true [7,21,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1847,(R (zp true [35,41,61] [] 0 0 (by decide)) u62 62),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 53 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1348 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2050,(zp false [20,29] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2816 120),(zp false [17,23,27] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z750,(zp true [14,28] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1471,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3054,(zp false [20,53,57] [] 0 0 (by decide)),Z3054,Z3054⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u84 Z1037 84),(zp true [31,59] [16] 1 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u64 Z1638 64),(R (zp true [26,31,61] [] 0 0 (by decide)) u62 62),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z353,(zb 33 3 (by decide)),Z353,Z353⟩,⟨Z1171,(zp true [7,26,31] [] 0 0 (by decide)),Z1171,Z1171⟩,⟨Z1884,(zp false [20] [40,46] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 59 2 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1383,(R (zp true [11,37,61] [] 0 0 (by decide)) u62 62),Z1383,Z1383⟩,⟨Z2082,(zp false [24,29] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨(R u120 Z2889 120),(zp false [17,29,54] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z810,(zp true [21,31] [16] 0 0 (by decide)),Z810,Z810⟩,⟨Z1506,(zp true [21,28,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3105,(zp false [23,30,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (zu 62 1 [60,58,30] (by decide)) 127),(zp false [29,33,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z883,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z883,Z883⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (zp true [21,37,61] [] 0 0 (by decide)) u62 62),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 20 2 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1093,(zp true [37,59] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1731,(R (zp true [28,37,61] [] 0 0 (by decide)) u62 62),Z1731,Z1731⟩,⟨bk49.1.2.2.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z392 70),(zb 39 4 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u120 (R u84 Z1246 84) 120),(zp true [7,37,59] [] 0 0 (by decide)),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u70 Z1973 70),(zp false [6,54] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1420,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [54,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2978,(zp false [20,23,29] [] 0 0 (by decide)),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,(m.conC 4 (by decide)),Z35,Z35⟩,⟨(R Z959 u20 20),(zp true [26,47] [32] 0 1 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1575,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk109.2.2.1.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 24 4 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1127 70),(R (zp true [59,61] [32] 0 1 (by decide)) u62 62),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1784,(zp true [31,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2575,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 47 4 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1335 90),(zp true [11,21,41] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2022,(zp false [17,20] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2771 120),(zp false [17,18,20] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [11,31] [32] 0 1 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (zp true [14,31,61] [] 0 0 (by decide)) u62 62),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zb 8 0 (by decide)),Z88,Z88⟩,⟨(R u84 Z1025 84),(R (zp true [28,61] [16] 1 0 (by decide)) u62 62),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u127 Z1611 127),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2482 u111 111) u128 128),(zp false [6,27,29] [] 0 0 (by decide)),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z320,(zb 29 3 (by decide)),Z320,Z320⟩,⟨Z1158,(zp true [7,21,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1856,(zp true [37,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2642,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 53 5 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1352 90),(zp true [11,28,59] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2056,(zp false [20,53] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2867 120),(zp false [17,23,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z764,(zp true [14,35] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1475,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1475,Z1475⟩,⟨Z2242,(zp false [3,20,53] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3063 64),(zp false [23,27,33] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z146,(zb 14 4 (by decide)),Z146,Z146⟩,⟨(R u84 Z1041 84),(zp true [35,37] [32] 0 1 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1653,(R (zp true [26,37,61] [] 0 0 (by decide)) u62 62),Z1653,Z1653⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z372,(zb 34 5 (by decide)),Z372,Z372⟩,⟨Z1203,(zp true [7,28,31] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1888,(zp false [3,24] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2668,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z567,(m.conC 7 (by decide)),Z567,Z567⟩,⟨Z1391,(R (zp true [11,41,61] [] 0 0 (by decide)) u62 62),Z1391,Z1391⟩,⟨Z2086,(zp false [27,29] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2893,(zp false [17,51,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z816 78),(zp true [21,35] [16] 1 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1513,(zp true [21,31,35] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [27,29,33] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R (R Z907 u20 20) u26 26),(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u90 Z1556 90),(zp true [21,41,47] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z189,(zb 22 1 (by decide)),Z189,Z189⟩,⟨Z1097,(zp true [38,41] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨Z1756,(R (zp true [28,41,61] [] 0 0 (by decide)) u62 62),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z404,(zb 41 3 (by decide)),Z404,Z404⟩,⟨(R Z1275 u26 26),(R (zp true [7,38,61] [] 0 0 (by decide)) u62 62),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1985 70),(zp false [9,23] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,41] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [14,26,31] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2175,(zp false [3,6,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2984,(zp false [20,23,51] [] 0 0 (by decide)),Z2984,Z2984⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z971 84),(zp true [28,31] [16] 1 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1583,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,20,54] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 26 2 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1137 70),(zp true [7,11,37] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u62 62),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zb 48 3 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1339 90),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2032,(zp false [18,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2775 120),(zp false [17,20,29] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,41] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (zp true [14,37,61] [] 0 0 (by decide)) u62 62),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2225 43),(zp false [3,17,20] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1029 84),(zp true [31,37] [16] 1 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1625,(zp true [26,28,31] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R (R Z2486 u111 111) u128 128),(zp false [6,29,30] [] 0 0 (by decide)),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z341,(zb 31 1 (by decide)),Z341,Z341⟩,⟨Z1162,(R (zp true [7,21,61] [] 0 0 (by decide)) u62 62),Z1162,Z1162⟩,⟨Z1863,(R (zp true [37,59,61] [] 0 0 (by decide)) u62 62),Z1863,Z1863⟩,⟨(R Z2652 u20 20),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 54 5 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u90 Z1356 90),(zp true [11,31,59] [] 0 0 (by decide)),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2064,(zp false [23,27] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R u120 Z2873 120),(zp false [17,27,51] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [14,59] [32] 0 1 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1490,(zp true [21,26,35] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3076,(zp false [23,27,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 17 2 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1056,(zp true [35,47] [16] 1 0 (by decide)),Z1056,Z1056⟩,⟨Z1668,(R (zp true [26,47,61] [] 0 0 (by decide)) u62 62),Z1668,Z1668⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 35 3 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u20 20),(zp true [7,28,59] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨bk109.1.1.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,14] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1398,(zp true [14,21,26] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u120 Z2091 120),(zp false [27,54] [40] 1 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z820,(zp true [21,38] [16] 1 0 (by decide)),Z820,Z820⟩,⟨Z1517,(zp true [21,31,47] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk107.2.2.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [27,29,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u90 (R u84 Z923 84) 90),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u78 Z1561 78),(R (zp true [21,59,61] [] 0 0 (by decide)) u62 62),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk109.1.2.1.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 23 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1104,(R (zp true [38,61] [32] 0 1 (by decide)) u62 62),Z1104,Z1104⟩,⟨Z1771,(zp true [31,35,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 42 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1281 90),(zp true [11,14,21] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1990,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2195,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2195,Z2195⟩,⟨(R u90 Z2988 90),(zp false [20,27,29] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 3 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1017 84),(zp true [28,37] [32] 0 1 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1594 u63 63),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,23,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 27 2 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1150,(zp true [7,14,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u62 62),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 51 3 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1344 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2046 u111 111),(zp false [18,51] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2808 u56 56) u63 63),(zp false [17,20,51] [] 0 0 (by decide)),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,61] [32] 0 1 (by decide)) u62 62),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1459 84),(R (zp true [14,41,61] [] 0 0 (by decide)) u62 62),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [20,39,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z1033 84),(zp true [31,41] [16] 1 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1630,(zp true [26,31,35] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z349 u87 87),(m.conC 11 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1166,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z1876,(R (zp true [38,59,61] [] 0 0 (by decide)) u62 62),Z1876,Z1876⟩,⟨(R u120 Z2660 120),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 57 3 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(zp true [11,35,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2075 u56 56),(zp false [23,51] [40] 1 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2882 120),(zp false [17,29,33] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1498,(R (zp true [21,26,61] [] 0 0 (by decide)) u62 62),Z1498,Z1498⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3101 u128 128),(zp false [23,29,51] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 18 0 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1064,(R (zp true [35,61] [32] 0 1 (by decide)) u62 62),Z1064,Z1064⟩,⟨(R Z1675 u128 128),(zp true [28,31,59] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z382 70),(zb 37 3 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R Z1227 u20 20) u56 56),(zp true [7,31,38] [] 0 0 (by decide)),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1939,(zp false [3,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z612,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z612,Z612⟩,⟨Z1407,(zp true [14,21,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u120 Z2095 120),(zp false [29,53] [40] 1 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2942,(zp false [18,27,29] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [21,35,38] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3201,(zp false [27,39,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(R (zl 61 1 [60,63,53,45,29] (by decide)) u128 128),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [21,61] [32] 0 1 (by decide)) u62 62),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1547,(zp true [21,37,38] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 18 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1089 u87 87),(zp true [37,41] [16] 1 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z388,(zb 38 5 (by decide)),Z388,Z388⟩,⟨(R u120 Z1243 120),(zp true [7,35,59] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z1965 u6 6),(zp false [6,23] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z617,(zp true [7,31] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1412,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1412,Z1412⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [33,57] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [18,29,53] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z956,(zp true [26,31] [16] 1 0 (by decide)),Z956,Z956⟩,⟨Z1572,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk45.2.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1119 u6 6),(R (zp true [47,61] [16] 1 0 (by decide)) u62 62),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1780,(zp true [31,37,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z455,(zb 47 1 (by decide)),Z455,Z455⟩,⟨(R u90 Z1290 90),(zp true [11,21,28] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2018,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨(R u120 Z2762 120),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u84 Z1447 84),(zp true [14,31,38] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2206,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨Z2993,(zp false [20,27,57] [] 0 0 (by decide)),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 7 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1022 84),(zp true [28,47] [32] 0 1 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1604,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1604,Z1604⟩,⟨(R Z2457 u16 16),(zp false [6,24,29] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z310,(zb 29 0 (by decide)),Z310,Z310⟩,⟨Z1155,(zp true [7,21,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1849,(R (zp true [35,47,61] [] 0 0 (by decide)) u62 62),Z1849,Z1849⟩,⟨Z2626,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z503 78),(zb 53 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1349 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2051,(zp false [20,33] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R u127 (R u120 Z2818 120) 127),(zp false [17,23,29] [] 0 0 (by decide)),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z753,(zp true [14,31] [16] 1 0 (by decide)),Z753,Z753⟩,⟨Z1472,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1472,Z1472⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3056,(zp false [23,24,29] [] 0 0 (by decide)),Z3056,Z3056⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u84 Z1038 84),(zp true [31,59] [32] 0 1 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u64 Z1640 64),(zp true [26,35,47] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z359,(zb 33 4 (by decide)),Z359,Z359⟩,⟨Z1172,(zp true [7,26,37] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1885,(zp false [3,18] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2665 120),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 8 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1385,(zp true [11,38,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u120 Z2083 120),(zp false [24,33] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [17,29,57] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z813,(zp true [21,31] [16] 1 0 (by decide)),Z813,Z813⟩,⟨Z1507,(zp true [21,28,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(zp false [23,51,53] [] 0 0 (by decide)),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u127 (zu 62 1 [60,54,30] (by decide)) 127),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R (R Z904 u20 20) u26 26),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u90 Z1552 90),(zp true [21,38,41] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z185,(zb 20 5 (by decide)),Z185,Z185⟩,⟨(R Z1094 u87 87),(R (zp true [37,61] [16] 1 0 (by decide)) u62 62),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1742,(zp true [28,38,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 Z393 70),(zb 41 0 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u120 Z1247 120),(R (zp true [7,37,61] [] 0 0 (by decide)) u62 62),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u70 Z1976 70),(zp false [6,57] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,38] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1423,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1423,Z1423⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2979 90),(zp false [20,23,30] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 0 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z960 u20 20),(zp true [26,59] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1577,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,20,33] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 24 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1131 70),(zp true [7,11,21] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z483 u26 26),(m.conC 10 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1336 90),(zp true [11,21,47] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2025,(zp false [17,23] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u120 Z2772 120),(zp false [17,18,29] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u90 Z1451 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1026 84),(R (zp true [28,61] [32] 0 1 (by decide)) u62 62),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u127 Z1614 127),(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2483 u111 111),(zp false [6,27,30] [] 0 0 (by decide)),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z328,(zb 30 0 (by decide)),Z328,Z328⟩,⟨Z1159,(zp true [7,21,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1858,(R (zp true [37,38,61] [] 0 0 (by decide)) u62 62),Z1858,Z1858⟩,⟨(R Z2649 u56 56),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 54 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [11,28,61] [] 0 0 (by decide)) u62 62),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2058,(zp false [20,54] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 Z2869 120),(zp false [17,23,53] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z767,(zp true [14,37] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1477,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3065 64),(zp false [23,27,51] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z148,(zb 14 5 (by decide)),Z148,Z148⟩,⟨Z1044,(zp true [35,38] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1656,(zp true [26,38,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zb 35 0 (by decide)),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1204,(zp true [7,28,37] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1889,(zp false [3,27] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u84 Z2669 84),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z579,(m.conC 6 (by decide)),Z579,Z579⟩,⟨Z1392,(R (zp true [11,47,61] [] 0 0 (by decide)) u62 62),Z1392,Z1392⟩,⟨(R u120 Z2087 120),(zp false [27,33] [40] 1 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk49.2.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z817 78),(zp true [21,35] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1514,(zp true [21,31,37] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [27,29,39] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z908 u26 26),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp true [21,41,59] [] 0 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 22 3 (by decide)),Z194,Z194⟩,⟨Z1099,(zp true [38,47] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1768,(R (zp true [28,47,61] [] 0 0 (by decide)) u62 62),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z406,(zb 42 0 (by decide)),Z406,Z406⟩,⟨(R Z1276 u26 26),(R (zp true [7,41,61] [] 0 0 (by decide)) u62 62),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1987 70),(zp false [9,29] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2731,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1437 u20 20) u26 26),(zp true [14,26,47] [] 0 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2176,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u90 Z2985 90),(zp false [20,23,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z972 84),(zp true [28,31] [32] 0 1 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1584,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1584,Z1584⟩,⟨bk109.2.1.2.1.2,(zp false [6,20,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 26 4 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1140 70),(zp true [7,11,59] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [31,47,61] [] 0 0 (by decide)) u62 62),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 51 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1340 90),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2038,(zp false [18,23] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2776 120),(zp false [17,20,30] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u90 Z1455 90),(zp true [14,38,47] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 9 5 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u84 Z1030 84),(zp true [31,37] [32] 0 1 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1626,(zp true [26,28,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z344,(zb 31 2 (by decide)),Z344,Z344⟩,⟨Z1163,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z1163,Z1163⟩,⟨Z1870,(zp true [38,41,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2653 u20 20) u56 56),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 9 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1357 90),(R (zp true [11,31,61] [] 0 0 (by decide)) u62 62),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2067,(zp false [23,29] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2876 120),(zp false [17,27,53] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [14,61] [16] 1 0 (by decide)) u62 62),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1493,(zp true [21,26,38] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3092,(zp false [23,29,30] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 17 3 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1057,(zp true [35,47] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1672,(R (zp true [26,59,61] [] 0 0 (by decide)) u62 62),Z1672,Z1672⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zb 37 0 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (zp true [7,28,61] [] 0 0 (by decide)) u62 62),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨bk109.1.1.2.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,21] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1400,(zp true [14,21,31] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u120 Z2092 120),(zp false [29,33] [40] 1 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z821,(zp true [21,38] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1518,(zp true [21,31,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨Z2294,(zp false [3,51,53] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨bk109.2.2.1.2.1,(zp false [27,29,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u90 (R u84 Z924 84) 90),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk109.2.1.2.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 23 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1106,(zp true [41,59] [32] 0 1 (by decide)),Z1106,Z1106⟩,⟨Z1772,(zp true [31,35,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 44 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1283 90),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1996,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,61] [16] 1 0 (by decide)) u62 62),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 Z1442 90),(zp true [14,28,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2201,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨Z2989,(zp false [20,27,33] [] 0 0 (by decide)),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 3 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1018 84),(zp true [28,38] [16] 1 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1598 u63 63),(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u70 Z296 70),(zb 27 3 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1151,(zp true [7,14,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1833,(zp true [35,38,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zb 51 4 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1345 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z2047 u111 111),(zp false [20,23] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [14,21] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1466,(R (zp true [14,47,61] [] 0 0 (by decide)) u62 62),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [20,51,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [31,41] [32] 0 1 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u64 Z1632 64),(zp true [26,31,38] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zb 33 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1167,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z1879,(R (zp true [41,47,61] [] 0 0 (by decide)) u62 62),Z1879,Z1879⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 57 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1362,(R (zp true [11,35,61] [] 0 0 (by decide)) u62 62),Z1362,Z1362⟩,⟨Z2076,(zp false [23,53] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨(R u120 Z2885 120),(zp false [17,29,39] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u78 Z806 78),(zp true [21,26] [16] 1 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1503,(zp true [21,28,31] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3102,(zp false [23,29,53] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 18 1 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1065,(zp true [37,38] [16] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R Z1676 u128 128),(R (zp true [28,31,61] [] 0 0 (by decide)) u62 62),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u70 Z383 70),(zb 38 0 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u84 Z1238 84),(zp true [7,31,59] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1943,(zp false [6,9] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z613,(zp true [7,26] [16] 1 0 (by decide)),Z613,Z613⟩,⟨Z1408,(zp true [14,21,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2097,(zp false [29,54] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨Z2946,(zp false [18,29,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [21,35,41] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3203,(zp false [27,39,57] [] 0 0 (by decide)),Z3203,Z3203⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
