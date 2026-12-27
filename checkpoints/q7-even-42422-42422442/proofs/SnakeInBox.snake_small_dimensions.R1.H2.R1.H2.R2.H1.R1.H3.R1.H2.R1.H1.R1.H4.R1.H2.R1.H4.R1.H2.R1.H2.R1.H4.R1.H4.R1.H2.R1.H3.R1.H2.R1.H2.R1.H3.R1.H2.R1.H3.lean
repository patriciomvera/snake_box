import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s40235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826438094895) (lf 8559928836122088685576) (lf 57349)) (node (lf 10268876937) (lf 3473751) (lf 8781505954281794551846) (lf 10268876937)) (node (lf 12685058213) (lf 927825091356753944) (lf 12685058213) (lf 12685058213)) (node (lf 100949364644900102929465358) (lf 116559910174766) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 40133315338247) (lf 8523833451) (lf 6494001588452941152268) (lf 40133315338247)) (node (lf 417827) (lf 1008913528579162128) (lf 417827) (lf 417827)) (node (lf 9224227824150619963546) (lf 918821190502694940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 680007) (lf 9371864826031473524794) (lf 680007) (lf 680007))) (node (node (lf 43433863667727) (lf 3195149) (lf 6493992585651732906004) (lf 43433863667727)) (node (lf 12684976293) (lf 954870335466537012) (lf 12684976293) (lf 12684976293)) (node (lf 140200551768223) (lf 954876376337989660) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321693) (lf 116009215311886) (lf 6510321693) (lf 6510321693))) (node (node (lf 7674638256168252850312) (lf 3326257) (lf 846774597218435122) (lf 7674638256168252850312)) (node (lf 131403384938639) (lf 9371630615761105649680) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 1008901980485435432) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1098994318561935396) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1335431) (lf 9372022478413690945710) (lf 6567788562548890320904) (lf 1335431)) (node (lf 12550627475) (lf 3228003) (lf 7674692308155511570480) (lf 12550627475)) (node (lf 12282388647) (lf 1143997876691861528) (lf 12282388647) (lf 12282388647)) (node (lf 53331750412365) (lf 7527136372163099492404) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 110510650499205) (lf 16443613373) (lf 9002947933666353479692) (lf 110510650499205)) (node (lf 1368103) (lf 13087473688) (lf 1368103) (lf 1368103)) (node (lf 12685107381) (lf 139646432772124) (lf 12685107381) (lf 12685107381)) (node (lf 1630359) (lf 116561118134336) (lf 1630359) (lf 1630359))) (node (node (lf 113810124955783) (lf 3227925) (lf 8560081965106489327636) (lf 113810124955783)) (node (lf 846773498378748044) (lf 864793393975787578) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12953575585) (lf 6715398556030482104350) (lf 12953575585) (lf 12953575585)) (node (lf 2089183) (lf 950352989795991572) (lf 2089183) (lf 2089183))) (node (node (lf 29139004497941) (lf 3359035) (lf 1062963872007028816) (lf 29139004497941)) (node (lf 1369129474381430800) (lf 86871082516496) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8560262138234951729288) (lf 12214255656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 950362886877184042) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 4630683653) (lf 16443662517) (lf 7674647250169005228040) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 3482023) (lf 8781505966376422457404) (lf 86441664369572064459407374)) (node (lf 1581239) (lf 7084369463003828371480) (lf 1581239) (lf 1581239)) (node (lf 123709085556937) (lf 7084387493895012302902) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 10403029131) (lf 140204310388927) (lf 8560036925811680657422) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 1597468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148527) (lf 954862082686615580) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272217) (lf 123159127523406) (lf 15101272217) (lf 15101272217))) (node (node (lf 26939175837705) (lf 3440927) (lf 747687708834709540) (lf 26939175837705)) (node (lf 61026184060943) (lf 1008911876090232867) (lf 61026184060943) (lf 61026184060943)) (node (lf 97926681079912863791333380) (lf 7527091324072197799966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 122606956314666) (lf 942183) (lf 942183))) (node (node (lf 954862087049461892) (lf 3547567) (lf 6936777502612443775012) (lf 954862087049461892)) (node (lf 102816619602099) (lf 9371756716550672252944) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132458639373) (lf 1008922871206674472) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542600) (lf 1098994319501459506) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1543626759) (lf 2023655) (lf 9002947931467330224136) (lf 1543626759)) (node (lf 106113677910161) (lf 3506559) (lf 106113677910161) (lf 106113677910161)) (node (lf 94905178124558541550665770) (lf 109961363914776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981))) (node (node (lf 9887797112474236461060) (lf 3227907) (lf 7674701296663068655630) (lf 9887797112474236461060)) (node (lf 10994520702000933650442) (lf 1335336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 140200686117051) (lf 1008908577555300380) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 846751502306869256) (lf 1810635) (lf 1810635))) (node (node (lf 114909770817679) (lf 3424553) (lf 936839992696242214) (lf 114909770817679)) (node (lf 97318524510351) (lf 1144026468625399884) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302198343) (lf 9371810767442782191646) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 134154579869812) (lf 1925315) (lf 1925315))) (node (node (lf 10671546503) (lf 3359055) (lf 7010555472807673069606) (lf 10671546503)) (node (lf 29140480991253) (lf 109960827043856) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 9371765740242601426990) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 950373883335802942) (lf 15772246187) (lf 15772246187))))) (node (node (node (node (lf 90119) (lf 13503584176538181550126) (lf 7674512142180183867400) (lf 90119)) (node (lf 14563942553) (lf 3440987) (lf 8781451913285289263146) (lf 14563942553)) (node (lf 16443154597) (lf 1143997876691763224) (lf 16443154597) (lf 16443154597)) (node (lf 131405666967695) (lf 7084369478396991160372) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 40134926016521) (lf 2056435) (lf 6936768482219049484300) (lf 40134926016521)) (node (lf 1466531) (lf 107212584484888) (lf 1466531) (lf 1466531)) (node (lf 35738222026805) (lf 10603446300) (lf 35738222026805) (lf 35738222026805)) (node (lf 974871) (lf 9371900854828492554298) (lf 974871) (lf 974871))) (node (node (lf 87420906365067) (lf 3326221) (lf 7674584206371291693076) (lf 87420906365067)) (node (lf 15906349227) (lf 12080144436) (lf 15906349227) (lf 15906349227)) (node (lf 9371810785588751483038) (lf 15033171996) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305045) (lf 950357387439915022) (lf 15101305045) (lf 15101305045))) (node (node (lf 1812111379) (lf 3277107) (lf 855787294031331388) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 810727101253779472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 837768490630152232) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 950362886608748582) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 1597579) (lf 16443662515) (lf 8560036922513145774088) (lf 1597579)) (node (lf 51129237020685) (lf 3342697) (lf 9002857881465015205936) (lf 51129237020685)) (node (lf 12819292311) (lf 8264925054926368129048) (lf 12819292311) (lf 12819292311)) (node (lf 53331750412305) (lf 105565196386356) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 900799099506311300) (lf 137455329968316) (lf 6936642382528994508814) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 107214463729692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548469) (lf 864786790262095900) (lf 1548469) (lf 1548469)) (node (lf 6510288981) (lf 113263120072776) (lf 6510288981) (lf 6510288981))) (node (node (lf 7600770206283894702214) (lf 3408153) (lf 6936777493816350752788) (lf 7600770206283894702214)) (node (lf 1062952877562298508) (lf 954870335869190202) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12953460897) (lf 8264925058224903012382) (lf 12953460897) (lf 12953460897)) (node (lf 123709890896033) (lf 1004406080929234964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 83417800140907063963435012) (lf 3178813) (lf 6567788577942053109796) (lf 83417800140907063963435012)) (node (lf 11879702673) (lf 864770297587630096) (lf 11879702673) (lf 11879702673)) (node (lf 5302231115) (lf 12482723880) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1044951123436044330) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 11074084997) (lf 2007253) (lf 7674692286165279014920) (lf 11074084997)) (node (lf 105014166282391) (lf 3309941) (lf 8707746011679214305340) (lf 105014166282391)) (node (lf 1482905) (lf 100065759117336) (lf 1482905) (lf 1482905)) (node (lf 1008921229322191048) (lf 9371783759039157452854) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 11476787339) (lf 1148553160883421374) (lf 8781415869095107444750) (lf 11476787339)) (node (lf 26940786663433) (lf 819744752982736926) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 837769590141796380) (lf 69823216705583) (lf 69823216705583)) (node (lf 761939) (lf 139652204838996) (lf 761939) (lf 761939))) (node (node (lf 10035389073414974177288) (lf 3178789) (lf 846766900637040676) (lf 10035389073414974177288)) (node (lf 34637770743823) (lf 12886237248) (lf 34637770743823) (lf 34637770743823)) (node (lf 125907840344261) (lf 7084387480700872769566) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 122607493185586) (lf 942147) (lf 942147))) (node (node (lf 2080579607) (lf 3260741) (lf 7231970443788607258660) (lf 2080579607)) (node (lf 102816619585683) (lf 100065222246416) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827885064449117683724) (lf 17046683688) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8255299691) (lf 1004410481660166204) (lf 8255299691) (lf 8255299691)))) (node (node (node (lf 9597689991) (lf 17114783975) (lf 7674485122781442850828) (lf 9597689991)) (node (lf 123705863905425) (lf 3277185) (lf 123705863905425) (lf 123705863905425)) (node (lf 105016045559987) (lf 9371864807339775852568) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632852) (lf 123157516910646) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 112709673787525) (lf 3318163) (lf 738678309751390228) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 878301994572759086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691307167) (lf 918839882200645660) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056415) (lf 936823494854443016) (lf 2056415) (lf 2056415))) (node (node (lf 114908697043081) (lf 3244331) (lf 801734202898137130) (lf 114908697043081)) (node (lf 131403519221927) (lf 14228676692) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490512007) (lf 9371864810638310735902) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 950352990869733412) (lf 1876069) (lf 1876069))) (node (node (lf 1253401) (lf 3490127) (lf 7674647266661679644710) (lf 1253401)) (node (lf 64325524299813) (lf 116557896908816) (lf 64325524299813) (lf 64325524299813)) (node (lf 8707854109071898132620) (lf 102266258800686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860933196) (lf 1044951125180874820) (lf 1639370194860933196) (lf 1639370194860933196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140203773452463) (lf 846764700003172360) (lf 77978150488493595035746308)) (node (lf 2080612379) (lf 3375457) (lf 8707709972986590625834) (lf 2080612379)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 131405532684431) (lf 9371765743541136310324) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 79791760605864921497911300) (lf 17114816747) (lf 9002803818478277361676) (lf 79791760605864921497911300)) (node (lf 10773348927599102173218) (lf 878300893584719896) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11658630518499585720348) (lf 100059182333980) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 2023641) (lf 7822320312737077985344) (lf 2023641) (lf 2023641))) (node (node (lf 96216999387271) (lf 3375377) (lf 6936723450620822208532) (lf 96216999387271)) (node (lf 15906250917) (lf 1008906383028650038) (lf 15906250917) (lf 15906250917)) (node (lf 35738356260913) (lf 810734797835272222) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 1044951121556996110) (lf 1810645) (lf 1810645))) (node (node (lf 10134659219) (lf 3424565) (lf 1062952876890751036) (lf 10134659219)) (node (lf 1450033) (lf 927820693310242832) (lf 1450033) (lf 1450033)) (node (lf 128106595131529) (lf 927840484519739432) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 950373881725190182) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1089541) (lf 2007157) (lf 7010528434717234380808) (lf 1089541)) (node (lf 10478164998020038606860) (lf 3260781) (lf 9003074054247129382960) (lf 10478164998020038606860)) (node (lf 100617327796375) (lf 7084360455804573614104) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750363153) (lf 112162266251316) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1138699) (lf 134156258083004) (lf 846764700405825550) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 107215269134364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244511) (lf 11677319196) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288921) (lf 139651399532616) (lf 6510288921) (lf 6510288921))) (node (node (lf 7600842271574514024582) (lf 3375389) (lf 7231970434992514236436) (lf 7600842271574514024582)) (node (lf 34637904994347) (lf 12482797626) (lf 34637904994347) (lf 34637904994347)) (node (lf 1614019) (lf 7084360459103108497438) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 1062965520469164052) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 117110136283283) (lf 3309885) (lf 6936741473815424745508) (lf 117110136283283)) (node (lf 1466419) (lf 9664004112) (lf 1466419) (lf 1466419)) (node (lf 13893197963) (lf 927847081589604392) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 950362887279837232) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 13221601413) (lf 16443547861) (lf 9002857859474782650376) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 3187075) (lf 8707908141265799938108) (lf 8191075032088930599054)) (node (lf 34638710399027) (lf 102264782405656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008921229187940496) (lf 7822284278442500816950) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 7453250302387237781643) (lf 25770836032) (lf 8781442890692871716878) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 918841536971112478) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 1008906378532012060) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 950340894362599432) (lf 680011) (lf 680011))) (node (node (lf 79724190736521) (lf 3309861) (lf 1071946882005975076) (lf 79724190736521)) (node (lf 61027123585063) (lf 954873083104755784) (lf 61027123585063) (lf 61027123585063)) (node (lf 125908377247941) (lf 102265185058846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 122608298491966) (lf 1925349) (lf 1925349))) (node (node (lf 2080563207) (lf 3408201) (lf 8781496945983028166692) (lf 2080563207)) (node (lf 8929061901273753084066) (lf 102264245534736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306155323595) (lf 7822230230848925761582) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1044957721713770556) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10134610055) (lf 2023669) (lf 6936642381429482881036) (lf 10134610055)) (node (lf 1008894837821472912) (lf 107212047613968) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276699) (lf 116558433779736) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002018649834406084) (lf 7527136375461634375738) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1171471) (lf 3547567) (lf 801728704534691860) (lf 1171471)) (node (lf 12550758539) (lf 918841538044854318) (lf 12550758539) (lf 12550758539)) (node (lf 105015911309471) (lf 12885426204) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 1044951121154342920) (lf 1728667) (lf 1728667))) (node (node (lf 97317584773257) (lf 3359023) (lf 1071950180540858410) (lf 97317584773257)) (node (lf 105015105904807) (lf 15033172035) (lf 105015105904807) (lf 105015105904807)) (node (lf 1646665) (lf 116558836432926) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 950362886474530852) (lf 7852630117) (lf 7852630117))) (node (node (lf 1261056275853262856) (lf 3375445) (lf 7231970444888118886438) (lf 1261056275853262856)) (node (lf 11363716799950764785684) (lf 711652306021744664) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 44535523139655) (lf 7822284274044454305838) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726093) (lf 6493884492663606050824) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 1335429) (lf 1144045712696983726) (lf 6936714436824497684488) (lf 1335429)) (node (lf 3959676955) (lf 3490145) (lf 8707664940288851722288) (lf 3959676955)) (node (lf 11437512784544503578662) (lf 864774695634141208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8781650092566125265038) (lf 8264979113515059462196) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 84122371432583) (lf 16846332141) (lf 8560136003903971360780) (lf 84122371432583)) (node (lf 12148056197) (lf 918841536568459288) (lf 12148056197) (lf 12148056197)) (node (lf 1423172670715232284) (lf 113254932480028) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1728663) (lf 112163071557696) (lf 1728663) (lf 1728663))) (node (node (lf 113811198713999) (lf 3490065) (lf 6567833605142233874452) (lf 113811198713999)) (node (lf 12684927117) (lf 12214362166) (lf 12684927117) (lf 12684927117)) (node (lf 1441187619047702576) (lf 927828389891735582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 116009215361044) (lf 1040479) (lf 1040479))) (node (node (lf 12013756563) (lf 3424567) (lf 1071961175657136190) (lf 12013756563)) (node (lf 35737416572945) (lf 6641539514444890226704) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107668906121) (lf 1144013269854748712) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1071972720931880998) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 1409392645) (lf 13724904574675183108148) (lf 7010555456314998652936) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 3211631) (lf 7231979464182001549372) (lf 10551960965571011592206)) (node (lf 12953510069) (lf 7822230218754297856024) (lf 12953510069) (lf 12953510069)) (node (lf 114912858316945) (lf 116560312827956) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 1812062219) (lf 8523800639) (lf 6936714440123032567822) (lf 1812062219)) (node (lf 819750800901554310) (lf 116559171977244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823350956087) (lf 864790088797028380) (lf 69823350956087) (lf 69823350956087)) (node (lf 1777877) (lf 9371954907919625748556) (lf 1777877) (lf 1777877))) (node (node (lf 44531361898509) (lf 3490077) (lf 7231979442191768993812) (lf 44531361898509)) (node (lf 26941189316623) (lf 918839888039215168) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734412161093) (lf 98966650126366) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 122606553661476) (lf 876645) (lf 876645))) (node (node (lf 810731505810817156) (lf 3408193) (lf 7674638258362913259556) (lf 810731505810817156)) (node (lf 92484965266054652776169490) (lf 8264925050528321617936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 42336231399437) (lf 13422362664) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059530792) (lf 950363986925699122) (lf 1621353597059530792) (lf 1621353597059530792)))) (node (node (node (lf 7231862348606289805445) (lf 8523800631) (lf 7674728314962298044424) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 3383707) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576115755) (lf 7822284261949826400280) (lf 34638576115755) (lf 34638576115755)) (node (lf 1745107) (lf 109963377180726) (lf 1745107) (lf 1745107))) (node (node (lf 42333143965709) (lf 3162371) (lf 8560136005003482988558) (lf 42333143965709)) (node (lf 10920940892388331929608) (lf 13087522846) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 96114251527134608588390430) (lf 900822184887795740) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1007643) (lf 950350789967396872) (lf 1007643) (lf 1007643))) (node (node (lf 88520417992841) (lf 3227943) (lf 801732003874881574) (lf 88520417992841)) (node (lf 91277957943850287122137102) (lf 954875284275494988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412634141899923931268) (lf 7600923336363444011038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 129756533358700) (lf 1925351) (lf 1925351))) (node (node (lf 10268893319) (lf 3375437) (lf 6494019617145101828134) (lf 10268893319)) (node (lf 1482805) (lf 7600923328666862616592) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 6863008546213539004462) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 1071979319478042684) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13356032135) (lf 2007257) (lf 792721504743063564) (lf 13356032135)) (node (lf 1008911880453030032) (lf 878304191582781456) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 138001260109995) (lf 86864103194652) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003002017000365523092) (lf 105565599039546) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 43431850270727) (lf 3260681) (lf 1062937482922655764) (lf 43431850270727)) (node (lf 11879669925) (lf 1144009973803499566) (lf 11879669925) (lf 11879669925)) (node (lf 140200551866527) (lf 13422362652) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 116009215295500) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 6493974569610265067656) (lf 3211569) (lf 882802294725836848) (lf 6493974569610265067656)) (node (lf 131404458746027) (lf 17046986878) (lf 131404458746027) (lf 131404458746027)) (node (lf 57729259970569) (lf 810743593928343592) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1044951123033391140) (lf 7852564517) (lf 7852564517))) (node (node (lf 10805780631) (lf 3490133) (lf 8781496947082539794470) (lf 10805780631)) (node (lf 12148170901) (lf 819738698689249304) (lf 12148170901) (lf 12148170901)) (node (lf 61028197556239) (lf 112161863598126) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941709) (lf 6124958618387998687240) (lf 1941709) (lf 1941709)))))) (node (node (node (node (node (lf 90117) (lf 13503584176538450182190) (lf 6051198663690790535176) (lf 90117)) (node (lf 14563877013) (lf 3539287) (lf 8560226090190170095654) (lf 14563877013)) (node (lf 12685058197) (lf 954846689523630104) (lf 12685058197) (lf 12685058197)) (node (lf 100949364644900102929432590) (lf 123156980039726) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 13745036271621) (lf 8523833403) (lf 6936723446222775697420) (lf 13745036271621)) (node (lf 1351843) (lf 10939924496) (lf 1351843) (lf 1351843)) (node (lf 9224218816401005428890) (lf 927828389891653660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 974931) (lf 113262180548666) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 3244301) (lf 6567779561946705330196) (lf 81604190059559036492267526)) (node (lf 11476967565) (lf 1008913530995081268) (lf 11476967565) (lf 11476967565)) (node (lf 7084410014100092207262) (lf 13825064988) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241820749) (lf 950349690858405902) (lf 6241820749) (lf 6241820749))) (node (node (lf 7674638256168252833928) (lf 3162419) (lf 855781796473192498) (lf 7674638256168252833928)) (node (lf 131404458745999) (lf 711647907975233552) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147973) (lf 11677319208) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 950352991003951142) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 1597575) (lf 1990771) (lf 6936723444023752441864) (lf 1597575)) (node (lf 12550627467) (lf 3309923) (lf 8560136023695180660784) (lf 12550627467)) (node (lf 12282388631) (lf 6641611576436974796824) (lf 12282388631) (lf 12282388631)) (node (lf 44535523155985) (lf 7600923348458071916596) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 110511187435657) (lf 16443482301) (lf 720657313769357326) (lf 110511187435657)) (node (lf 30239724216359) (lf 1144021517937393688) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548475) (lf 810743593928343580) (lf 1548475) (lf 1548475)) (node (lf 2023575) (lf 123158187999296) (lf 2023575) (lf 2023575))) (node (node (lf 113811198697607) (lf 3277077) (lf 8707655917696434176020) (lf 113811198697607)) (node (lf 1062952877965000868) (lf 878307492936286266) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 106115691323553) (lf 6862972508620426952734) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826975) (lf 950356288330924052) (lf 1826975) (lf 1826975))) (node (node (lf 46731190542357) (lf 3391803) (lf 1071986464424575084) (lf 46731190542357)) (node (lf 11215908654132681310224) (lf 9371657637358869921808) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8560262142083443769480) (lf 1144014369366392872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 950363986388828202) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4630814725) (lf 16443662549) (lf 8560090965708674318344) (lf 4630814725)) (node (lf 88521357615247) (lf 3178869) (lf 9002866895261339729980) (lf 88521357615247)) (node (lf 1499289) (lf 7379517368183718068248) (lf 1499289) (lf 1499289)) (node (lf 114912724066449) (lf 7527109351664846848054) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 11476770955) (lf 1148555360443678942) (lf 8781397854696597929998) (lf 11476770955)) (node (lf 26940786663461) (lf 139651063988252) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 1008905279020367900) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777865) (lf 139651802185806) (lf 1777865) (lf 1777865))) (node (node (lf 44531361882121) (lf 3473695) (lf 765702107344224292) (lf 44531361882121)) (node (lf 34637770743847) (lf 1008911876090257472) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681115941660810297348) (lf 8264961087021922041886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 116010289201200) (lf 843843) (lf 843843))) (node (node (lf 954862087250813060) (lf 3178821) (lf 7674647265562168016932) (lf 954862087250813060)) (node (lf 133602945179827) (lf 6863008529720864587792) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928551661581) (lf 14227767336) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 950363987596787772) (lf 1925227) (lf 1925227)))) (node (node (node (lf 2617368583) (lf 2023607) (lf 720654015100207116) (lf 2617368583)) (node (lf 123705863954577) (lf 3539327) (lf 123705863954577) (lf 123705863954577)) (node (lf 94905178124558541550665754) (lf 7822338305145354944536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64327135043605) (lf 113261912113206) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9731940491) (lf 3252619) (lf 8707718964792682594318) (lf 9731940491)) (node (lf 10994736881380318601250) (lf 1597480) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 106115691372719) (lf 12482723868) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056413) (lf 950362884595482632) (lf 2056413) (lf 2056413))) (node (node (lf 114910844559503) (lf 3457321) (lf 1062940782262845478) (lf 114910844559503)) (node (lf 131403519221931) (lf 13826023502) (lf 131403519221931) (lf 131403519221931)) (node (lf 6912811079) (lf 7822320294045380313118) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 134155385176180) (lf 1925283) (lf 1925283))) (node (node (lf 12282224791) (lf 3408207) (lf 7674638259462424887334) (lf 12282224791)) (node (lf 64324987412517) (lf 112159850332176) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 7527109347266800336942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1044951124778221630) (lf 9224444023324234301610) (lf 9224444023324234301610))))) (node (node (node (node (lf 155655) (lf 140203773485263) (lf 747685508200841224) (lf 155655)) (node (lf 14563877001) (lf 3490139) (lf 7010609518202224869418) (lf 14563877001)) (node (lf 134702859460773) (lf 6715326495137909162008) (lf 134702859460773) (lf 134702859460773)) (node (lf 131405532717255) (lf 7822239241346715402292) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 40134926082057) (lf 2056427) (lf 7010555458514021908492) (lf 40134926082057)) (node (lf 1351717) (lf 878288798956634136) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 1144001175226662940) (lf 35738222026781) (lf 35738222026781)) (node (lf 103367511432038938879508502) (lf 123157785346106) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 96216999387275) (lf 3162383) (lf 9002749779680795328532) (lf 96216999387275)) (node (lf 15906201741) (lf 13087703092) (lf 15906201741) (lf 15906201741)) (node (lf 9371810785588483047582) (lf 1144037459110920220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305037) (lf 950362884998135822) (lf 15101305037) (lf 15101305037))) (node (node (lf 3422724115) (lf 3309875) (lf 882808891795603516) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 819734300642738192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 864790088797028392) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1004406082137194534) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1335443) (lf 16577880243) (lf 8707610875103090622472) (lf 1335443)) (node (lf 10478020865789331144716) (lf 3178861) (lf 7674728336952530599984) (lf 10478020865789331144716)) (node (lf 12282290327) (lf 95667712540696) (lf 12282290327) (lf 12282290327)) (node (lf 53331750395977) (lf 7822320306140008218676) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 900803497552822404) (lf 137455329837244) (lf 747685508603494414) (lf 900803497552822404)) (node (lf 88859811120685952419553314) (lf 100066497314844) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 900815587817930780) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 116561655005256) (lf 5973385289) (lf 5973385289))) (node (node (lf 7600842263877932630150) (lf 3424537) (lf 7674647256766074994708) (lf 7600842263877932630150)) (node (lf 1062952877964951692) (lf 1008913531397734458) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 869299194305052832) (lf 95668115193886) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709622460577) (lf 950363984912433172) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 83418980840616371454885892) (lf 3195197) (lf 6936723459416915230756) (lf 83418980840616371454885892)) (node (lf 106114751783057) (lf 900799095143464976) (lf 106114751783057) (lf 106114751783057)) (node (lf 5302214667) (lf 1144016568389681192) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 1062965521945559082) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 13221568645) (lf 2007221) (lf 8560136001704948105224) (lf 13221568645)) (node (lf 105014166282383) (lf 3342709) (lf 8560226102284798001212) (lf 105014166282383)) (node (lf 1581209) (lf 9371765728147973521432) (lf 1581209) (lf 1581209)) (node (lf 941365585509941392) (lf 7379562420672666271798) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 13624270987) (lf 9408965512754617893054) (lf 6936768483318561112078) (lf 13624270987)) (node (lf 57727649128487) (lf 878301993499017246) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 864791188308672540) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931))) (node (node (lf 10035389090457605750796) (lf 3195173) (lf 855774099891798052) (lf 10035389090457605750796)) (node (lf 61027123585067) (lf 12885450816) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713432342661) (lf 7527109338470707314718) (lf 112713432342661) (lf 112713432342661)) (node (lf 942115) (lf 116011094507580) (lf 942115) (lf 942115))) (node (node (lf 1677910023) (lf 3293509) (lf 7674692301558441803812) (lf 1677910023)) (node (lf 133603213631667) (lf 9371765723749927010320) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114947084) (lf 6715425586424339398702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 950373883201585212) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 10134560903) (lf 17114783927) (lf 720657313635139596) (lf 10134560903)) (node (lf 123708011454617) (lf 3342721) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399648939) (lf 8265069170114444247064) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311307415701) (lf 9371954895824997842998) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 13758505101) (lf 3326211) (lf 747685509006147604) (lf 13758505101)) (node (lf 12550791339) (lf 837765199141748782) (lf 12550791339) (lf 12550791339)) (node (lf 140200686117039) (lf 927847081589604380) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826971) (lf 950373879711924232) (lf 1826971) (lf 1826971))) (node (node (lf 97317584773261) (lf 3260715) (lf 846770199171924010) (lf 97317584773261)) (node (lf 105015240155279) (lf 1144030866671910996) (lf 105015240155279) (lf 105015240155279)) (node (lf 15503843527) (lf 7822347315643144585246) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 950356289404665892) (lf 7315726437) (lf 7315726437))) (node (node (lf 1261021641035644936) (lf 3539279) (lf 8560090982201348735014) (lf 1261021641035644936)) (node (lf 64325524299797) (lf 123154966773776) (lf 64325524299797) (lf 64325524299797)) (node (lf 8707854107422429315212) (lf 9371783754641110941742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 1099005866588143720) (lf 1639370194860933196) (lf 1639370194860933196))))) (node (node (node (node (lf 1106053) (lf 131407143362735) (lf 936836692550746120) (lf 1106053)) (node (lf 1946378259) (lf 3408225) (lf 8781496949281563050026) (lf 1946378259)) (node (lf 34638307680295) (lf 86871619387416) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297862) (lf 7084387492795500675124) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 79791760605869319544422404) (lf 17114816699) (lf 7010609501709550452748) (lf 79791760605869319544422404)) (node (lf 10773348921001831055364) (lf 878301993096364056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423172670715281460) (lf 102258474024988) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1777815) (lf 109964048269376) (lf 1777815) (lf 1777815))) (node (node (lf 113809185431687) (lf 3408145) (lf 7674593213570546450452) (lf 113809185431687)) (node (lf 12685025421) (lf 1008913531129298998) (lf 12685025421) (lf 12685025421)) (node (lf 4362592317) (lf 819741997224230942) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 1062965520066510862) (lf 1810637) (lf 1810637))) (node (node (lf 10403094675) (lf 3506485) (lf 1071960076145508412) (lf 10403094675)) (node (lf 35737416622121) (lf 9663905808) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107668971721) (lf 954862082686615592) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 1044951123167608870) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 872488965) (lf 64329148440629) (lf 7674611221371986198536) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 3309933) (lf 9002857882564526833714) (lf 85837127663780156267462668)) (node (lf 105015642742935) (lf 7379508360984463310872) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 7822347327737772490804) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 1006739467) (lf 2089087) (lf 936836692953399310) (lf 1006739467)) (node (lf 100617059360903) (lf 112161125400604) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956091) (lf 1144009971319816220) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 113263388508236) (lf 5973286937) (lf 5973286937))) (node (node (lf 1187857) (lf 3391773) (lf 8707709960891962720276) (lf 1187857)) (node (lf 26941189349391) (lf 13087752250) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630403) (lf 7527082316872943042590) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 1071972719723921428) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 117108257235077) (lf 3162431) (lf 6567833613938326896676) (lf 117108257235077)) (node (lf 32439284441139) (lf 1143993478645350416) (lf 32439284441139) (lf 32439284441139)) (node (lf 8634004080183119200394) (lf 954868679756480552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1004406082808283184) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11074183301) (lf 16443547829) (lf 7231979435594699227144) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 3219847) (lf 8781695117560772362300) (lf 8191210140627843104918)) (node (lf 34638710399019) (lf 9371783742546483036184) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595))) (node (node (lf 1155085) (lf 211114689036352) (lf 8781451897892126474254) (lf 1155085)) (node (lf 57727112224777) (lf 954870333990141982) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216607263) (lf 12214255644) (lf 69823216607263) (lf 69823216607263)) (node (lf 679963) (lf 116009215262728) (lf 679963) (lf 679963))) (node (node (lf 88520417992845) (lf 3326245) (lf 1098968479770247204) (lf 88520417992845)) (node (lf 61026049777679) (lf 1008916280780783688) (lf 61026049777679) (lf 61026049777679)) (node (lf 117111747289221) (lf 9371783745845017919518) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 116011631378500) (lf 1990885) (lf 1990885))) (node (node (lf 3691241495) (lf 3424585) (lf 9002857874867945439268) (lf 3691241495)) (node (lf 8929043885775664726162) (lf 9371783738148436525072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 8264952088618760306734) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1062965523153518652) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 11208351879) (lf 2023657) (lf 7674512144379207122956) (lf 11208351879)) (node (lf 1008911880453079192) (lf 878288798419763216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911211163) (lf 123155503644696) (lf 105015911211163) (lf 105015911211163)) (node (lf 8117540287063797563540) (lf 7600923351756606799930) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 25839664226315) (lf 3457287) (lf 846764700808478740) (lf 25839664226315)) (node (lf 15772115115) (lf 1008913530592428078) (lf 15772115115) (lf 15772115115)) (node (lf 140200551866551) (lf 1144019866924613660) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 1044957718224109576) (lf 2056395) (lf 2056395))) (node (node (lf 114909770817673) (lf 3457327) (lf 1098971778305130538) (lf 114909770817673)) (node (lf 96218744414351) (lf 15033983072) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120453701) (lf 123155906297886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 1004406082002976804) (lf 7315693637) (lf 7315693637))) (node (node (lf 1261056275853246472) (lf 3391829) (lf 7674692302657953431590) (lf 1261056275853246472)) (node (lf 93091568025196665124454420) (lf 83565568294936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676941) (lf 6936606350433440595976) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1597573) (lf 1076488969238724782) (lf 7674584199774221926408) (lf 1597573)) (node (lf 10671579283) (lf 3514795) (lf 9002812845468741419056) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 918817891967893528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8781650092016033906830) (lf 102266661453876) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 110510650499207) (lf 16846332093) (lf 8707709956493916209164) (lf 110510650499207)) (node (lf 15369412773) (lf 954870333587488792) (lf 15369412773) (lf 15369412773)) (node (lf 12953559227) (lf 116553870016540) (lf 12953559227) (lf 12953559227)) (node (lf 1827015) (lf 7822347334334842257472) (lf 1827015) (lf 1827015))) (node (node (lf 96217938911371) (lf 3522833) (lf 6936768486617095995412) (lf 96217938911371)) (node (lf 15906349221) (lf 13087719478) (lf 15906349221) (lf 15906349221)) (node (lf 12953575613) (lf 1008893184392364062) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 122606285127700) (lf 778271) (lf 778271))) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 1098982773421408318) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 6715326490739862650896) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8560262142083443769540) (lf 837769590141796392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 1098994318696153126) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 2483134469) (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 3244399) (lf 7674701321951836094524) (lf 10551960982613777399830)) (node (lf 12282405017) (lf 8264952076524132401176) (lf 12282405017) (lf 12282405017)) (node (lf 123709085573321) (lf 123157382692916) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 2885804043) (lf 8523735103) (lf 7010501416418004992014) (lf 2885804043)) (node (lf 1035927981531652258) (lf 116561319460892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 35738356146207) (lf 900818886352863260) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368537) (lf 139651667968076) (lf 14564368537) (lf 14564368537))) (node (node (lf 26939175854089) (lf 3522845) (lf 8560226080294565445652) (lf 26939175854089)) (node (lf 61026184060967) (lf 918841539252813888) (lf 61026184060967) (lf 61026184060967)) (node (lf 55530505183301) (lf 9371756724247253647390) (lf 55530505183301) (lf 55530505183301)) (node (lf 942181) (lf 116009618112550) (lf 942181) (lf 942181))) (node (node (lf 954846693886673028) (lf 3440961) (lf 8560081973902582349860) (lf 954846693886673028)) (node (lf 92487031319406406334308386) (lf 95667175669776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928820162629) (lf 954875276826345512) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353596925313064) (lf 950373882530496562) (lf 1621353596925313064) (lf 1621353596925313064)))) (node (node (node (lf 1105927) (lf 7986798647) (lf 8560226073697495678984) (lf 1105927)) (node (lf 88521357598865) (lf 3408255) (lf 88521357598865) (lf 88521357598865)) (node (lf 32439015923739) (lf 8265006119719660945432) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728707) (lf 9371846809433940754486) (lf 1728707) (lf 1728707))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 8707709957593427836942) (lf 9887580933094851559428)) (node (lf 1400875) (lf 1144021518340046878) (lf 1400875) (lf 1400875)) (node (lf 106115691405495) (lf 918836583665713180) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 950352988990685192) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 97316511015049) (lf 3260711) (lf 846768000148668454) (lf 97316511015049)) (node (lf 91277957943849737030778894) (lf 1008918479804039244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8412670170696942895236) (lf 7822284265248361283614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 129757338665068) (lf 1990887) (lf 1990887))) (node (node (lf 12282175639) (lf 3391821) (lf 6936741474914936373286) (lf 12282175639)) (node (lf 33538661834789) (lf 8265006115321614434320) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912724033677) (lf 7084369475098456277038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1098994320172548156) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 7305658333200028598407) (lf 1908953) (lf 846764700271607820) (lf 7305658333200028598407)) (node (lf 303139) (lf 864780748316999696) (lf 303139) (lf 303139)) (node (lf 7010609527555859234970) (lf 810734797835190300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729159) (lf 9371810782835944980538) (lf 729159) (lf 729159))) (node (node (lf 25840603766799) (lf 3293449) (lf 1071944682177413140) (lf 25840603766799)) (node (lf 12685025451) (lf 878301994975412276) (lf 12685025451) (lf 12685025451)) (node (lf 105015642808479) (lf 1144024264971190300) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810525) (lf 950352989259120652) (lf 1810525) (lf 1810525))) (node (node (lf 7674566190327676371080) (lf 3244337) (lf 936845490254381104) (lf 7674566190327676371080)) (node (lf 131403384971407) (lf 17047249022) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 819750793317302312) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268893321) (lf 3539285) (lf 9002857875967457067046) (lf 10268893321)) (node (lf 16443154611) (lf 864774695634042904) (lf 16443154611) (lf 16443154611)) (node (lf 61028197523471) (lf 9371864819434403758126) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 6493893499862860808200) (lf 1957999) (lf 1957999)))))) (node (node (node (node (node (lf 155653) (lf 13503516619794991923246) (lf 6936642379230459625480) (lf 155653)) (node (lf 10805780617) (lf 3359067) (lf 9002947947960004640806) (lf 10805780617)) (node (lf 16443220149) (lf 1008889885857382424) (lf 16443220149) (lf 16443220149)) (node (lf 100949364644899552838074382) (lf 139649654702126) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 22541666230281) (lf 8255266875) (lf 7010510422517748121612) (lf 22541666230281)) (node (lf 1368227) (lf 13087408144) (lf 1368227) (lf 1368227)) (node (lf 9224227823600260169882) (lf 954849988058529820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974919) (lf 8265096210403906191418) (lf 974919) (lf 974919))) (node (node (lf 81605370723245044590043146) (lf 3260685) (lf 6936714443421567451156) (lf 81605370723245044590043146)) (node (lf 15906201765) (lf 12080021539) (lf 15906201765) (lf 15906201765)) (node (lf 9371810785588751548590) (lf 14227767324) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6241820701) (lf 950350790370050062) (lf 6241820701) (lf 6241820701))) (node (node (lf 1204243) (lf 3195187) (lf 1071954578587369522) (lf 1204243)) (node (lf 7010555477762724118670) (lf 79167521783824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 1144009971319816232) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 1004399485067329574) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 1204363) (lf 8255348851) (lf 7231871349203642138632) (lf 1204363)) (node (lf 837756402512576650) (lf 3539303) (lf 8707709976285125509168) (lf 837756402512576650)) (node (lf 16577388723) (lf 7379481339386699038744) (lf 16577388723) (lf 16577388723)) (node (lf 53331750412361) (lf 7822284277342989189172) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 684626317392527492) (lf 15906611389) (lf 6493920524759159963662) (lf 684626317392527492)) (node (lf 30239724199943) (lf 107212987154460) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559221) (lf 819750793317302300) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002143725928598) (lf 139650862661696) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 113811198828687) (lf 3293461) (lf 8781442893991406600212) (lf 113811198828687)) (node (lf 1062946280492531852) (lf 900827140340645946) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12953559217) (lf 7084333437505344225310) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 950357387842568212) (lf 1843297) (lf 1843297))) (node (node (lf 46732801155093) (lf 3440955) (lf 1099008062188847212) (lf 46732801155093)) (node (lf 1369129474381381648) (lf 810727101253877776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8560262142083443753096) (lf 900822184887795752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 950367284923760682) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 9463472261) (lf 16443662517) (lf 7010609499510527197192) (lf 9463472261)) (node (lf 105014166282395) (lf 3228021) (lf 7674728343549600366652) (lf 105014166282395)) (node (lf 12953493657) (lf 7527091320773662916632) (lf 12953493657) (lf 12953493657)) (node (lf 123709085556881) (lf 8264979114614571089974) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13624254603) (lf 1148555360443547838) (lf 6936741461720796839950) (lf 13624254603)) (node (lf 22542605918217) (lf 107212987236382) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 12080021532) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564270233) (lf 123159530176596) (lf 14564270233) (lf 14564270233))) (node (node (lf 44533509398541) (lf 3490079) (lf 792723705108496420) (lf 44533509398541)) (node (lf 25841409253391) (lf 1008913531800387648) (lf 25841409253391) (lf 25841409253391)) (node (lf 97926681115943859833552900) (lf 100066161770526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 122607358967856) (lf 942187) (lf 942187))) (node (node (lf 1237015) (lf 3195205) (lf 9002812838871671652388) (lf 1237015)) (node (lf 102816485367955) (lf 7084369458605781860368) (lf 102816485367955) (lf 102816485367955)) (node (lf 100344827939109294114947140) (lf 15033172008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1004407183125233724) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4765048839) (lf 17114783987) (lf 6493893502061884063756) (lf 4765048839)) (node (lf 123708011454623) (lf 3178881) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550600218) (lf 8265060162915189489688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 112709673787531) (lf 3285391) (lf 8781505941087655018510) (lf 112709673787531)) (node (lf 10994736874783047434250) (lf 139648916504616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106115691372703) (lf 1144016568389681180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 1004406080123928584) (lf 1810587) (lf 1810587))) (node (node (lf 88520417976457) (lf 3162411) (lf 1071947981517602854) (lf 88520417976457)) (node (lf 105015240155303) (lf 1008922877850550356) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893181639) (lf 109961766567966) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 950350791846445092) (lf 1990851) (lf 1990851))) (node (node (lf 12282159239) (lf 3440975) (lf 8560081975002093977638) (lf 12282159239)) (node (lf 64324987412501) (lf 8265069165716397735952) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117504253868195217548) (lf 7822257252446690033710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1071972722542493758) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 155659) (lf 140203773485231) (lf 792721504474628104) (lf 155659)) (node (lf 7969714099905612644488) (lf 3539291) (lf 7674692304856976687146) (lf 7969714099905612644488)) (node (lf 134702322458773) (lf 6862900447727854010392) (lf 134702322458773) (lf 134702322458773)) (node (lf 113813078204559) (lf 8264961099116549947444) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 79790579942186610048679940) (lf 2056379) (lf 7674638245168773726220) (lf 79790579942186610048679940)) (node (lf 55528894308389) (lf 107212584583192) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 95660598951964) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777875) (lf 9371954898024021098554) (lf 1777875) (lf 1777875))) (node (node (lf 113809185431691) (lf 3244303) (lf 6494001592850987663380) (lf 113809185431691)) (node (lf 12685025445) (lf 1144021519816441908) (lf 12685025445) (lf 12685025445)) (node (lf 9371806279240076607646) (lf 17046683676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843421) (lf 1004406080526581774) (lf 1843421) (lf 1843421))) (node (node (lf 3422773267) (lf 3326259) (lf 936852087324147772) (lf 3422773267)) (node (lf 8781505959783715618958) (lf 837748699420655632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 900818886352863272) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 950363986120392742) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1597587) (lf 16846315699) (lf 6494019600652427411464) (lf 1597587)) (node (lf 10478164980977407000588) (lf 3195245) (lf 8560226095687728234544) (lf 10478164980977407000588)) (node (lf 16577388711) (lf 6715425574329711493144) (lf 16577388711) (lf 16577388711)) (node (lf 44535388905489) (lf 109963242962996) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 900803498022609030) (lf 137454792966332) (lf 792721504877281294) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 107214597963804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244535) (lf 927837185984806940) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 123158724870216) (lf 5973385241) (lf 5973385241))) (node (node (lf 7600842271574581174410) (lf 3473689) (lf 9002812830075578630164) (lf 7600842271574581174410)) (node (lf 1433647) (lf 12482723875) (lf 1433647) (lf 1433647)) (node (lf 565315) (lf 6715425577628246376478) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 950367283447365652) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 83418980840616371656237060) (lf 3244349) (lf 7674593222366639472676) (lf 83418980840616371656237060)) (node (lf 12953460881) (lf 927820693310341136) (lf 12953460881) (lf 12953460881)) (node (lf 13893214411) (lf 900825483422728232) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 1071972721200316458) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 10000375941) (lf 16443547861) (lf 8707709954294892953608) (lf 10000375941)) (node (lf 105014032031887) (lf 3252619) (lf 8707800054874742849596) (lf 105014032031887)) (node (lf 105565331554456) (lf 7084387477402337886232) (lf 105565331554456) (lf 105565331554456)) (node (lf 1008921229322190992) (lf 7527136373262611120182) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 11476885643) (lf 8523620417) (lf 7010555459613533536270) (lf 11476885643)) (node (lf 57727112241161) (lf 864780749256523806) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638307647519) (lf 900819985864507420) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007709) (lf 116009483362340) (lf 1007709) (lf 1007709))) (node (node (lf 10035389090457605750792) (lf 3227941) (lf 936838893184614436) (lf 10035389090457605750792)) (node (lf 61026049810447) (lf 13087801408) (lf 61026049810447) (lf 61026049810447)) (node (lf 125908377215173) (lf 7822257243650597011486) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 122608164274236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3691192343) (lf 3342661) (lf 8560136017098110894116) (lf 3691192343)) (node (lf 133603213598867) (lf 7084387473004291375120) (lf 133603213598867) (lf 133603213598867)) (node (lf 100344827939109294114897932) (lf 6862999539014284247086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 1004417078730031164) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 11208302727) (lf 16577781943) (lf 6051198665889813790732) (lf 11208302727)) (node (lf 123708011454609) (lf 878285499884830736) (lf 123708011454609) (lf 123708011454609)) (node (lf 103916399648923) (lf 113259898847256) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510330671253) (lf 139650191573046) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 13758472325) (lf 3350935) (lf 765699907515662356) (lf 13758472325)) (node (lf 11745452171) (lf 878304193596047406) (lf 11745452171) (lf 11745452171)) (node (lf 140200686117023) (lf 954868679756480540) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 936823495659749384) (lf 1728715) (lf 1728715))) (node (node (lf 114909770817677) (lf 3309867) (lf 855777398426681386) (lf 114909770817677)) (node (lf 131404458762415) (lf 15033172003) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165191) (lf 113260301500446) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 1004399484933111844) (lf 7047258181) (lf 7047258181))) (node (node (lf 10330573011789929414664) (lf 3211601) (lf 8781451911086266007590) (lf 10330573011789929414664)) (node (lf 64324987297813) (lf 9371954874934276915216) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 7527136368864564609070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 5239505895649074839560) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 1138821) (lf 140203773255855) (lf 6125057697579801018376) (lf 1138821)) (node (lf 1946378251) (lf 3440993) (lf 8781505956480817807402) (lf 1946378251)) (node (lf 34638307581975) (lf 9371657641756916432920) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191291231262545068174) (lf 7527109350565335220276) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 79791760605869320014209030) (lf 16846315707) (lf 7231970430594467725324) (lf 79791760605869320014209030)) (node (lf 88255274414891845003001860) (lf 878304192119652376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423172670715281436) (lf 105557411561500) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1728711) (lf 9371846814931498893376) (lf 1728711) (lf 1728711))) (node (node (lf 96217938927759) (lf 3440913) (lf 9002758786880050085908) (lf 96217938927759)) (node (lf 15906349233) (lf 12214255651) (lf 15906349233) (lf 15906349233)) (node (lf 4362592305) (lf 837756396002148382) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 1071972719321268238) (lf 794719) (lf 794719))) (node (node (lf 12013707411) (lf 3359031) (lf 1098981673909780540) (lf 12013707411)) (node (lf 26941189333009) (lf 1143993478645252112) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311039013001) (lf 1008905279020367912) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 1044957720237375526) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2483101701) (lf 64328208916533) (lf 8781415865796572561416) (lf 2483101701)) (node (lf 10478164998020038557708) (lf 3342701) (lf 7674728338052042227762) (lf 10478164998020038557708)) (node (lf 135802505322663) (lf 7527082313574408159256) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858317001) (lf 113261777895476) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 2885787659) (lf 8523833455) (lf 1062937482520002574) (lf 2885787659)) (node (lf 127005875364007) (lf 112163272884252) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211759) (lf 819754091852234780) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 116561923440716) (lf 15101272277) (lf 15101272277))) (node (node (lf 9346855575561) (lf 3440925) (lf 8781496937186935144468) (lf 9346855575561)) (node (lf 61026184060971) (lf 1144016568389681187) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663171) (lf 7822230222052832739358) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 1098994317488193556) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 117110136316053) (lf 3350935) (lf 6936768495413189017636) (lf 117110136316053)) (node (lf 30240126951443) (lf 6862972500923845558288) (lf 30240126951443) (lf 30240126951443)) (node (lf 1679437) (lf 1008911876090232872) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760168) (lf 1044957720908464176) (lf 1621353597059760168) (lf 1621353597059760168)))) (node (node (node (lf 13221666949) (lf 16443416757) (lf 7674701293364533772296) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 3416479) (lf 8781713131959281877052) (lf 8191210140627843104910)) (node (lf 67624193466427) (lf 7379562404179991855128) (lf 67624193466427) (lf 67624193466427)) (node (lf 696403) (lf 105565330604086) (lf 696403) (lf 696403))) (node (node (lf 15944059559947) (lf 211114689036352) (lf 7010609502809062080526) (lf 15944059559947)) (node (lf 57727649128457) (lf 1008913529518686238) (lf 57727649128457) (lf 57727649128457)) (node (lf 96114251527134608856891438) (lf 1144014369366392860) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1007691) (lf 950349690455752712) (lf 1007691) (lf 1007691))) (node (node (lf 97316511015053) (lf 3162407) (lf 765703206855852070) (lf 97316511015053)) (node (lf 61027123585039) (lf 13423370312) (lf 61027123585039) (lf 61027123585039)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 116012436684880) (lf 1876163) (lf 1876163))) (node (node (lf 10268893331) (lf 3457353) (lf 8560226089090658467876) (lf 10268893331)) (node (lf 8929061900174174208146) (lf 7379562399781945344016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 112713566560397) (lf 98967723868206) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1062972120223285308) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13355835527) (lf 16443580633) (lf 738678309214519308) (lf 13355835527)) (node (lf 1008911880453079184) (lf 878300893047848976) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138001528610987) (lf 9371954879332323426328) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834406036) (lf 7822284280641524072506) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 43431850270731) (lf 3211529) (lf 855771900063236116) (lf 43431850270731)) (node (lf 129205167055019) (lf 11678277678) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911243935) (lf 927851479636181020) (lf 105015911243935) (lf 105015911243935)) (node (lf 1663131) (lf 1071972718918615048) (lf 1663131) (lf 1663131))) (node (node (lf 114910844559497) (lf 3522863) (lf 801737501433020464) (lf 114910844559497)) (node (lf 131403384971431) (lf 1144037461594194016) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 9371954882630858309662) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 950363985986175012) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268893333) (lf 3424597) (lf 8560136018197622521894) (lf 10268893333)) (node (lf 12685058227) (lf 783709901133414424) (lf 12685058227) (lf 12685058227)) (node (lf 61028331806735) (lf 105564793733166) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941733) (lf 7674476113383164837896) (lf 1941733) (lf 1941733))))) (node (node (node (node (lf 1138823) (lf 1144045712696787118) (lf 8560027915313891016712) (lf 1138823)) (node (lf 10671579275) (lf 3539297) (lf 7010609521500759752752) (lf 10671579275)) (node (lf 11437512784544503480342) (lf 1008889885857480728) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209))) (node (node (lf 110511187370119) (lf 16846266557) (lf 8781496932788888633356) (lf 110511187370119)) (node (lf 15369281669) (lf 1008913529116033048) (lf 15369281669) (lf 15369281669)) (node (lf 12953559227) (lf 123151745089564) (lf 12953559227) (lf 12953559227)) (node (lf 2023647) (lf 113262583201856) (lf 2023647) (lf 2023647))) (node (node (lf 113810124955787) (lf 3391763) (lf 7010555462912068419604) (lf 113810124955787)) (node (lf 15906152589) (lf 1144014371850010678) (lf 15906152589) (lf 15906152589)) (node (lf 106115691421857) (lf 10603528222) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843423) (lf 950349691261059092) (lf 1843423) (lf 1843423))) (node (node (lf 1220629) (lf 3506487) (lf 936856485370658884) (lf 1220629)) (node (lf 1369129474381430824) (lf 6862900443329807499280) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7969930299079227113608) (lf 864791188308672552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108203214782563847118569510) (lf 950356289807319082) (lf 108203214782563847118569510) (lf 108203214782563847118569510)))) (node (node (node (lf 4630618117) (lf 1675403389523623988) (lf 8560081958509419560968) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 3285391) (lf 8560145037491505184828) (lf 10551960982613777399822)) (node (lf 1499317) (lf 98966247473176) (lf 1499317) (lf 1499317)) (node (lf 114912858284177) (lf 9371954894725486215220) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 5033517067) (lf 115457101795695841518534718) (lf 6494001589552452780046) (lf 5033517067)) (node (lf 1035923583015338118) (lf 123158389325852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69823350956079) (lf 918833285130780700) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 116562057658446) (lf 15101272265) (lf 15101272265))) (node (node (lf 44531361898505) (lf 3359007) (lf 8781587009179482718228) (lf 44531361898505)) (node (lf 34637904994319) (lf 927847087293972544) (lf 34637904994319) (lf 34637904994319)) (node (lf 46734143692805) (lf 6863008537417445982238) (lf 46734143692805) (lf 46734143692805)) (node (lf 827459) (lf 122606687879206) (lf 827459) (lf 827459))) (node (node (lf 954862087250813074) (lf 3506497) (lf 8707655926492527198244) (lf 954862087250813074)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 1008918473160097832) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1044951123972915250) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1006706695) (lf 2023667) (lf 8707800026287440527368) (lf 1006706695)) (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (node (lf 67623924949035) (lf 105563317338136) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990867) (lf 8265060179407863906358) (lf 1990867) (lf 1990867))) (node (node (lf 9887797105876965343236) (lf 3195139) (lf 8781496933888400261134) (lf 9887797105876965343236)) (node (lf 32438747488267) (lf 95668450738216) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691405487) (lf 927843783054671900) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827037) (lf 1004399483054063624) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059465) (lf 3309863) (lf 855775199403425830) (lf 114908697059465)) (node (lf 97318524510375) (lf 13691543628) (lf 97318524510375) (lf 97318524510375)) (node (lf 8412670172895966150788) (lf 8265006123018195828766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 130852622024787) (lf 1892547) (lf 1892547))) (node (node (lf 10671546515) (lf 3440973) (lf 6567833615037838524454) (lf 10671546515)) (node (lf 33538661834773) (lf 105562780467216) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1099000917242314812) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1122313) (lf 135256306680024) (lf 936836692819181580) (lf 1122313)) (node (lf 319523) (lf 878307490117713936) (lf 319523) (lf 319523)) (node (lf 9224227824150620029098) (lf 819741997224149020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974937) (lf 109963645616186) (lf 974937) (lf 974937))) (node (node (lf 43432789811215) (lf 3326217) (lf 1098966279941685268) (lf 43432789811215)) (node (lf 11879669901) (lf 878307492533633076) (lf 11879669901) (lf 11879669901)) (node (lf 140200551833775) (lf 954875276826345500) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 950362884863918092) (lf 6510321749) (lf 6510321749))) (node (node (lf 7674638247921714299016) (lf 3260721) (lf 1071953479075741744) (lf 7674638247921714299016)) (node (lf 105015105872015) (lf 684626310882066448) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135164195684672269221896) (lf 864786790262095912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1062965521542905892) (lf 15906709733) (lf 15906709733))) (node (node (lf 88520954912905) (lf 3359063) (lf 7231979452087373643814) (lf 88520954912905)) (node (lf 99517816152213) (lf 900803493189877784) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929465414) (lf 113261375242286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61030076637231) (lf 6936615357632695353352) (lf 61030076637231) (lf 61030076637231)))))) (node (node (node (node (node (lf 548869) (lf 13503584176538449985582) (lf 7010429355525432049672) (lf 548869)) (node (lf 119307817394313) (lf 3391835) (lf 6936768498711723900970) (lf 119307817394313)) (node (lf 12148056213) (lf 10200776728) (lf 12148056213) (lf 12148056213)) (node (lf 131405666967751) (lf 6863008549512073887796) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 40133852274697) (lf 2089211) (lf 6567833600744187363340) (lf 40133852274697)) (node (lf 1400995) (lf 1144021517400522768) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 1008893184392282140) (lf 1548349) (lf 1548349)) (node (lf 581655) (lf 116560715481146) (lf 581655) (lf 581655))) (node (node (lf 81605370723245044522893318) (lf 3293453) (lf 7010501419716539875348) (lf 81605370723245044522893318)) (node (lf 12684976269) (lf 12080930868) (lf 12684976269) (lf 12684976269)) (node (lf 9371810785588751548574) (lf 1144030862041055260) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241755165) (lf 950352989393338382) (lf 6241755165) (lf 6241755165))) (node (node (lf 1543675923) (lf 3227955) (lf 1098976176351641650) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 783705503086903312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 819754091852234792) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 950357389050527782) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 1335435) (lf 7852679219) (lf 7674593206973476683784) (lf 1335435)) (node (lf 33537050976269) (lf 3309929) (lf 8781496952580097933360) (lf 33537050976269)) (node (lf 12819292327) (lf 7527055291976643887128) (lf 12819292327) (lf 12819292327)) (node (lf 44535523123217) (lf 8265006135112823734324) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 7379382255801213173892) (lf 137455329968348) (lf 6567707501054132387854) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 13086556188) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581245) (lf 837765192095219740) (lf 1581245) (lf 1581245)) (node (lf 1777753) (lf 112163608428616) (lf 1777753) (lf 1777753))) (node (node (lf 6420178585566483398790) (lf 3375385) (lf 9002803822876323872788) (lf 6420178585566483398790)) (node (lf 1062952877965000844) (lf 918841538850160698) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12953559201) (lf 7527055295275178770462) (lf 12953559201) (lf 12953559201)) (node (lf 12986944728738600517712) (lf 950362885400789012) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801187861) (lf 3506491) (lf 6494001601647080685604) (lf 46732801187861)) (node (lf 12953460911) (lf 837748699420753936) (lf 12953460911) (lf 12953460911)) (node (lf 1663051) (lf 1008908577555300392) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 950373881993625642) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 10000343173) (lf 2007269) (lf 7231970428395444469768) (lf 10000343173)) (node (lf 88521357582479) (lf 3277173) (lf 8560172059089269456956) (lf 88521357582479)) (node (lf 1581237) (lf 8264961083723387158552) (lf 1581237) (lf 1581237)) (node (lf 123709085524113) (lf 102266795671606) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 10403045515) (lf 1148555359906676926) (lf 7010528438015769264142) (lf 10403045515)) (node (lf 57727112241189) (lf 878300893987373086) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576082975) (lf 1144013269854748700) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777817) (lf 9371954912317672259668) (lf 1777817) (lf 1777817))) (node (node (lf 44533509398537) (lf 3522847) (lf 801730904363253796) (lf 44533509398537)) (node (lf 61026049810471) (lf 12885426211) (lf 61026049810471) (lf 61026049810471)) (node (lf 117111747322053) (lf 9371765731446508404766) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 116010423418930) (lf 876611) (lf 876611))) (node (node (lf 1677910035) (lf 3227973) (lf 7010609514903689986084) (lf 1677910035)) (node (lf 133603213615283) (lf 8264961079325340647440) (lf 133603213615283) (lf 133603213615283)) (node (lf 100344237589254090412032012) (lf 1144037459110920232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 950367286131720252) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 79187223900077411688054791) (lf 16577880247) (lf 6936615359831718608908) (lf 79187223900077411688054791)) (node (lf 106113677861009) (lf 3244417) (lf 106113677861009) (lf 106113677861009)) (node (lf 94905178124557991190806554) (lf 112160387203096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 102762089264516544363790356) (lf 116560447045686) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9731940485) (lf 3293443) (lf 8781587005880947834894) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 878300895061114926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 140200686117047) (lf 900825483422728220) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 950363984107126792) (lf 1827019) (lf 1827019))) (node (node (lf 97316510998665) (lf 3195179) (lf 1098969579281874982) (lf 97316510998665)) (node (lf 97318524477583) (lf 14228414548) (lf 97318524477583) (lf 97318524477583)) (node (lf 15503794375) (lf 112160789856286) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6715326495144419672198) (lf 3457359) (lf 8781442903887011250214) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 113259361976336) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707800064226900869260) (lf 8264979110216524578862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 200118431989860) (lf 1098994320306765886) (lf 200118431989860) (lf 200118431989860))))) (node (node (node (node (lf 548883) (lf 140203773452495) (lf 801728703729385480) (lf 548883)) (node (lf 1269787) (lf 3318163) (lf 8560136020396645777450) (lf 1269787)) (node (lf 9002857884217955877012) (lf 7526983234382605828120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131405532717199) (lf 100067638165556) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 79791760533807327459983364) (lf 17114816755) (lf 8781442889593360089100) (lf 79791760533807327459983364)) (node (lf 10773132748219717271556) (lf 878297595049787416) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35738221977629) (lf 98959536488476) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777863) (lf 139650460008506) (lf 1777863) (lf 1777863))) (node (node (lf 87420906365063) (lf 3293455) (lf 6567788569145960087572) (lf 87420906365063)) (node (lf 11879620749) (lf 837769597188259894) (lf 11879620749) (lf 11879620749)) (node (lf 1581121) (lf 783713199668396062) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 950363984509779982) (lf 14832804045) (lf 14832804045))) (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 1044938478381236284) (lf 82814444134824463330082835)) (node (lf 8781505959233624260750) (lf 900799095143366672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 918833285130780712) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 950367284655325222) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 7158066364012550996100) (lf 9224480056519836713138) (lf 6936741458422261956616) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 3244397) (lf 9002947953457562779696) (lf 10478164998020038606868)) (node (lf 105015642841255) (lf 6862999526919656341528) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750395921) (lf 7822338320538517733428) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 900803498022609028) (lf 1126034063100707004) (lf 801728704132038670) (lf 900803498022609028)) (node (lf 88859811120682653817520134) (lf 107214866432028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244527) (lf 1008901980485435420) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288969) (lf 9371954905720602493000) (lf 6510288969) (lf 6510288969))) (node (node (lf 7600842271574581174406) (lf 3522841) (lf 7010609506107596963860) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 12483584058) (lf 26941189349415) (lf 26941189349415)) (node (lf 614467) (lf 6862999530218191224862) (lf 614467) (lf 614467)) (node (lf 8302034753247350751392) (lf 1044951121959649300) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 117108257235091) (lf 3277117) (lf 8560036937906308562980) (lf 117108257235091)) (node (lf 105564995960976) (lf 1008885487810969616) (lf 105564995960976) (lf 105564995960976)) (node (lf 15772262603) (lf 918839882200645672) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1098994318964588586) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 11074117765) (lf 16443416757) (lf 8781496930589865377800) (lf 11074117765)) (node (lf 105014031999119) (lf 3449251) (lf 8781587031169715273788) (lf 105014031999119)) (node (lf 1531963) (lf 8264979098121896673304) (lf 1531963) (lf 1531963)) (node (lf 1008921229322158224) (lf 7600923349557583544374) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 13624500363) (lf 25770836064) (lf 7674638246268285353998) (lf 13624500363)) (node (lf 26940786647049) (lf 878307491057238046) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 927841584031383580) (lf 69823216672815) (lf 69823216672815)) (node (lf 761883) (lf 950337595827666952) (lf 761883) (lf 761883))) (node (node (lf 10035389090457605734408) (lf 3260709) (lf 1062939682751217700) (lf 10035389090457605734408)) (node (lf 34637770711055) (lf 1144021520621748288) (lf 34637770711055) (lf 34637770711055)) (node (lf 117111478853765) (lf 8264979101420431556638) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 116011228725310) (lf 1892581) (lf 1892581))) (node (node (lf 3691175955) (lf 3375433) (lf 8707709969688055742500) (lf 3691175955)) (node (lf 6863008549520194945170) (lf 8264979093723850162192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724082885) (lf 7084360467899201519662) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181262891) (lf 1044951124644003900) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 13355786375) (lf 16577896681) (lf 6493920523659648335884) (lf 13355786375)) (node (lf 864779649745617040) (lf 79169333723152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911276715) (lf 8265096191712208519192) (lf 105015911276715) (lf 105015911276715)) (node (lf 134704470204565) (lf 7379562422871689527354) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 918813498284261508) (lf 3514795) (lf 792721505279934484) (lf 918813498284261508)) (node (lf 15772016811) (lf 878307492130979886) (lf 15772016811) (lf 15772016811)) (node (lf 105015911309487) (lf 1008911876090232860) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056403) (lf 1004417075240370184) (lf 2056403) (lf 2056403))) (node (node (lf 114910844559501) (lf 3326251) (lf 1062942981286101034) (lf 114910844559501)) (node (lf 131403519221903) (lf 15033720928) (lf 131403519221903) (lf 131403519221903)) (node (lf 8486430125394151096454) (lf 8265096195010743402526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 950357388916310052) (lf 7047258149) (lf 7047258149))) (node (node (lf 1261056275853262868) (lf 3244369) (lf 7010609516003201613862) (lf 1261056275853262868)) (node (lf 11363464594523139899412) (lf 139647641436176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1695823) (lf 7600923345159537033262) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 720652915320127496) (lf 1941739) (lf 1941739))))) (node (node (node (node (lf 1204357) (lf 1144045712696983758) (lf 6493992579054663139336) (lf 1204357)) (node (lf 3959660571) (lf 3473761) (lf 8560090987698906873904) (lf 3959660571)) (node (lf 11437260579116744491030) (lf 810731499300388888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8781650092566125297806) (lf 7822257255745224917044) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 79791760605869320014209028) (lf 16846250171) (lf 7674692288364302270476) (lf 79791760605869320014209028)) (node (lf 10773348927598900822020) (lf 878307490654584856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1423171021246464028) (lf 112155286634524) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 2023635) (lf 7600977398250670227520) (lf 2023635) (lf 2023635))) (node (node (lf 113810124972175) (lf 3457297) (lf 6567806583544469602324) (lf 113810124972175)) (node (lf 15906250893) (lf 12215148598) (lf 15906250893) (lf 15906250893)) (node (lf 4362575921) (lf 918821190502776862) (lf 4362575921) (lf 4362575921)) (node (lf 778319) (lf 1098994317085540366) (lf 778319) (lf 778319))) (node (node (lf 12013723795) (lf 3408183) (lf 1062953976402378814) (lf 12013723795)) (node (lf 35737416622097) (lf 711647908646338576) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107132035209) (lf 12080021544) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986864231) (lf 1062965521677123622) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 4630585349) (lf 1675403390463279156) (lf 6936768480020026228744) (lf 4630585349)) (node (lf 1302559) (lf 3162479) (lf 9002947954557074407474) (lf 1302559)) (node (lf 9076653868811560468630) (lf 7600869289869380583448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573325) (lf 8265096207105371308084) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 5033271307) (lf 8523833407) (lf 1071944681774759950) (lf 5033271307)) (node (lf 127005338427527) (lf 113260637044764) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356211743) (lf 837768490630152220) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 123158993305676) (lf 14564368585) (lf 14564368585))) (node (node (lf 26939175854093) (lf 3473693) (lf 9002857866071852417044) (lf 26939175854093)) (node (lf 34637904994343) (lf 1144021520219095098) (lf 34637904994343) (lf 34637904994343)) (node (lf 1613893) (lf 8264952079822667284510) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 116009483894820) (lf 843877) (lf 843877))) (node (node (lf 117110136283269) (lf 3375425) (lf 7231916400593078714404) (lf 117110136283269)) (node (lf 32439150206995) (lf 7084333429808762830864) (lf 32439150206995) (lf 32439150206995)) (node (lf 44535388921869) (lf 12885426216) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 950362887414054962) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 13221798021) (lf 2023543) (lf 8781505937789120135176) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 3359103) (lf 9003056057440805912656) (lf 8191210140627843072142)) (node (lf 33539064487979) (lf 7527136356769936703512) (lf 33539064487979) (lf 33539064487979)) (node (lf 679955) (lf 9371810780636921724982) (lf 679955) (lf 679955))) (node (node (lf 15944059559941) (lf 25770590272) (lf 7674692289463813898254) (lf 15944059559941)) (node (lf 10920940892388331929636) (lf 10940039198) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 96114251527134608856825886) (lf 864793387331960860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 614427) (lf 1004392885984198664) (lf 614427) (lf 614427))) (node (node (lf 114908697059469) (lf 3211559) (lf 792724804620124198) (lf 114908697059469)) (node (lf 91277957943850287122169894) (lf 954875282128011340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 127557510103144) (lf 1876131) (lf 1876131))) (node (node (lf 10671562903) (lf 3539273) (lf 9002947946860493013028) (lf 10671562903)) (node (lf 8929061901273685835922) (lf 7527136352371890192400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130305886871693) (lf 9371756733043346669614) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 1071972722408276028) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 11208417415) (lf 2007273) (lf 747685508469276684) (lf 11208417415)) (node (lf 8265006124671624741008) (lf 878301992559493136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 102816351084699) (lf 139648178307096) (lf 102816351084699) (lf 102816351084699)) (node (lf 9002984002601856041108) (lf 8265006138411358617658) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 25839664226311) (lf 3227913) (lf 936836693356052500) (lf 25839664226311)) (node (lf 8633913991695749628042) (lf 13087653934) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551866543) (lf 954873077803057180) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056347) (lf 1098994316682887176) (lf 2056347) (lf 2056347))) (node (node (lf 114910844690577) (lf 3178801) (lf 846773497706807344) (lf 114910844690577)) (node (lf 105015105904783) (lf 1144037463741677664) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 950367284521107492) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520954929289) (lf 3473749) (lf 8707709970787567370278) (lf 88520954929289)) (node (lf 12148170917) (lf 810731499300290584) (lf 12148170917) (lf 12148170917)) (node (lf 61028197556295) (lf 8265060175009817395246) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676941) (lf 720654014831771656) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1204359) (lf 1144045712428351662) (lf 6494001586253917896712) (lf 1204359)) (node (lf 12550660251) (lf 3162467) (lf 7231970450385677025328) (lf 12550660251)) (node (lf 12819292339) (lf 10200875032) (lf 12819292339) (lf 12819292339)) (node (lf 44535523156041) (lf 7379562419573154644020) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 84122371432581) (lf 16443613405) (lf 9002857861673805905932) (lf 84122371432581)) (node (lf 1026919682161262724) (lf 10939990040) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12685107381) (lf 327708) (lf 12685107381) (lf 12685107381)) (node (lf 2023623) (lf 8265096213702441074752) (lf 2023623) (lf 2023623))) (node (node (lf 96217938911367) (lf 3178773) (lf 7674638249566820237332) (lf 96217938911367)) (node (lf 15906349197) (lf 1144021519950659638) (lf 15906349197) (lf 15906349197)) (node (lf 12953575601) (lf 1144001175226744862) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 950350790772703252) (lf 1827023) (lf 1827023))) (node (node (lf 15944596496403) (lf 3522871) (lf 1044949473497514064) (lf 15944596496403)) (node (lf 1369121227842846736) (lf 7084261372214724771856) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8560226109437932765320) (lf 1008906378532012072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 950357389318963242) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 2483200005) (lf 2007283) (lf 8781442887394336833544) (lf 2483200005)) (node (lf 10551960982613777367054) (lf 3342703) (lf 8707718990081450033212) (lf 10551960982613777367054)) (node (lf 12953510041) (lf 9371756720948718764056) (lf 12953510041) (lf 12953510041)) (node (lf 123709085573265) (lf 139650057355316) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 9597722763) (lf 140204578824383) (lf 6936723447322287325198) (lf 9597722763)) (node (lf 1035927981061849222) (lf 1335324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956063) (lf 927840484519739420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843417) (lf 9371900865823608832078) (lf 1843417) (lf 1843417))) (node (node (lf 44533509398543) (lf 3408159) (lf 9002947938064399990804) (lf 44533509398543)) (node (lf 61027123601455) (lf 954870336271843392) (lf 61027123601455) (lf 61027123601455)) (node (lf 46734412128261) (lf 7084369466302363254814) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 116009886548010) (lf 876647) (lf 876647))) (node (node (lf 7822230218758660702340) (lf 3522881) (lf 9002803831672416895012) (lf 7822230218758660702340)) (node (lf 92487031319405306755432466) (lf 98965710602256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162573) (lf 13690830888) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 1071972721737187378) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2617319431) (lf 2089207) (lf 8781587002582412951560) (lf 2617319431)) (node (lf 123705863954585) (lf 3473791) (lf 123705863954585) (lf 123705863954585)) (node (lf 94902964506261946789871642) (lf 7600959361861928157208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728659) (lf 112162400469046) (lf 1728659) (lf 1728659))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9002857862773317533710) (lf 9887797112474035109892)) (node (lf 58827831894059) (lf 107214463729704) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405471) (lf 954865381221548060) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 950357387037261832) (lf 1810643) (lf 1810643))) (node (node (lf 97317584773263) (lf 3326247) (lf 882796797167697958) (lf 97317584773263)) (node (lf 105015240155307) (lf 13691805772) (lf 105015240155307) (lf 105015240155307)) (node (lf 1630279) (lf 105563719991326) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 130856044986478) (lf 1990891) (lf 1990891))) (node (node (lf 12282159251) (lf 3457357) (lf 6936768496512700645414) (lf 12282159251)) (node (lf 64325524299827) (lf 9371810759746200797200) (lf 64325524299827) (lf 64325524299827)) (node (lf 130306960629957) (lf 100067235512366) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 950367286265937982) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 13745036271623) (lf 2056315) (lf 6936714439023520940044) (lf 13745036271623)) (node (lf 352291) (lf 918841536031588368) (lf 352291) (lf 352291)) (node (lf 9224227824150620029082) (lf 900806791724777500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729111) (lf 112162668904506) (lf 729111) (lf 729111))) (node (node (lf 43433863553039) (lf 3178765) (lf 6125057704176870785044) (lf 43433863553039)) (node (lf 15906250923) (lf 918841538447507508) (lf 15906250923) (lf 15906250923)) (node (lf 140200551833759) (lf 13690830876) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 950340894765252622) (lf 6510321741) (lf 6510321741))) (node (node (lf 7674638256168252850316) (lf 3309873) (lf 1098975076840013872) (lf 7674638256168252850316)) (node (lf 131404458746023) (lf 83572547584016) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877768) (lf 918829986595848232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1071972720797663268) (lf 16443580645) (lf 16443580645))) (node (node (lf 10805780629) (lf 3424599) (lf 8707718977986822127654) (lf 10805780629)) (node (lf 134702322573477) (lf 918817891967795224) (lf 134702322573477) (lf 134702322573477)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61029808201775) (lf 7674485120582419595272) (lf 61029808201775) (lf 61029808201775)))))))
set_option maxRecDepth 524288 in
private def p40235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416405a85c30ee623a696082e491b740cc3c682830636412446d844f08ae41041ff92cd002e0a7a46dc40911b5125681983fd20764ae4199849500e63ffa46dc31d1fea0c6c824903304fe1e3414e83fd20760a0c14f801300a6402424a851725c1125681983fd20760a0c19692b9066a0af43d5905e853b0a0c1ec92d5092a113c14e829f002e236c83088e9259a0c1418d90412066115c82448db87b20a0c14e829f00a640240278ff50062005c98190590a5a4b5424a844f07fa1ddc1f283eb208241241e7830106364bc4819905d1afe02d42e182e5259e4b1214ed2d5092a0a0c3c4890720660a747fa83192092115c9849040853b1e24483903307fa41743c690611afe0a743b4874f07b24c0c82c852d25aa0a0c01e80b50b861fa45158a2f11b6238c4b289c705ca151419692b90cc2198c15e9009003e0702984c44f07b2114c82a841f07a20f3c414819520c20fac804530791da28d2982ca5112a94b5613f9033060a241e474890720c112561ec83fd20760a0c96a8789053e0c6c18e8305002e014c8248ff5206640241f583dd044e4184820882907a64bc4974896511b626a424a52d587b24c0c82c852d0506417447490610ee235fc483903325aa0a7c018804f00a63fd480480b50b864b1496782e6a5ab23a48308907206635fc82e877107b24c0c82c83fd05061d4c96a8ff5063241241ef83eb2082402493d925d14564bc446d896525d14b5605a85c325a94c0e14180570f1e0a7a980c77125ff170c3f54d7f91d2418482e87c72066241e82e83d907fa40ec1418301060641247fa83df07d641048048053032a0a7c3a987830f1e49741ea905b20b2179c210841f05d6170c813890720a923a682e83d907fa40ec141878d053e005c00d8031009e015c0298ff520b2179c80485c311d21f0c3e287c720be40cc180904907ba410441492cd07a61d9c23782eb08421e7c82a902720b6241e16583371afd23a682e87730b8614b41ec82830fd228bc51988e311d2271c4838545034e069406f80b520660c0482483dd208220a41e9844318cd4bf615680631ffd4bee450905ca5f3238c4ac52f79142418297ac1ff20254bce29980750c221ea42b747d58f8e0b8a3e9c7d30faa1be2978d03320764ae4198842f20a94bbe1ce92ed92aa29444bb52eb92ee0e7a24ac51709294ba697482e31fea1f1c18e905ca5d302d417052e792ae4b965298966907320e44c18a5114854b8e0c583b891cb23944c452e1844e02d424882e1259e26a296fc53100ae1e3c2ac52dd8a62015c3c7855a924b23a449252cf94a22592963c95714a626122f6c2810016016c1de8411057d179e2f686e10bcd0ff61418311061a0c3c17c905d20923fd481992cf07fa41643c792c7053d4b6e00f8569037e1b142d152d9849609ba963c3fd20b21e3c188905d061a41241878ff505f240cc96787c707b2101c80492c707ee410296bca0f120d4b1e01c82270a6202d413f845703160b9c4b288db11fe247c06f81ab0b6a19842ae43fd861e3fd417c9033016a0c4482e87c704fe0c3482487730b864b1c1fe904108ae4b5696082e687fb00f429683fd07fe402483082270cc6037c2a292d392064b4652689c6a58f0c3c7fa803d062241742e187730a5a0c3482482f920664b3c05a87c704fe0a0c14f87530f1a41843f58a2b145e236c4718965138e0b9c2a2844f08ae198c82092c720114b3e05a87c704fe0a0c00b803100ae0a640299059201214b43b985c3044e037c47f890311b6238c4b289c705ce151422784570cc6410483092cd90520f52965ca4d12994b263ba803f052d4b1e0ca83d4a58b23fc4e180df034e1512961c8e314421d32960c7e912ca294451552bf84fe018c1a282aca57b244482bca59127940fe3c388a6825f1a2c4a08a4f13fd04b6096801d025d40e680d904907ce402281ad039206a2f8c30f8be6a0732f8475386231d5140d631686271d6540c602f8795055940b6816903120720d2c81f5031866a0cc482b502da05a40d419f90308baf1f4429a85d70ece203c2d952bb81921f5c17b49d59482275295cd02720760cbc81952b78046004c3c5855aa56b0e5c61552b38e3a196435a86a4a03b0b2c161901ca5631c7435f8730a55f1c7431b85ad0c294a2e38f928aa37b46f42dd91b88b1f163c2c186a4a55b1f7440d52ab91822072954d2a3102d225e44b88950ecd4a9e93b82590b4b0874017459f8b4a1a3c2cf52a58a6219bc3c5855ca5471f6c3ec86f8a543284c3ddca5513e51ee63dd87370f714a7e3828667045a4a764fa929b949e24d294cc701045a1c9c94bc93314aa284a94ac5a90b8d4a4e430885d11161d9a477c8ef13d14a463cf8818a51f1c7c2b285ad0c6a1852946c88d05d6128c240528b8aca1862944c565250f1c7431d8614a50b224c46352838e3a1904385872ca5032234457481f8fba0bda40ec81f0eb2207293fc1f124fb24f452c892693db251450d8a60938b085c246846288fb271452989ec88f711f437b847aa4f71f1c3f352798f261f34402527783ba086c12c527587020b02939c71b0422499a938c7ef0fea1d9a937c21f04a549b6256926b8766106a934c3b309120fc2933c4b724cb074c11d52638dfe18bc2e352618182031437c525f84fe0d2c22982e2a4bb06541e9525b84f60a4a92cc04d01dd) (ReplayFast.packedGroup 6 0x1e4439f879920aa0024031905f1ffe0b9481987dd06f6032417b844f08d6412428884d5116620626bcd02720760a246bc83cf07a620a4830818720361de4227827b263a40cc237846b20aa412428883e926b20a4298ec96512aa0b8c170873f00120ab2974c44f08de4ba482a5315889e061c80d827b0faa40cc237846b263a41526bcc96520760a240c3901b04f6005c016818503320654804803f1af24d741e88753104620b441490610ef20fb414a894d129e293451e8a2f1246291c9af936320920c2498a53658b6a1fa29b1c18720360fb43bc9363262b417498a87eaa6c7061c80d83ed007e3bac777830b1fea089c0d586610cc64d8682c829d0ab94d7e0c3901b007e09ec1f68779052a253c51e8a4712ca40cc17280b51fea4d7c19188db10754d7e0c3901b007e09ec1f68779052a25345268a2f063e49ea9aec44f030e406c804803f04f60b8c819846f08d6415482490390a220a3c9adc94b14a625e41ce4d79830e406c0ca9009007e25944aa9027207609ec39c873f05560ab400480631ffe35e4227934f206611bc2359055209240e4288829526b3253452689ad09254d3e13d82e09af31ce40c3901b032a402401f81970332009481d828904f63bbc1e8882920c20fb414a894d149a26b49a7905d1af236249a890330f9a417c1c1905508a612b426190491b1634442938252a69f1f0c3e3934f26af0bdc819535186ee0c2c82a83091fea4124113851109314d3e3e387c520660dec82f534b830e406c13d84110842409c16182aa886302d40c3901b0076415413d894908620b9417087390f8e113c229845924b60a5c82e904920820f6418a828920760b44161905b204e1e9421082bf003e0f3a218c949030e406c01d827b08620a5c99fc7790ede4c069a3906091bf0fec211819707a510c6218902712ce237c4ab8a2b12920b6c0c3901b0076034c82a8eeb1dde0f6499f905d064a0ca43e3877524b60b1c82d8525269641841f183ed2602410480490590a621e0402a88730fd616d42ac858f084607d4226534ba04e061c80d894900761dd49a5925aa67f0f640c3901b04f64cfc830934f24b61cdc155841108264104144882924ba0f442519038a69f061c80d934b858e4d1e43b905aa6871adc352533f830e406c3bc83e924b641241618315207510c64a48187203600ec7758eef050a4cfc82d87a52686410421883d9268e4d2c82c934f20ba4d4483083ed2012108415f925d00ee01e49aac82b26a721ec352535190521df43e088750b3a14cc938534f8a5a061c80d803b1456270c3e385c32602150483085710efe1f029a5d34b26814d3633781c0a6971e041ec87a5050a061c80d8eeb1dde0fb48048421057e497403b882b2693163c3e05347830e406c3ba87790ef641748309059105214c493844318f4a0a140c3901b04f63bac77782970ed21de43bd906120b21f04437858f086201dc15f5343a67e416c4a48187203600ec13d9343268b0a5c3bc9340a6874cfc82d818720360f8c9a0c87720c14cfe5158949030e406c01d827b0ede496c14b82d12076292c18a927ba4f6417299bd33720b14cf603c82bea6771084142882910e20f4c00f8197057e4ce63d786a4a66f061c80d83e107c64024830933580aa4a92525c3d9050a061c80d904920720f6c1f4904120c21084414925c91db23b4525422384460884017533384fe114c28892e0a66309fc4aa8965055a0024172490194a62402997c7eb20b94cb64468482a6571f3482f53298ebe206246cc8d900214c9e09b839aa64b0cfc1ce5323844211fa990c17d026e2efa98fc82920c14c7682492e98a22124a776ca4d13593ba612590129493093c09348e984fa0cb415582ad0826018c82a83771ffd238e5268a2e87474bb41d148db8cc2198c82c85df8a62174e2f0855c8b8314b43bb86630a891256293901287fb1adc33a429d8bbe174c37c418791d2412446d9061092a005c018804f1fea015c82c8053030e40220c4ca511305061e3318777044e0a741fe903b05063bb477481870932125c288844f20aa0624458818b20820fdc20f83ce83130a0c411882720820fdc20f83d2830f198c3bb852d135a238c49089c7148a06ac0d685430a8a20ec0c381890d6617042dc88250db628340f888f191e224ba24ac8e911b6125445448b1907606ac4928a48892b22c480488e92092236c830829d05061e2414f830507ee40cc24a904104fe115c413818b077e4ba498dc987149a25a298ac83b0b6a4c52483c907130522c61418407053e1e24458531986fe4152458c8db11d222a645486e311614c5e0ff844ca62b1984331855d20b14c4e03a86a4a62314c42ae530f80f21a92986c79f0f814c2e41d930993924bc651e8a46920f29444d448e98802236c830930320b21ddc483878920ba0c647fa8301206612543e3827f016a170c474490791b6418498190590eee14b4141829f06020c6418d803100a640cc24a8ff520ba402413f80b50f8e170c33182e50a8a259452889c291b7236c483830120914b5603982bca58b0e84960c90114a625e26bfc2b9057600743ac82f6920f236c181878d060a0a0c6bf8ff520ba0a7402b829900a641642f390090b86089c65e48db8f1a0ff414188db120e0c9c0278d7f88120a7a483d03311b641743e3849504fe102c18c93031fea)) (q (ReplayFast.packedGroup 6 0x4d5e1a1845305c60b8439f800905614d360c3901b04f61de41ec803f052e25345268a2f004a005c809816b05fa03bc81983170b6a4174997c7c70fd54bf698c8187203609ec1fd90610ef20f641fc9009007e0a5c4a78a3d124625345268903145e2524528896507ea41241448eeb1dde3fd4113934d204e4bf4163905b087a0f5c00b802d030a065c0d586610cc6416499787810ab6163c3d08766a65f1d4499785b50ab94d3617a828908420f5c00f82b906d20d941ae905f20aa497c81952fd9fea0fe480483f52092089c98c8187203609ec1fd90610ef20f6401f8297129a2934481894914a2255417a8289269a4d5c97e879920be0d8c17b8025087a0f5a97ec289030e406c13d92fd05ee009406483d71ffe104403182aea5fb061c80d827b065a0d8497e53579fea25944aa9049030e406c13d9033016a036c099935705ca4c7439f8453257e41547ff93638a3e0dac1d75357a0660cb41a1905526a3147c1d7534d9fea0fe480483f52092089c98c8187203609ec1fd90610ef20f6401f8297129e28f4491894d149a26b44818a2f129229444b2895505ea1f0c99785b5269a036c099935120660b941a3905f26ab1f4419453518932143c17783aea69b1d843a88187203600fc144827b0012003405a81ab2066198433187dd20b2417c2ae8799002e0abc20883d6a65f1f0c0c3901b0ef2037c05a90330fae4cba98cc3fb20c20f641fc88db20114c562b4802e91b7208c0c3901b04f61de401f8297129e28f4523883689ab208c0c3901b0ef220da17ac289030e406c7758eef2076135416182d1204e416c21087a5057e007c03c807705ea4d541eb45d58a5a198c2a142f5a076061c80d84d50586409c210828905a2416c3d282bf00e63ffc03b80790046007c15d832d04f63bac777844f26aa0f4c1ec83f907f64024830803f0ef21754819829705ea25244a6876714a229343be8965135a4c5482e45d584f602ec1708969149a253414b44d5a0760a2426a84210baa113c98c903311b60afc0c3901b0eb61eac3d2905f20b61dbc9ab48db889e3bac7778013003e01e403b807311b63ffc4158829078e1a949a89060a63340ec26a85d526320cb41b8846b269a415298cc42105124c6446d82b8a6af0a240c3901b04f60cd43e682e312d229344a6829105260f6401f925d2011236e22784210512061c80d801f00e60f4c7ff83d907ea412446d8949129625345288a53149a25944bc89ad26ae40cc199935b81764d3a9abc46f20aa0cf428893150736417409b830b1fe94c66227842105123bac777875b079a20ac41483c705824184009807900ee01cc3528fff26a240cc235846f2092415419e9318a6a3061c80d877904f60ccc05d82e112d229344a6829107da402410181b88bab135421082890baa4d443ad82baa6a30a2421083d7003e0ae2990c2890eb21d7c160801f07ad175681d84d508421754144935b26a2007c03983cf1ffe0fd482488db129229444b29357264240ca9add03b09aa10842ea8289030e406c13d875b0f4a0f4482d932107b20fd43b790330522412498c894920aa29441be89651ffe4d5e05d92b8a6a313542108289057d497e3e6925ea64340ec26a84210baa0dcc1b8905526424d3698c9048a64340ec7ff8289030e406c1fa83d1079e20a40ca906120120c1c1f693211fe94c6646d851126b54ba6113934aa573061c80d827b05ca4d3c3e684532632417a2eac289065a175493dc01d004a0b043ad83d68bab0cb414485d50582007c03983d71ffe1d7c19993568bab0cb43ac87ab05ee417c19a903289ab40ec144902709aa0cb419c92b906760cdc7ff905f20aa03243ee846f05ed13568138289030e406c13d8eeb1dde1354528894911b641241fa8d79052600c40008003008600fc01d905920123fd429881950372070410181f503fe19b493d8753105a20ac93086a5005e15a403a85590baa1be42368225079e107c12b527b832a0a240c3901b04f649741ea8411089e11ac154903312ae4b941704d79830e406c3bc9061030e406c46fc77525f5236e0c3901b04f6121c46d906107f6237c82e877505220a4c81c8031008606549a6905891bf0a2441488df07f6061c80d827b1dd63bbc3c285d3051e0a4c81c877b0ede497482c905b084a14c402a866f0b1e156a2e9c785030e406c0188043007e00ec82c90091fea14c433785d291b709ec3bc83e905211356813903b0512061c80d827b12aa259426a8d7907b20fe41fa83fb20124124830803f051e25345268a2f25d24d44819927b030e406c13d803f051e253c51e8a470ef2236c1728745106d236e0c3901b0ef209ec00480b5055a3fd43a087951076416c331877d20b2014446d527b830e406c3bc927aa6a3061c80d827b007e0a3c4a68a4d145e1de49a887dd0fae4d7a9a8c187203609ec81d9049007e0a3c4a68a4d135a240c9b18ff5044e4d2c7ff80c905ee4d441955363830e406c13d903b007e0a3c4a78a3d148e25345268a2f1296294c4bc877901860bdc185905d26be0de41bd90551ffe1444031839b055a04cc39f87410fd620ec2da866301de014482c535fa0ba417c9aec7c50fcd4d2e059813701b54ba60c3901b04f640ec804803f051e253452689ad204e113c98e92e9206513564d9896512aa0a240c3901b04f610449a5841f0552) (q (ReplayFast.packedGroup 6 0xc4021803f00761dd43bc905920123fd482e90610bc24a92774c0cd0df1291e1b6932b148d292e144927a948f061c80d827b065a0dac17280bb1ffd272e196835d084a40ca4d6ceed1299236e144842f0f4a0d9415d43c98f9a0f223f5d05f1ffe19b63e6834d01760b92335c3670f4a4b52229c063068a09ec33582ad0e6e1cfc148847708a519ae13d895512ae2944529894912ce0a4439c84528abb049c03886a489ab28f44d7447188e20934281445381760d1417243c9868e1e6499843c58f32200a17ac24b0a0506ae3848674830b01e415e40b185ea4d341e280b10842409c20f905508a6104417a8185079240cc0c390392012412422781ab129a29344d682fd1fea11ae11384968357061c80d9009007e40e413d81aa8793061c80d9009007e40e4824827b08d629444a481ab852e06ac3bc9300830b0f1482480b10842409c20f905508220bd40c3901b04f60f2417f831720663fd41a1818508d511e638888aa88d725544b29356884b061c80d827b24be0b8482f80bb06de3ffa1fcc7c50fd50f260c3901b0512114c05883c10846107c1e48421204e0f1482e846b129229444aa83f91fea00ec13d84112092259482a93572066254450789cb0eea10947758eef05e211e41a78fff09aa198421890590a6201543359313005d13560c3901b04f602c420883c5209211ac4a48a5112ca1084813841f20aa25549ab903308a60bac178828905ea0f041e483f91fea25345268903149613542da85c320b214c402a855d0aae00bc3c092da89ab061c80d803b01c204cc1d74479830e406c13d80b108220f14824905d08d6252452889650842409c20f905512aa4d5c819845308f20f041e483f91fea00ec4a88a0f139625345268903145e1dd426a8a4b0cda41642e180df00121fac41dc73f056119b602a81c089ab061c80d803b20ba1dd4330843120b219bc33688ae88d7061c80d80b108a60f241e0846b00760fe47fa446b878a41240c3901b0eea09ec14b81ab07d24c02218c52d0b8615121fcc04d25ea06e21e2c0b10842107c229844f05ea11ac819831520ba0f141898ff4878b061c80d827b20aa409c1a187d512ca061652884308163061c80d8185263e41843bc8453089e0bd414480b11fea00ec1e2904907ea11ac23485252066415446d92cd07da402497a844c878b061c80d80b11fea00ec0c2931f20c21de4229844f051209ec98c8297129a253c5268a3d135a291c24b82271496402433083f924ba208c41d40b1878a41740c3901b030a4c7c830877908a6113c17a828904f60c4c17e904920664c643e384d5052e25244a68a51149a259451787d505ce1fac19688db016202ec2da90551ffe055407780131dd2049a26ac3c520ba0bd417e90330f8e061498f90610626412498c818720361de4229844f051209ec001803f05ce40244b483f924ba293441184d488ef4b3c4a443c5830e406c0c2931f20c21de4229844f05ea0a2413d9317078a11b423b8471209240cc82a931911b64d8414b894914a2259417080b526754d860c3901b00764cea98fc28907f620a41e948db86920d0c46d8fff00e6409a98bc88d08a54bf650789ca9497089c804901307f207fc0de43c588a6113c17a8187203609ec18a82ff062e412424090331fea147c01d80b5078a292c17387390e8a4c5c82d81ab129a293448192fca6330a240c3901b07b20fa498f83d2a5fb061c80d803b05ea4bf41d7813301b54c5e0c3901b00760bd497e83af026621dc06d906112060fa452684d5948a20da1e2c187203600ec17a851f04f625a4526894d148a404c26a83d907f60f1226ac1850512061c1e9844d105207fc830903909a94bf6113900920260fe498b4d79a60a2522525c187203609ec196836d26560b8a1e2d0610ef20a5a0d5c18720361dbc13d82970526292c97e4185830e406c0ca9009007e114c1e28199030a00b400b844f05ea09ec7758eef1af2412481c931920ba4da49b690610f0a223424b89ad149a2534490829703561dec3309360a6db061c80d803f04f61de414b894d129e293451e89ad124606a424881e90a1e11329b4c22726770c5c7fa5319832a061c6bc90392092402400b802508a6113c17a901b04f61dd4964894d149a28bc4d68497044e404c7fa816b05fa03bc81985b5265d35e60c3901b032a402401f8453078a007c22782f5051209ec7758eef1af211ac234903320aa236c96683ed20c2228482e87d512d229344a6829310ee21e482d933b25fb0b1c81352cd830e406c13d8297129229444b287d5062a417246dc32d06860ae48134453830e406c97e828908a60f444149061079e065480483ed11b5114e17a8187203609ec20f842120aa409c229831305f60c547fa903320ba0d0c3e380b508624b3c17244538842409c20f905508224bf41448187203641242299061259a00940ca9009207200fc9a38187203609ec3b78795058e0a5c98c8a511291114e20f905525fa0bd49b49049030e406c1f488310a26384c229903326d70bfc4544d899b1636242458c8ea6d30bd49a6c52920254c660c3901b04f625544b282ab26ae0cb41a89033103e417a97ec18720360fec830877907f2402401f83f520920f6417a828904f60a5c4a48a5112aa259498c92fd269a0f5c208841f08424154813935705fa40ca9b3c0630561) (ReplayFast.packedGroup 6 0xaac1b1903b065a061c80d827b05c640cc1b98fff026e3fd402680c301de0c2c2da905d0eea1fa226bc307092a061c80d827b007e4d1224ac307000e41541b1903b0792412428882ab26b10f2618382ab016241040c3901b04f621dc8308779104e12542019009007e062c1e44495860e0aac1b1903b000e415428a84950946384a183c0b12082061c80d83e320c221dc0589041030e406c1ed904905560d8c81d800720aa0cb413d905b05a21dbc229897b12ee2934528894d12ca0a4c001803b269e3fd4183903288a714541ce400586c640ec00390550a2a0012154c3632076061c80d82c301624104003905508260aac196827b05222524528895513060aa400583b887930a5c1df828d83122522002c2ab06c640ec0039055065a02c48208187203609ec0028fff051a409c1c0837320be40cc3e682e312ce294c4bc83a0851b104c161839b12f629341468eee800b0d8c81d800720aa0cb40589041030e406c13d8005204e104c161806307364bb4154400588a60aac0039055065a02c48208187203600141f09009079225dc4be8a51147a25944d98a6926b640cc1ba905f1176135c11b901303fe09cc39288d4800b0aac1b1903b000e415419680b12082061c80d800520be0dd481980bb269e259c52989790791001613d88bb074225ec4bb8a4d14a225344c38a370ba60a5c00283bf0e8a1d0440144538556114c24a9049079225e452989ab0925174e39b87391005114e0589041030e406c1ed849520910f261b1903b065a0e82155c00720aa02c4820845920660aac1ba905f06e60d8c1e4903b030e406c7fa8fff026e114c82e87c50eea0cb42e9873d874225e45298a2d0fcd174e003905506c6145481d4453a0aa02c4820845920661144212c30920910f2600390550162410422c903308a20c1c82442ab800e4154058904108b240cc228904906c640ec1968187203609ec813841305860f247ff837b20be1e64155895514a2252421283071fe910960c3901b058602c4820827b00760a4414983e30eea4bec83043c986c640ec0c3901b204e0b0c0589041000e4154209845120921164819832d04f6018c154895512ae2944529894911ba0a441db83071fea00ec05982930e7a00421b1c00720aa0cb40589041030e406c13d842520c20f8c3bc882707921164819836106ba0d8c7ff902720be018c2098799056225544ab8a5114a625244c2883b07790f260589041084a4184413818720361de41f1832d04f6114c81983c9204e0d9c2e98fff01760ba44b48a4d129a261c46fc3bf1077001414b43c988a640cc0589041084a4184413818720360f8c0039055065a09ec20983bb131228f44ad896b10763ffc1b7905f0f9a1e641e4483b8176018c41d82e888a702c4820842520c2209c0c3901b07c6001c82a832d04f60d841ae83631ffe409c82f841300c61e641dd92c705610a3639d873704f625644c382ab051a0eea212c18720361094229876f268d10960039055065a02c48208187203609ec39f85d3204e104c4e5905f06c60dbc47490331ffe417422c80630562255c5298967084a237a4e5c0b12082001c82a87c520ba272c22888de93970cb40c3901b04f6174c813873f01624104003905508261f3481983611ffe018c158895714a626143e2905d0e8a0eec1ed88de8ba70d741b4932b2065114e22985d320be0da477590268ba71e4c9a3445388a6417447485d320bd23a60039055065a02c48208187203609ec1b1836906de40cc8138fff0faa104c031896925f20ac22e9c45320ba001c82a832d016241040c3901b04f623a452989670faa40cc1b0835d1ffe409c03184130ba60ac23eac27b08b21f52474c00720aa0cb451c87ea91bf228482447eb9176200a2e9c9591176293451d880288a7174c4509049016241040c3901b07b6001c82a8451065a09ec14b894914a225544b282e3139640cc813836108264d9c7ff43c98562002417440078792001c81943c98792061c80d835f06e240ec1619026800f0f240c3901b04f6001c5268969148e40ec161902706fe0df43f54007879202c4820818720362534510845311be0d941b6902720be0b1c3e6879920b64d0413d83e3104e001c14b48df88a6261c4a683c9030e406c13d903b05860b44813905b06fe0df482f8fff0cda25bc4da8a3526be02c48208187203609ec43b906107c6209c14b800500760efc7fa8457063e4122229c187267e406a1e4c0b12082061c80d827b0792409c1b8837f06fa40cc82f8fff0f9a19b44b4896f149a26d44a68a3505220f8c1ed90612092237c0589041030e406c14883e320c20f84804827b052600c402185d320b241749b292a487930cb40589041030e406c13d88e92066114c82e87750f8e0f241f190611dda0ecc7778a4d12d20b940018009052635e41544eef84f625344ac829300020aa2776c18720361dd413d87d5263a25a45288a4d129225641498001055a3bae3ca934688a73bac22990489dd702c4820818720360f6c1e44453816241040c3901b1dd60f264749033030e406c148845312923ffc52883830792417a003c0070e993bae1f192f691d302c4820837920be1e64474895514a228ac4a4905f016241040c3901b04f60a441f183db20c24124450905d0eea1f143f482930b6a010c99b4291830e406c13d828f0522)))) (q (q (ReplayFast.packedGroup 6 0x4ea24f9c9f314aa24a40f553fb8f061f02084c109021e00ba9fcc1d70ce94fde81d81eaa7eb1c2c31b85e2a7e7191413753f1880611329f7c71b039208ea9f6c7050346416a9f5c2a323bd4fa635293e78b0e02b29f2c19d03d54f8e44588890ecd274e52789d28ccf19540d1905b253a199a9f0c84b08994f7e2218502a7bb1d9c46a885d10f926ae16183ee928b25144d58518a7b7416c4e0d3bf0a3124be497857d1382275a49dc9c112754f6604593d78e0a068c0f5903920b54f560eb825b014608324c3ca4d130d4f4e49a931903d54f4644184c513894b1e39185650c7a4b1a9e7c3950546455a0dac6bb0369061639184ff03094f36074802ea797195433353c981b208c29e3c5a90b9541563599054a78b1c149e1c1a312ad4f0637686a4a77f174c4dc53bd8fa24d6a9ddc5610afd25ce520897306b14ee64f08910a6ff1c1c9bf53398d724ce2474c70511d14ede0d388e8a76b069c11753b392824cac20e48e78022283c47341b590aa06d29d8c77d0ecd4ebe0e481eea75b02140f852658e36134493242918e420a429d5c71b099a4992489c5d312254ea60f5857f13aa24b29cac707272927e650d89f89237270448d53a783d64e9698c891493c329644f053a3911a1284495c84b115507ce49580f1149e24540a641eb83e619fc0f549af8caa1c1435689af03e54e36267938ca7431c349b0c71d04be4d829cfc6d90d9a08ba9ced31913754ce632c9338a73719fc33e841ca4fb196493e539981b2188c0a542ab8cb20aaa9cbc393096a14629cac0d9046947668ec90bd069a479a338c713114d15362a68670a7271c8442f88c487fb1964388885507f94ce64249338a723045413c51e1854647829a7c6ad269d06d632c871103694e3e425887c93d31c4c4564975938225d24ccc719133a266450d8a4f13d2297430086d511794e36151841ca71729044b95389834608ba9c3d03903dd4a6e0f6870701b224ac94d822ca70b06dc0d8802ea7071c8c0f1821f04b14e0610b848d034208ba9bfc0d904594df62d686f8a6f7108420753798e0a068c0e48956a6ef21ac51853758dc61b9423f49678e46259a9b9c71d26c14dc6304812c93eb1b9436e89f48133027c04c802ea6df1c84443886b09ce23129b6c21926d3106c9b3c463132f265c4d1ca5513454d9632a85390cc9265652c8994a6c31b04398535f901a4d6a4feca5913fa1a2a9adc86510d21d9a4dfc9c1137d4d6652f89e79482279a9abc08703e111e642a8478a69f068c0f7534d8e3a135a9a3c49d0a551a76276872311261a7446249c58766271233ac72309f249ba0dac1b50ce94d163d287c0a62712749895341810e07b299dc72326754cfe10d802ea67b1abc31887268d3b1a74351933b89be49ba99cc7110ce906ae32c81aa928f27044a3472f8e16191439753378dee22aa998c94108364cae5278998a63b285498cca4f12554c5e430885d0ecd4c4e44688aaa6031a2c4938a5913f94bee1ef8a59132a106a522ca4d148928b60e684c325ed24f6516893ca5ef1ac438a8219202608ea97ac891111e1d9a96dc65d111e20ba966c34d244d4b1e08b8614a57319643878674a54b196433a527d8a8e19c293dc6590ce1286650d8a18a0bf072435681eea0bb06541e7505b842e122c117505583de40ee11790398ba624a2813c2110392109411d5013a4fa07ba7ffc1c912b502be2b486a4815b02b400980ae9ddf221c38688aa9ddb1e7c775c77d0f81295e40688110ecd291e043857c9477068c474c65511d128e642f8a318e4228c251ac85f0e4213b4518c887118928b652c8a1094431c8c27289f583c6094a279c71d09e5272e10e810904a1255e356865512ad26be4aa8668933f27044cf49ab943626f24d4c6550d5a07240d281ef124e24a452c8a55127a27cc11d86cf0cd1262652c8a56930b04d41164983843e1c8c937847f03ba078c1e9496789e2078c93744f38d721c24398429189e60a42499c71d126525962b285a292b71c6c25882190475256652789f492af19a40f7895593e6295449444e19126217c39084e1118925364f98a55127d24ce35f84d691d319a446fc9f5149e24d411748dd8f3e230a46ac83f108e1d9a41dca1b12891d8e94b822e8ba7295449944d78e1a1cc224ac21124e6109611783c9927a296449843638ac215f2183c6b10e4d0a4e021829285571c3c2a3867285531f7440c42919126061643588c4801f0a143d7933c801b0a14006842d0d4a1ebc0c2400d850a0aec003c861267100163b1875900da0af2001c2ab06c640ec0039055065a02c48208187203609ec18382a9204e000c82d82d10ede0a444a4894b14a2294c4b28983143e25e400283bf001e00349a7903306ea417c3c9874d073a1f14288842520b9001618383632076061c80d800320b60b44148894d149a28bc4a58a5312f225245288a371306259415490270556001c82a832d0162410413d87450e820b8c819837520be200c1ce84b925c60014804400386c640ec1838495000e41541e490490a220aac0589041030e406c26b90090006174c24989a9135e294451e8965146200122e9c27b0e721d1446f4003860e12541e490490552409c1968187203609ec4c48a3d146225ac0028739052e000c01d92b91fea40cc1ba830b20be1f1482e4005860e0aa481380050266) (q (ReplayFast.packedGroup 6 0x8f2a61c78b0aa95306255926ea16703f485954bf8aca184aa5ed3e3114d52ee108822ea97316a44ff54b790ba20baa5ac0510aad52ce3c5855aa96303f411e54af8ac24d72a56c113005d047e2ad87870bd1046e08d811f005d283e0398a0ea95751bc45754a9911a128445754a7927a1c9aa52c8872947217c46154a1879620ba8cfc88710be2054461478f8f1e4c428a6d19f22c20b1c8a6549f93ce285aa4dd49b0cd152769e5949b8f76284c39354998d0e17faa4bc62126b9525626182192829524e36b8238a9231594326548f89562312a46c811101a2352a45c5d30459522638592b0a90f021c0f55485911a22b2a41c679010e14dc2be8687060d4c7698e933ca9031a7c30d468b81b21a2aa3fc4ff04a551f637988aea8f7132c9f7547980a21562a3bc1c901fa07b452cd31914b15036a068668a8eb1af4398547390621992a38c6b3106219e429b9451a8a215f2a37c6f30bd551b602580a6a8d701a4053546989f25192a33c01f0371519644988c4a8c7231446184ab0ff608fc300946193ce250a057c071015d517e0d28956a8bb4f8c37c545b8bc601442ad468b8e0e174c4ed822d0dae171a2d7c5af0ecd0f0e43383c3105d15fe34589d50afd516610f8258a8af011c0535455804a06e252cc94113ca2962a29c8d91291514634381f0a89f1ae499c8849033a49ec0f68537289b1a1c2be460fa546183c2d9544b8aca1852a24d3e31155511e0e681f0a88b15842ff5443a04e029a0efc1e503bd510635f872ca87f07241088238a87b227437c543b8d1207b2a1cc9df13ed50de2808a38a86b28045305433942a4c6435881eea8630774017542f84a2087c282542d81a200baa15c78b0ab150a635f8734a84f16a42ff54258dae17faa11c1dd033550863f288a8a83f221c46352c98e0e068c964541d91ce2812a0dc86b1189506635e872ca82f1e042ac540d92aa07b29dbc7090d6a1cb29c6c88711854d762d485fca67b1c04a095333a4f64a940db8558a5c701542ac5031a0620372970c95527954b2629c93cb13f623c49a752a78e161cb294fc1cd269d4a663829413142a49d698c934ea06323844815027808e012c339501d80de1a926bfc55124f529ae3c2878710fa1a7c2cd41df83be00ba534c5c50bfa27844ec4a598e2e503252ac705276d28ee38d90268baf1c1451d40c5818a175a2f6c2850bd9294e13f92e094a31c8c9534a4f8caa4a7a526c7152531290642c938c93531c6c4d447eb8f261faa51fc331266528f638a933c85271dec1494a37850e35fa514c76b26b910c63b98430944b0b2480e4a2385024b8a50fc2cd2061286e13d92c8847b1c6c11e4a0f850a49d21dec28107790eee14083ba877f0a041df43b985020ee2156c27d05590ac613e82b085cb09fc17242e184fe0b82173c27f05cd0b8e13f82e285d309fc17445418a5a15022a1c52d0a8515162968544852f09ec14b45ff8e2e17fa334c6550cd1199632a866484831c6c12042398e3608e211fc71b047d22f638c88bc8c0b1c5c30246038e2e180a2fec7170bf9180638b8600852b09ec14a428f84f60a3a500ca1b1401246650d89189273286c49c48e1949a2382490ca4d124123de52688f69297294c4a540679482019a4efca4113bd245e520891692c729044b148eb949e23aa4b0ca4f12c126465278990923b295448e418f94aa063a4edca5513b527fe52c89fe934329644d0497194b225c24dac9b514d528364da8a3e941726d451449cd936a2732487ca0f121d23ee50788fa941328f45344923947a248a3a6ca510e99236652888d8940f294451b49b394a226ca485ca5112151e76512879c8e9b287c3a64a0594461d3236dca0d0db5280e50486da9403282c36d49ff940a1b6a48eca070db51a2e500868a91e7280c34548eb93fe1a2a0c7c91d031d019e4798066802323ac00848e191c20042157c79504fa0abaa0ac1d304771c6c11d54138d621c9e38a8726a7ab0fec414819708460f4a93ec6b70e1e49f2933c71b24cd1536388854c91bb1c8446e472f8e3a1cba9c1c6c527a94176144905c89af1c8426b45c180821702336c27f0cd94b5614292d4a5770a1c95d52858e424a1240fc287103d0a7e141829e8aab14c42aa455b8a62156a417c65d105d066e32f819a857f0a1415f42c1850a0b02399c71d0e651cc638e87308e5b1c7439642bd850a0af215dc28505750ae614282b88cf3196433c46738cb219ca33bc6590ced16ce29a85b28aaf14c42ab45598a62156230ac71f0c291cd638e87348adf14cc2b742f7850e0bda30bc71f0c2d184e38f86128c331c7c30c461b8e3e186a465c7211195230e39088c2918f1c84463501b830e406a820c0b120810f5614483d487af0a241eb43d385120f4a1e7c289079d0f4614483d0a4bb0a2492e42578e46095a128c72304a149be391926e84a71c8c12942558e460952462c7211189232639088c8a5b713c49c1486590ca4b6a335c2850cd54a0e35e9282a4ef1c8c93b42598e460962a08c21909564fbaa07c5670d49503611c86d70bfd502e00f81bea8130734183c6b10e2a07c498e8306a80f16b42f452f783924bdaa02c0450149500e0b980ac8a9b1964428854c91bb21a446e5401910e06129ffc71f0aca1a929fec9a3127d272e39189ca938f162435248e38fd2238c4e353a98ac2) (ReplayFast.packedGroup 6 0x58562ee956eabf31c7c39180bf2bf1584e38f871d0bba05a432656118f9a0b92afcc1512bf1583e3c987b6ac1b018c1a99606ac1713142658d12ac131e7c38f87210fa2205ab03c7990559581638f87211039580e064881eac030844380822cabff112413955fd942253de35494f6abf736d46d886211b5d257e3db8a0b12bd57e60348128abef1eac96a55f5881222baaf9c03b051d106623b82e4882f10643448416abe31b0c36380aaabdf01e40398614ab1b1e4cac65063816a418aac6c76f2b1a57b2a71c7d10f561824a7155ed8076496aaf5c58d25bd418e3e68335073e418c17252ed80c61e5419c839f25da0ab239bc7370e7e1fa247ec9cd11f91cbe36082690e5d2d662b086250bfd2d5e5ac8b57005d57a641483d2ab5b01140a895ac9d533aa475386251d653aa6310862b1d51579e35c8711109249eaa2ec71328b957962c887810096156aa6fc62329bd578e334929d26fd19963558664abc31df43c2887c927b19ec3438727127a08ea0d9c1e309ca098412b409f8d76027c0d9820cabbf0bdc061832aabbb012c3c085910ab1576e1eb840eab6f1c443899310a03f1e1c3c588a8a02f16f42ba8ea6a02b405c16882cb05aa405280bd01705a60b1c80f5017ab6e405aaecc01701dd575e5dd80d91bf147ae5d88c9f1b8a370c6df862f034e526a821d04305a60b1c8105043a3d60b1482155d5808e02aaae9c615103506560ca83d6aba31334aad55cf858e0b2c8da55cd8486031c09355cb83fa0292ae4c02100464d6aae3c1330749526e354949aab8b097412955c386ea0aeaa8dc6a92a3557062468a54ab7f03640a755bd8c6e1cb2addc26b2699547ea8f893ea07f1c44428903f24f556e649485d3045556de16691a6ab6b0734ab8c6b12ae1283e02681c0846b1eac507422b84561b3c11a55b38c021b2c39355b189da1692ad7c0512b5b02fc07755ab810e5662ad4c0c301dd569e3ae876110355436a868a128da3250c4f389410e3603f42b088eb0da217faa45c93f01b21c1ca45559fa4f6567c95255a58a4e1cc2ad1d27111595686952927b032a567e02a81b8ab3b1b8c3728480ab371c44952559981b218b40a442ab8d6e0aaaacbc88d0df1565635b85a2a2e30ccc1a09170a2cb0ce48b245a5ab0a0424ac2825704aa07842d25593a6b62322085c10b022200baac8d2f526bf23149af88c6aa6f18c4a9b558f8ea60f42ac6c7b72b17282c4a9558984c2137c2955541942a4cf2089c56d022618528c0d1812a820f841ee9148a30343c48c083e7228d561e9fe8462ab0b086c0ee8252ab071c4c989558190b2106aabfc3df08355366a6c8540a847086ca11557d89be0952aaec1a12ab955ee3548701127e415c2e987bb142208b49e585bd0e4d55e638994f4aaef1c4cabac7f9115955ce19d88bca8431aa4382862f01b21c9c5268a130dae276c3dd85cb284219a2a89c0d72a2555c60d08701270f4e1c9c0556f8c121932ab6c04501dd55ae31095698b521802ab3d54329295596175847aaac7223423f55618de6231aaafc22107a534b60e681c91a594bee97d8926aabb1c144ab543183c250c2aa3c70b2a8d41ae06c906aaab7068c35682112025556631f8732aaaf4cec349934caa93221caa45555839a072463e555389d2554608a8256aa9f13b4462554d8d7a191c39a457f8e2e15842bf53c38e0a07349e1554b84224fbaaa4c8ab0a3628c2aa3c6450e6555162d986f8aa8720ec4ce5509aa120902332c7030a721992aa0d0f307b643a2809c1d320265052a3bc56128ed54fe334899307e1502e96589029bb3004ca054d219a42134c2648d3c9a4334842658dd89a4754f426284d11a4554f626684c1099e354aa9dc1c920264fbaa9cc055262154de0438306a8ef021ca3b45fb8bf622f2a9ac7030cd1164e2c985850d4954ce3d187a10d4954a637e8668aa4f26b49f1550d93b6172a4d6c77f2a1912664d68498a5cb54a497283df2a4d54c639187210a1954be0e681eeaa534654a949186aa5b14e49e5552b81760ccc170552987b6454aa93c3e9228d4b968c083e3229127e626e82eb0901264e4fc8992932f07341d984c510b24f444cb841aa0c74b944bc4ff7a0c63fdc0a090acaa4b4a5ca5d5523a9fe166aa90c1a103dd547e2e98230aa3b08bc49c89a6aa3724f4a7b41c3810a07aa0dec1c3002e06f2a8cd057299d545e93a8940930b072410886ad03461c14a06866913e227ec82b893b130a08e2a8ac9ff126150864189420929b08ec4a68668aa27036406a95118a822734008550f8c2a4ab2a86c77d1151542e304864eaa13518430155078dc21cb2a82c1a503dd540e4ca8926aa0301b4a0254ff80964c42a7ec5350df153ee0808238a9f302240a654f189a653c2a7bc6fd0e4d53d64189312a9e71334a78c0fb047d53be263823ca9db148451c54eb839206940f78957124e1b3c82b9264a9d31fec3d854e78f0a53963e88766a9c70e0440d549381fa524c30054e18dae172aa6fc0fd0291537607e8238a8f70864a3d54db810a5022a6cc9cd12a5535e407880b0ecd5356952927b114e06cca69c7870ab1534629c81a7149d532e46188c50ff612aca658602a99f084493254cd842208eaa1cc56f0d49199633294390b99532e4f589470479532629b85eaa98f24c482b89e12933526411c54c5a0ae))) (q (ReplayFast.packedGroup 6 0xe646e257018f0e1552b7fc5650c7a2aea429c853108a1d9ab7ec5a712395bee08094caadf31af4b7356f7847e5184b7847e18fc216ca94ac62325295bd61cb814aade749142e19096ade3188c2ff41ab8d6a06aab63c68526b9548e35e85650c76167298ac5332629291e3168a4692cb18ec2b286bd2a462592480c7870efa166a0efc1df2d8e4ffa47ac90111e95bbe43584fd11955bb695e814aadd31c6cb7456eb90d6230ab74c5a901fa188cb4b82390d02247449f56e78c761cb2b72c5a915595b8e25f84b71cd55b8647d8090adbf380c1c98dc4a663239c4ae50138392404ca0a83dd26615b7631e928aadb7013cb5b56d9800e0afa814c75d0a661d8429a9028adaf02fcb6ac069024d1e3e02b878eada723ac50156d1a03e1552b67c4072d9b014c14f446784fe0a0423356cb817e049ab64d05d25c95b1e436886724e15b1615c82bb00ee001a2e6c283050e0c822e4c5c90d961732a0bc58b282d5b0e3c4829eacb303f42ff4bc3acb2132c2688bc2ad8301a4052541b89ce506a483c90709215afe21783d6ad7b1e2c0289310ad7721ac46454ad821a52b2b5cc2f109015ade3c6829ead6b221c45656b385d60e2ab58c6f50c295abe263963aad5b01f418356ab8c423a72b54cb17163600baa48c5a12922167ab53c0fd29955a963c395388b6315942d856a380da02a2b50c6170c361594328569f810e51c2b4ec0fb04795a6e2758a38ad33004c00a812692cb1af431d8964ad2f16a407e823928c217fab4ac4fd26ed5a4e299865b0d49038e07180e7005d04461b48365119501ee08882b300f5066e0ea819a9dbb3b7415f5243a43e48a4331911a959744bc91c8663248515a691f92390b7648ea03dc56900f52aee2d1859d0f024c4255cc069008a02a2556c6550e06247204bcab9157600ba04acaad155600ba000c0950002025a564cac9159600ba04ec1d9013a0832937c4f524dd5a46443850111895a3e31e944aac6b12cc2568cd4ac4b078c27d8256aa5b1c0ca9655cb850a5892a90c2852c694bb616592eca7931c1c9e454f3839a5482307c6e10c1d29ae3be8a6a9dbb0a1476e4d4989723522a5dc0472b95526e37e949a9a47074ca794d219a4222cc69149f9893627e232bc7012975063e32b818eacff1c84b3f55c38f56570aadec70b2b7957160eb95c4aaa70984aa9547f83c651fa149c27b052510c601e8430a93b1aa437e949c84bb075c12e565d8d6a5972addc6c12b75510638694408a9b1adc2a6568d911a128423c568b878e2192b44d4ed1265097612e933aa68719649a145fd8c4a15842fe5687a5661ea4305881a8c1f032c3074a698b5229a2b42c21f0e46223438986f8ad07087c12856818b522d62b3fc65b0a661b1c42f86a4acfb186c324567b909622a29fac5310a6a4fd2b3cc6b50e1249ea81ec5350ec214cc3ae863f207a18528d7c70b0e6140f608c88190c2540a640c861aa02b1bdc4564a25a02a40f451291af059e40a2b3bc65b0a6621e443886a4ace316a438c8927125226244fe89db117a17cc2e5447388e61be252ac8310d562952aefd5df06452536382894caa1b21acb3854b1899652c28f2c6ff0c4216a4a8694f6a37714c429980a30d8a167281ed015207a46ec16291e4aceb0864a8d56738d8e196c29988632ce3076c352566f891a085c117566da67a4a5c9c0566b839255c2b34c1a503422aeaa8dd51b047525360d38211129959962479664accf079c3525665834e1c1424a5663a1e20f8c8745661888e2c0ab2fd11922060b0c88745b1821a16c430a565d8e1219ca230c4f728c9117e23086d908bd175e35685d6acb71e7c3ec87669fbb1b0426b4fc99dca3eca2efc0510f0e177a794cf291fba198c7e4565997a6130c5e5565780260054098565585120a1c2415653905e1d9ab28c7e30ecd287e13e8a1e851b0a341df564f82ce540276bc06d0149395e76b8e56ac9b562c3da564b88ee57ca171c7cd05c5592621396478f4a0aeab22c827077d58ee10c93eeac470244b0dc8fb12a13dee3bc963a9dcb3b941678f729de70bbc1768edd2c460afa76bced71de60b3c7bd4ed785a23b5a974c7ab057d3ed601c92e89edb165c0544edd8eba0adc0174e579eda3b741698fb49c831e9415f4d6180da01a41c44d3d8e421c8c69e8e411a92586c6b04e419a7a1c843918d3f1cae132c720441988320a5ab21c66d12d24b2c50d564188ee0a5ab1fc7a500da0afab1ec7c705c93b5e16a8ed6ac7700ec14b56398f560aeab1bc355117638124d8d2d7136137be03982b8976f37bc07e8bb6a4f317d493c4f8b9ee63ecc1618f8aac4300e41139620ac6b1e94b12563380da0af27cac06d05713e163d282bc9ecf3e14b198f6705a23e52b19c2cb05863dea7c2cf6d1f6a0b1c7c25631881222aab17c137074958b609a805d0119344e6898d1f099a368a689c4d3099e344ab15c9ed1179346607f80fb1a3135e66bc960cac531abc7484d538ef2351e41388369a7b1c8c6a384bf097212cc69e4d478e421c8c6a98e490962351a6a9c7210e4612b425b8d52ac4f1bac37487210e46141c28582eb0905589615e962380461d9ab10d2d701b5587e18288ae925712a437486dd1255587664e88cd1941352626884c51a91581e02f9606ac37130c73d56198f560af2b0bc34901760b921cdc5150735) (q (ReplayFast.packedGroup 6 0x45041f0818b10ee459c3bc8827106e290c9788189129e0efc50d917922c547060ed86c52e0d45e622b82ff22a94596228845722d93d1636f86ef1155263643b830d062222a241cc87321de455c4c687a51e8a3d0c43b887b22fe44dc2088421087a45d498183e50316209c8bc980d0eee198c41c498da2ae1e947a28f4321de21cc8a2887710f645fc3bc83ed226e104421091750316209cc0688ed931a23b441b5137801e0afc03b86a4a25b0fb450d4d7982b60eba14acd79052942b6a17850aa15742ac8be9165216d42ae855834106a6455a855d0ad067642aa885c01d002a02a283ad07521de43a416190eaa0eb442c8a4822720e9442e882822720f20b0c83b5105a2ee0b0c8ad5103a20648cc89b83e907b644b2881d103220a474c1f291c0a20b0f741f591c4a207440c88283df221544de919912907c644da919c3ed07ce0f849195811803a0054052580fa43e472416191f08417082c2cc80acb01b209c1de561b806e586c048580b855a002417258098dee0962c03c4bf14756016131954ca833191ca0c580384d24dca9abc6b326ad600637f862f28255ffe0ae97fd84360942135c26b26e55fee4f99320aee3278482b82112ee15fe60ec825b021e09420d4c18b03515246bfa94910ca15fde2b385a08f171e2ca3c57f58d861afc32857f397760e646fa57f1803e009409557e9802a5fa2bf7c013003e070404e57ed879e41740cb820c99fb1bf437f870119f95fae00782bf0f4a1682bf4c0c92f1d586eb0d82929caf5b1415d87a51cad5f9e06482f691fb098499d81c503dd1db63b68579000223f42a057e5ad860c9abf1c0492fc31e0c14f57df809e5f1abeec65f0cb20702a1ec8a528795f6e41483d0ad9b1034b6657d98ed61e542bd87b6afaf081405257d582824042be9c0150255066e0a880bf014a00bcb6a821b03355f4608a92daaf9f0a8c1ac57cd8c26185c2b68126af97012414f57c98072089c06d57c788125adabe2c06306720ab2be1c00728715f0642c841caf7f068451d57bd895259eabddc6872cb14e662d4862301fe18049dc9398af731c4444388a68327064c0dc4d238c5e529c69153598d0217dc48e4605847e08f434386890dae1b64302935911795ede26782a324015ed644988c2af67005c00983d30eb60afabd8c0330ed6170c2bc8540af5f02ec17057ad88de207abd5c3cf07a2007c3ad82c0af531c444249312ab83085cae057a7834654eabd2c1a314755e8e10c84b104795e86435881509fa2322bbac8cd1d915dbe11f823d0cfe5dd2a49c9e120ae524aa7cc39929f154b64a1976f13ce19ec30155298042009c0934d7f909a1ae46bf460f8dea183a535c6c314d55286354952890cf219ca5053218d5654b255cc15115710276362809c949710bc1b8846f14964c8417b544f8e22513a779c2851de5578e38295e2a9ab1c44a6a46d18c4e1b42964c6ad259153ae35694eaa9a31aaca68540d8d5a50324c1d73b13055206a4088c8af3f1ef443e579d8ff622f2bcdc84924f95e665ee9797919a2fbabc9c6292bfb5e4cafe573581fa5cd43005795af1a11fa367c8c5095603f431486cf0cfe19eca3186d72a115e4e3149424af230404367549b834a526aa21c0030ada510abc7c3272d860c82abac88d2ae9433e29a85310bd541a68348141219d5e3632f865d07a55c9eb938836af070404bc1549fa93e17fabc5d28f06de18d2bc4c6b925715e1e0459408a84b278482b80fd047e08f43439424af0b0e5c5e456f581f65bd22d8c63d0b615e0e25d823eaf030e5c6f454fd8cb653f2bbfc7a910355df62f585e70b5a193abbdc5ad0c2d51f63fc88ae8cdf179c2f4866f28f95de63148e62a6fb1c7c9be549381fa524c3438602aeef021c00154ef843253ba31ac5ad0c6a52fa367c8c3118a1fec255976f047a1b3c36b8727293e1802bbac6cf0e4d5dce43584e711915dc62d4949981fa5262bb7c94320ae279c50895b2a9df03eca77576d834a4bdabb5c0af02615da62b586a4aecf1334108941493db27b4120576591062ab2739ce23091a39cabb1d4971c9d5d860d18668aebf034c115575d8986556abadc1a31c495d6600c802b03715d5e42a94a8aeab1e1c9885753833a28b2ba8c05303815d3e1bb8151064155962519564ae9b0bac285542b8ce650ac95256b389de5acab90c71301d61fe4b90574b8a72319aba4c1d3096e08faba3c289050a10daba2c3a902f15d0e42a81aaae83135c3488a30ae7f08440d0953aae7b0b24b03407b8136079403d4d07998e0694683573b85120a1c23d57158c865c52119c0d304655ce603982bea767074c26693ab05464ecab9bc04d03755cd64f5894704715cce3158e90ae63072493f8238a7fb4ff4232572f80d200bab96c0d90a72293a08fc11f0bc95cae2ed94b4ae53011c0dd57278e9a290ab76d6ed04795c961cb814cae4721ac27e88c4ae4316b431c85e8ae3f1dbc14b473b877e1cec14b54b1843252c2b8ec39103015c6e1c98c9eae33034c0bf54af8c3e52ba95ad2b516fd5c5e07585e6ae2b03ac0c15713872e2efa2a8c5512cf123a60ce88e8a98b53144db57118daa1712a63c0fd0b52531c118570f944a327a477c8ef1379509e3109426ae1b12dc723570b8b525bc2b84c63b1d255c1e436940eae0b3b1c0da8e3cadef03f42d496f6ae07) (ReplayFast.packedGroup 6 0x4ed62238e0ea723198c41884870a6e174c9c88d4504220724b0080d308aa391c9c3888d09c24c4c72f8e6d0dca55ec4fc94cd09a6377a9c8c3ad0dfa1c542dc95891c8d16e62e98537042e08b40699387146a397c73685b92ec911562e98657090e084429b86fd0caa1c549c38e5f0b7216f448e84552a354e1e38987f929554dce36185a2a617176cad753098c12207268acd15098e132468f4d159a2a134c6d552858f1a5b3292fd59d11b548ce3cc87cd068e602a34dc69b0d1e1a8434a95330b121f028e9c21101fa5cc28d2c4f91471151e38785470bc5468e31594f6a32f13cc0ff81aaa30b0364a708a4ca2f30e54be7517382360ddcac2516f80e60dcc15c516d8c9a49f432740c1818203ba8b4c65d07a9459e0eb825084831b441205165af0a377a8b1cd391aa20ecc6a25079819604aa806d079026a40328b0c4b12e19457e390950c83b3076480e5155857e07ec00351538d4a4a8cbbf515183b6075c281514f8afa14dcaf351438ac21c5c359865503461c14a0681ed1062249c49689fd13aa215c9dd87b310f91b260e694f30342123c493892913fa174c36986c9045d1e863d095330b1e1ae42ad51418d5a08440d3953aa1f30f2485150f7810a4042874c0850d5a49fcb1d4223805e088cb5c50b58e42139c43586a50dde2312857c5610c4e03f4a8450a38e0a4ed283bc25b27f1409e38987f92951402e363885f03ae1c8c12f93730dbe1b8c37286a529464bcc1284f63a58e1bb49ff4f5b84be11aa7a4c48f0e021252420c767112e0f1e42083c7296d082610481f90d490036b62842b00193cf6132957c9e73011c0e04e13843e384a78dceef0e1a2234456878514624ef49424e1389ea4a3250dc6372ef5263603c82bc928b265420b48db911a128c456483d83424e1a41cc6bf10be21f2411c94528291f9e813942a8fab0694bfd473983c6094c9c882588e6b0e744bd92f92c190a3639c8745051a0a5a375c3730f4a4b5224bc65b0cba1bb4377965085c71e042ad40bb8b7615dc2a0409d90e620e44c680bb05c6027424b8f1b0e6a1e9443b887b0dd60fb48c38f630fa91bae79c86ea8fab108489b47359e3619ac3d2887710f6384c1ae83690e6a44dc2109147215e45a4b2191848e6b1f947a74497813a0b8c4c691410eea21dc8b383ed1436253c4a992f1260e20dc3a287e688d71b0439a409d85c6263404e915922c61df44c69141007e3cec79e887710f6459c1f6877908d61f043ad95330846065c1eb83d3089e0fd48ad849722be198c41e92f1129e0a5a24bc77907da00fc14b894f09aa4bc424b883d044e19842ef907688d721dc8b3877907da21ec01f8f3b1e7a15c446d87d507ea456c7a4915f0b1e065c14b894f09aa4bc441b883d104619841eb85df089e11ac83b4f498cc61754984883c8fab15c48b3877907da00fc79d8f3d0faa45842c9858b032e457c1e988231e911f562b891670ef20fb401f87d5032e0f4c4118f4922be164480582ff062e0c5414b915520ee456c4a88143016a58827a4c663261617523ead1671e763cf43ea48db90ee459c43d8f3b1e7a10f421187d58b1e457c33b86631c7102763d2887b1e3602743ea86eba26e10848a3409d8f4a1ba43758f5b1e921df421088db0f820aec720809d06ba007c495844d079e14942404f1b8f4a197c32e86ef0de23d1c21088db05765e341eb835d07ea12023eac87b10ee1e9423b86a5226e01e42108427087a0af48c3918306d20fb48c288c923a50b8e87890eb08420b8a05dc8731072263405d8f1b1e3243a487587a50cd611dc85187d521f21df443d87c10d4a44dc22093ff0b0a01e421390f70e6a0af41b490fb119229162fa91c48fab3c6478d87a508ee1f5415e807926a51f56171842721ea1dd4196835d21da1f544b48a4510ee43f441383e3106d0b8e78c8f1b0f4a21ec89b40bb90e620e44c6917905c602ea16ec3e103160a0450d894903120ee41de82dd0e9223627a0c5f50c6523b62088a2288ef1a4c215913685c71e9443b887b1ea2384c196836506ba11dc4768411001e390403b82e288ef3d448a9919b22e6286c23b87d491db062c41388ed30190b8e7a8818b05c642d441388ed229e11647a0914291db1dc447650b59ec23d8c3524e1390f621dc3d282bb057a10ac03c8e129ea30f841f291529c271f9470986a51e9f1b7437488a69c271f94174c6df0dde229a171cf511e9e1a9205dc7a507620ba48c082e305760af4b24842b00f202ec7a88f4f26a502eeb24818b017642d470940bb85fe02ea709c66b2c921e9415d842b04ae0ec423d843d088234bc6e684bb1c250b8e1d882e9230219ac3d2818b065a0d941ae836908f621dc43d840f119242d470e82e322a222ec8a542e3a16a453c472896b05c6459445d9192a2cb453c472896b1e82497cbd790b685c745b41719198a16b459485a9188a29f0efc1dc882708223d847b19136a16b114422c916a8e7725a496589870e750ba60c58315229e0f8405dc66b216a3d6c7ac87a510ee21ec8d29137082210ac213980d001a465c472832d06ba0da44b5916f23461f3405d845905d13d068b98f411e7e354c89b8a4308220624c0651d3917638fa8e2ce9d1d8223347615179907245e48ad91c5062a458a8e2c839131a45043ba83e110ee459c413883725e2253c50d5179931a))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc52345518e1219642a88a1b26fa4abc3d4889686c724dc4ef893513a6019c6248cd3252a397c93e8e590d66021c3138362a52b1c1c06c9294a2873f743868fdd1cce431c72a8bc90d7e1cb430e8cd300ce31240d1957d1cda545472c808727ae07acbfd8e47125a397c48b86371cc6450c0e2945909ea377c07f9724aa2b1afc396861d19a6019c62481a3250618ec72f8e6301b216a4a8a8e472b6208ac24793a31c1d56c60338c4919a624c449a89e126324d3c0e2868728b24d7427a88011bbd545638c87050caa085c9f688832a2955f60338c4919a6217ca348e4727ae51c60428da0a18f09944994fdd979239a47ee8e672afa2f2473490c70b72391c669806718921c043588727142a4c6413c94712d0555f68638e670b72391c669806718921c043588727142a4c6426f945928e307149a745b999a6019c62481a30e021ac43938a130ba61c5410b93ed045e395424385b89fbb39a45e490c719a6019c62487010d621c9c50a931913a620c47ee8e470e22542472f927d27cb396404393e528e15426669806718921c0435887271426174c10b937f033a4ce27eecfdd2f523952a55c1c50d26334c0338c4924f64a9429b819d03da1a2c04390e39cbe49f472c4fdd9cd22f248638cd300ce312438086b10e4e285498c89d31426174c28782791fba391c10f825509f250ba7eec83119a6019c62482170916416c9e4819d1cbe49f4387969f1cb1019e7ee80671cda438c46689331cd1438e7ee80671cda52ac12f90e2aa0f128c9c354ab9fba334ca558bc90892383c247850f00ce39b46a28275097e0844360870d0e5a18748cb8e670e0a069c8518931126a415ca1289590476398c33f95bd0c764f2c72f85391cb1465e4249196a97b49c4a5e54ab9fba019c73690e3291f09a449952bd843e075c12d8252a2f749c4bde516183ae096cb4150e3919a39a2863d0c70c623962235c26908d5433629b819d0d15431e3179779251e397a2dcc7bb19a619a49e588310b7142ee23d8f1b09013f762258e549e370884af442dd833a4dfa033c06705ba28d472a42dd80ce0b748d28e4685bb368478d8bc919a6122c10b82dd1cd21c0403384491c1e3f744dc89bd0ba6286482d8231214628f40ce80d92a12399a78dccd305ba39a4380806720ee391c10b848b1e36067411785d3137236847eec85f14725a442558ddf0726146278dc1d704b6272c58b8b1b270639647ee80991e36368410d8251022e52ac0ad8e630c4a45ea7eec25b03ae1b1c1064f1b83ae096c4e597ff01310f1636f86a485bb019c12f8fdc80cf523c73480672b622f22033d48f1cd21b04033861d03a31c34396406799a655f472a8f1b1c8e122c6a29161291e39a4360821100ce07446ef92a71cbe1c1c06c8231298e24c47319057102a08f407895070c2d07466698211257a0364b2840678266334cabe8e551e36391c2458d4522c2523c734821100ce0cb407d94ef072e4af4281893f1286035c06c85d31346279c48b8e5f2e4a190431b8e591cc604b42b0808121aa4334b2c8315061a0bec36a86cb21c642ec863846305ba416a033ccd32afa395478d8e47091635148b0948f1cd208444598b19162a5a7406b80d901aa397c32086371cb2398c2b080fd284a5e8c498893f1286268c4f386032cb21f2c36a86cb08ca118c82d82e5031625a44b788e1141a02040e883c500cd5a766ef8cd32afa395478d8e47091635148b08211233e398c07e94252f4624c44a182310456279c36587050e0e06742ff8e671cbe0aac2b08e58ac1b270411854b79372146278dcd452afa3954a478e690d8258345e4870d0e5a187478d52bda9c24af4b7a4f1b8e1a334c58b8b1b0946236c78d87f909ee52dc72f8ddf1286036448b96f4a98f084406c8623298d5946396870b1cbd590e9418e5eac1b523c73495b184d23f72abed48f2b7639a2a47c44b291d5436a77862f294d523e42f8d451caa523ca8684ab28ca4582a86ccd32a1a123c2248e0eaa1b54340ce8cd30e02084411789310ba6415c50994cd047a19fc07887270c3a4e3451c881506da5de40ff820103022f22a86c19d1bbe12ec669870104221124707848f045e24c42e990571372284ca66823d29c219fc0788bc90e4e18740ff82012e3a1462a47ce5510be334c6a28211291e54346ef8cd308924ce47078e67091e428c2e989b90a320e4c6d0550d910e334c3808211271a1fec40a8e6308924ce470786cf1cce123c5e486a9034e428c49a85d312b2284c9e594f70a6e18743108e5f0ff25c5aa46d48d2949523e443948eaa1339641558e5ea9c312ecb4e54b799a6084425584f7047a03ec6ef54ab87260e646ef8115179152a60d2953aa85f2334736540d8fb616ca874c1c921d1246648c89bca7771e0443e5275a4ea24d298ac6a9119a39b451c84ab2a751a7e3fc88a68a97334c380821d04361bd4378820f0dca1c8c58b92c71cc64eec393861d0c42397c9fc8931126a26244ac854b1caa233473686c32f36217c73386a527964c5429b80e90bc9152e37a92c71cc6087c72386f7162e2c6caa982611bbe4e44736954f2b621a4434f854b014216729fcc22d01a64ef63fc85e8a777087c7238cd31422284c4c485d320b63954aa98a351bbe39b49c8c4c91002220c45e48fd8cc61ac49c88929275e351447e8e47091a) (ReplayFast.packedGroup 6 0x3124734933d14261ac438080830f765d843888e668007000c04180671892334c73487010d624cf450987bb2ec2399c0ce81a107fa383a001cd45024216d40338c4919a639a499e8a1d12362f2458c8b151cb219440439599014e00c41b1878b008a013482c901b0006402429d8ddf0342067c07980f728a60a5a1b1c0671892334c5e48e59010e16d432880d9015a3fd2053cbc919a603642da865100ce3124734933d143a246c72c80872b3256fc05380f101061c043588a130f765d847338b17163603bca18907d04f2542472384df28b1029e5e4806718923964043801d002a029c0018ff51bbe030c199903282432f2466980d90b6a39a404180671892048472c8651010e428483082dd808a029c0a5c01d01dd048604180671892334c38086b1267a284c3dd97611cce2f2435b8711254a433493d408399a6019c6248bc91062020c6a281c9042204840a580871cb20b747348701267a284450990570ba608e409a811d045a399c0ce86b72b350b765e480671892052c0438e5900fa04840418d451062590c669821100ce312406c82dd1cce068c3568a4f023a14dc49895232ee2398a16eccd301b21c1c108806718920724b3c81ab0a6e0674345937f127e24dc1b1823913be398c07885c70b4e4a220a5c12119a6020c6a2821100ce31240e488311792052c73382dd1cbe1c1c06c856d2cf206ac29b819d0d164dfc49f89d1125224dc1b1823903da277c73180f10d66171c44b8e590b4e4a1a2b6ccd305ba397c3838121010635140338c4903920c1c73442dd9792020c6a281210296399c0338c49039220c4669927d1cb21acc16e81ed033a06ac4978e6913a6550216ecbc901063514090814b1cce20c493e8cd30422019c62481c9124e4c6482b8a1529ba08e499e8e6301e203ec73492af0c6e377c0d5856d28ae000a0a5ccd30422019c62481c90e0a068c35681ed124e24a498c90570ba61eec50a94dd023a4dfc9e5933d1cc6034c72f85371cd216b438586370bc9048666980831a8a08440338c49039220c45e481210296399c0d186ad03da249c49490570ba608e409c811c82972f24418861d1b424edc734412199a608440338c490392021c0a1813d1cb208e449f85d3023a399c6d0927d1cd2397c16e81aa823b1c140d1822c81072f240338c4928e2020c30e80671892052c73386ad19a6068c382866f10622f2408e8e55024239a438682650e65048651a8e6d0c3a18c431797791cb2397c09285ad297e1c4c6ef87fb0242391c446849d28f904860338c4919a6085c9fc8883099224c449a8989263250ec45e411d80ce31240a58e6719a604749eb8e46823b143c0418cd300ce31240a58e67034619bc5e490e31cd209e431797791cbe047409085ad2d0a197c78c8ed3008e5aa2871c61d2881020e66980671892052c7338831010639a452390c71caa4f5c3868e47204f22347eec4a31155291e5e4806728e231222dcc06718924d3c669408380ce31240a58e670d5a334c0d1866f01e22f2458c8b150e4a53dca4e85b9142a28743bb8e472632246c5238e5f0106034c7ee8e5504f2409c043807f2a26071c9a7502780ce31240f69725038a49bc6ef4fdd99a6019c6248e470346527429b883109364e1a041c149149a020c043807f04260854a884a4799a6019c6248bc90296399ca7b8a130ba6068c2bec0d90456121ca10414b8cde03c44188bc90afa39a452381251bbe052c6d0c6310c5e438a0a5c0671892334c99e8a15143a274c98c891b125e397c06c814b072a3682523c067189239a44188cd31792398cbbc916d267a285498c8a47033a3f7472f89cfa4fa273a7eec0671892334c99e8a1d1236284c4ed8a1113c203642d492952de25a040a485370abe396403e86b70b39291e0338c4919a65de499e8a152632274c50989db142227847318831125e397c94a96810a6e396435b8676925f20c40338c4924fa1c3c9f2457d8cde20c435a8709035615f40658a1b1ca9032e24386590e46334c58b8b1b0916123c7238e0f043e4a0444690270fde1be406585b302424e122bec8312cf206ac0ce85370e121ad433780f119a62f242be822b126e0d8c48b8e63024a275c72a916502961874396457d906206ac0ce8cd300ce31245e480d91cbe49f472c808727a620c45e48cd301b2397c93e8e590356067435a866f0afa391c10b822f0d96286c4978e54943709949a6457d979220c4b3c81ab0e121c8c10f857c925f2f240338c49010e03c40f58927125a278448b892f024a398c3139444925f2f246ef8a472e4919be4188fdd09ea450a2e7c92f03d515f632c888d0df2334c06980d91cbe128c2e7829d0cdd13d65e484f51c8e15f472a89d784ca13ca2bed6790356067429b87090d6a15f449a83632632398c0338c490e5a18ec4e7d4871cb115f6669850f042e59e40d5819d00ce4dfc72f94410bb21546bde844c89eb06ac0ce96790a6e1c24669806718922f2458b8b1b043e3cf472a8a1b26fa08ac9cf80d91cbe49f42a88e591cc61acc04386270ac215f44e789d113ae262447894ab03da516434484ab09f213d47368ddf2a2b200445e537d99a6123cb468e0e9437087cb3c85370e1219643918bc9162e2c6c49b89df06c6398c2a88e5f1436291e30e93b69437334c06c87070b8e169cacb489780ce31242af85651cb2)) (q (ReplayFast.packedGroup 6 0x560c72340cb817224a43dd94a11062174c00180cb1caa14f47239313093a137cac4853fa6d6567229eccd30e02019c62486b1017224a43dd93cb2942174c001821711fa08ba05cc0671892334c3808003017224d42dc81c5039235140658e5504c24cec074ce4727024ed2065ccd30e02416c4668e47234a39b205cc0671892334c4ac80b91cc64d3c38f8cd30e02019c62486b1279614dc0018b17163607246a28117019639649908e5f0e2618e42d686170c2a044c2f285e30f521a5407480e50fe64f8c99f86f88197000c0338c490392351408b8689038a1ac431e928b0a96096412882611caa233473688c10d863d8a05cccd30e02019c62486b112b24f2c29b86550e2a000c29e8e590ada02e473680cb1caa16e40e286890392351413095532676377c7238217110650d49c840cba85e02e629e8e5912b252844188cd30e02019c62486b1279614dc2fe8a130ba628444f0856d0eee032c72f86210a7e4a6434381c70396525c2ff80b90b9d032e4438cd30e022c5c58d8713114e22ac3f987ed090e4d6c1178657042e032c6a245fd910e17bc669870100ce312458b8b1b267a18743108e5f0e26229c45587f30fda121c9ad88c3118a12acbd28d452d22206c2b388dd0d86166a2b6c0030b4e16a472f87130c861fe42f1453d99a61c040338c490d6225649e58537294220c499086251cbe4cf450985d30a7a1b5c117822d090e034c9c3453d80ce31246698625267a284c2e98a1113c2158438086b112b24f2c29e94a10eee17f45ac856d0172173c0e39298817302cc05c811c8b9f1fec32a8cd30e021c54001813300ce312458c8b1511c224342e7866f283a20944ff8211294a040c4008e6c8cdf1c0438a87c90ffa27fc10881028b9f1ac438a87ff0f2e040c0e488ea8adb01740e581ec8a8f27c44f094ae8a7712ac27ac85f28c90ff613692b081ef0714ab84083843e1be2001cbc90006187404193b71cd218c431797791cb2397c2d687f90a8d020e0018bc91cce03dc734862f1cbe5de42d68cd300ce312404189851a8a068c38984f51c8e4e8c10f9685037a0ff413c8f1889eb000c5e480f71cd218bc72f97790b5a019c62486ad0106334c38281a30cd227ec49d861d042e4fe21fec71327462234b42849d09be5e5207bd0e30005032ea348e46814f1c14bb04003814e3954669806718922f2407b8e5f01b2000c707848f034208ac49a931928e207aa001cbc919a603dc72f80030106019c62483fd0196399c35695e3042e391c079c70d2745032e00186bf1792334c07b8e5f01b203cc0538e5501061c2442792a524f613d406595af0806427a1fec6bf00ce3124669819d0346399c384884f25490d8e0d0819fa7a608aa07bc003250639640cf8e670d6a56f473185611792019c62480870d661c2c66980f71c1e06840f5892d13aa453a07bc6b3109e03dc93d819d0a6e173a0cfcbc900ce312400192831cb2021c359808319a61c140d189f32ec103ce053800301062f240338c4919a63514137898509e6399a053c00319a6019c6248bc9014e1c2c1fe80f31cc64a0c72c8087256209948e98d4481e71c2c31b80831792019c6248cd3276e1ccc7338265130a3512053ccd3014e391c10b80030106019c6248bc91cbe03640908e67148e067c498893720ae245c0a489d701e2351407993ef2d5e51ec73184ab1bbe39b440a82abaac252020cfccd30e0e085c0338c4926fe4e040ce819e8243068c35695e2814f048400180671892029c6a281c907fa0d8c93f82aa86c72f240338c49010e0d8a1fec06718921acc1b1d2831cb10aae0018cd31792019c6248083130a399c38486b504220724a6e82391cc603c407d8637251e4abca218dde8243334c5e480671892020c0538d45130a399c10881c90006397c0908e590d66021c94d80671892334c0ce81a1033f5d0c7074121814e35145e48e5f19a6019c6248083130a399c00187090d6a291c07996e71cc503ce06c97711222537a053c0030106334c0338c4904ca4cec0e280a7278a399a053c9d70007020c669806718922f2473487010d624cf450987bb2ec2399c0018e5f014e03cc0908e0f034259b4723821f09be067c72c927d0556126c421888d24ba11fa0cfd33d142a4c64a4341218106019c6248cd31cd21c04358933d14261eecbb08e670006397c3878a1513a62f240cf927d024239640ce9482833f020c0338c4919a639a438086b1267a284c3dd976110aa399a090c08300ce31246698e690e021ac499e8a130f765d8473380031cbe285498c89cf179103de427978881e7029c0018e5f0106019c6248cd31cd21c04358933d14261eecbb08e671792395413c80f71c1e12a407940f780ce3124669933d143a26fc50a93191426174c3588701091e0684b36822b1c8e07bc0f58141038a530428c40f39caa1c3c66980f30916391c3fc975681e7019c13c808310aa4652053c0031cbe019c6248cd31cd24cf450a93191422415c5e48d4503920844a6e82391cc603c494793571cb1000e04180671892334c73487010d624cf450987bb2ec2399c2e98bc901b2048400196010342215470740038106019c6248cd31cd21c04358933d14261eecbb08e671792000ca848e468007019c6248cd31cd21c04358933d14262f2406c89db0ba6000c8c2822b0fca121ca428cd300ce) (q (ReplayFast.packedGroup 6 0x547caa3c5312bce2da2aa1c1e92a3a550c5b4951fa5022b02a62c85f2a3e5312aa1c6bf295655060e6806695b74a0c5aa4a5194a214c4af38b690bfa2b02523c621148d29465b195410a622b6c44395e70e422b4c2278aa5044a4fb438687130ba62b545688a1314a1550656c81e92a825474560938516d155064668abd270a2d92a93c5312bce2daa5b2c5312bce2d92a91c531003600b401480232bce025aa8fca39049224caa8ec531003600b4b2e927f2cf140ee108903b275d544643194c4a9bf2234a6f55098d72213c33b54fd852251a492e54df8e46087ca7e54c58e3a1afcb494f6384c23d8aa60c2112af6533aa55c8630e46078cb49548b8422522ca6654a98dde1ba435254978dba1b7ca99547f97de35dc07e8ec290131b9480a4807911a51fa39fc8070e7e2022a43c7012cd9520ea9388aca90312c4747547fa6ea22b2a3cc7850ecd50be1b392d48fd71fac2a5ca0d12dd065612583772da9000e290800280ff01fc2a540038006137c27284e90a362124af393390e2222ac80f8889032a111cb6792e51ba9000ea1784df09ca13a427680031bd238147008cb11272111c6ea5471891a27140d3939ea8cb112c6155259880e49641904fef826e3fbaa21d7c710f950ee0e0943580265f4aa17d42f09d2380c1308932a85f112c2748c2b088e50bc26f84e909da50d4a1d9442a8a74c0c9725443839a37acab88dd6a87737a44cb8dd4a86b13a4658542f89ca019aa0ed58f053d4cee80c82c923553d8e10f888d2676137c24e847f09023d8cac4541184a21bd496353f993ce52ba422c84911550f0e42283c2a7cb029c07487772e4d4f4ead08436a4d70734935526f83ae096c93753b993b2172a9dac1d704a6094408a8504a76706849bf903926814e6607e8240916b06949d746818e0e084438c85a90c465a5ca6e97350d0224fc45a891ca6831acc9a05385897e41629bec4bb20b14db627f96ba833f03640cf4a5981fa189c2b081c914b24d5a9b5c70b04d511ae31f846aa6d321a451248f38caa23ca933c70701b20844a8f9266a6cf092c096533fa61e5f0a98ac2110bad4afe24682172a3a4f4211dc2110cae0f2411d52af8b2e1942954c1c90cae40e40f652a5839a290294dc99524d94a5626597bea5131bfc69152878e020844a5393aaa50349d49f6527f909e06e292ec023005a079cb494603810e158407f8627029a4ee430147c98f924d5a8e9c6430bd146162e993c8a2db477c8658345240d459697982589bbf08646ef514f8e4258e42dc96c4a28721ec51250e3a7fe1f02866c37f2c7141863d488d49233246428c505984221ab4bd34a1d89a221640e6888307662872819c6b129e53fd60e693ac81ef03dcaa94f63a7aa4daa736c1cd1482550ca784e6984324eca733d367082d398e31091e89cbf080c0fa86a490d30aecb1c8869271939660e99567083520ee41d9494844b00a4016822529f924e69e88217091a269c49c90a29c8f18bca6d4e0f810a4fda6efd4c50a3136861369558942f1ac404283950c5203fc0a68911122e278450b95b29a8b1c14bd24cd38e0e531a3c5c6ad0f151f5604387d498c721640e984b70912220c624c3b326d92f2681c952e96b34a7c81c93ec943b086450e4b1b842254ea58cd0a31262174c4ca89a11372105c22f832f0a312c5e33e936891df23bc28c4b15924e24a498c89951312174c4dd97c1273e55cc28c4a518c424cf2527c1a50a8d291e37f872694770e5c4009398943b404c9b449f388f2100cba1495d868a018c95f8103121e25724ebc58b0f8127566fa8e03119a529470249d18bb6505a4e7c6f9110e4aa24e4c2370205270e3c09478937f0da4b0c49598d4a10b4b6c492f884e37ba2eac4272c71010602085d4925b01ac0fd80a49237094428148fd83165912458c04b29a5225e42e83d2904b170c3318c628fff198c020818b104e0f9445847fd823629423f9c08507321fb60f587c9a73a14623c5c4b1043252a22a3c54726411d2ea3f86f7030919be08a96248c7312dcaad45fd8e0a068c258848b1475178ea1886a48483074c42c84d10481173e2b086270c0516e637794a28adb278c4f287bb26564e6c334454b8a5a1ddc2a089c313924bc441b874b104e063c46c419b80d201140cd453d896e130c73c43c391120f0a22ac7130ff2236a074c1a3279502e6388865926722124af388a700aa0a74a69406780ce312466980b9033a068c99c8e668173000c05c8e690e1a03a41fe8e5481d302e4734870d0006019c6248cd301d239b4a0c8e5908aa3514131974109e6551c27c8e671cbe391c990929d27d911560748e6d08aa12ac51c445599a608440338c49017239a4386800328323964359953a81d3334c0338c49017239a400180e91a8a072410884bf047624fc2e987bb2882191c3228e591cbe1c1c990980720b6399c9be8e4681d302e473480030197098c49940b98196395405c8e670e22019c4668e6d110e4ce442493f11155032e05c8e6700ce312400180cb1262415cbd48e4701d239b4a3d8d4504c24ce442495e7094e407c22396cf2d92383a074c067189228d451c94111a89032e0338c4919a61c0407480b92f52399a05cc06718921ac46698701017224a498c85d30f762854a5093cb267a20c40658d4503920844b00931501a616f472a84551cbe) (ReplayFast.packedGroup 6 0x348c54544e58dfe006c016802900461b3c5648e471589129631494a50ff62a5cc008a7514222b3c4f094372ad203fc577442f96c652943fd888710be10bc3678acf286e569a217cb630c52221c42f872126de5a6c51a925d0d4e10bc568979115e110be44387210e26089204ac095088e10ba04acb63048201fc55280f7094a02545a28a9d16062af44cb84411625025e42c84c524d502565b180f70c522a9429895e7012a2a4454d86fd1512085c0d3848d0bed02565b180f70c5201fc1208a7f012a2bf4b368ab0812b18a429895e7012e504c50987bb0ba61ac404a8aa9042e047405381a326fe034c4188aff094e4e1a04ac629003600b401480232cda59a427281cd08820252272d4332825025e00d802d0052008c04b966d160112965518b770c522b0c3588531042e1c0499e966d14262c342e984e526fe08bc5268b61090e034c425938681ef03dc2528b7a89cb14c40ce81a32a122daa252c42f09ca12942238aa8894b10bc552851d0882129228ec01b005a147422381b8894b1394552842f155a10bc27284a503461d8a252c07f154a10bc252801b005a06ec227876507ae1d54878842f04c21d8400d8aa5005a06ec07b8241089e00a401183ad11a24464504897d07420cb417b8131222e0ccc8534763888e2c023aac07f154a10bc25284e5003600b40dd9661089e1d84014875505ee111c5738afb098207343b1823b158e13b413090f48ec7115ca7690ec8eab5a6c21744e580fe2a94217844f00361d9401683d907aa06e428e8441154259a42728b13157a0ecc24691290a3628e2272c42f07b200b4552801b03721474220807f094a59a4272802d089e1d941ec83d5003600a43ae8755004602541d982bf154e0a7c1d6965e8a3b217c39085310d7219cc37188c52a9e139c92e44e580fe10bc53f9381126a4c64819936f00cd129651a8a6d150229c4539966b12b510be1208b4c81ef090407b8b4c8367284452340f78a3a10bc27284a5036619bc00d802d0052008c07b8441159103de00d802d0052008c220844715d2025407b8afa8cdf110453b45f78ec653da28ec4a51582265c2238b0a885f139425281b300fe2a0456a8af3085e2af458989972cc11396252807f16c6110403384e514fe21640e484cb0432220c38b8b650caa1ab4a3d893f1282251c48e88eb14c617dc45e44e590b207242658219110601fc5b187170d624fbc49f894714fe298c45e935911e6551a252caa5154110be130866e836722cc5528b630ec21d7419684c91002208454284e5085e06cc078844110021324196844f0eca00b43ae802307ae2a4c16088592722297c9c58a410a3a47b41d98457152212948fc4a4186b614761518a8c83671d842278029065a0bdc3b2802d0eba008c0d983d715260b0428e8a4124120ecc5564a41868a0ccc1d691e68a3b439486490c30a3e0cbc868442f8eba1d841968821089e00a417b8aa516c6008c545813102022c7c87290c9075a434419790c3085e434c22b90dd0a3a2902272c8b30eba1d841968821089e00a417b8b631002132403f802309ca04c458f8adf167e4394864851d0a4643748688457065e434c21790c2967f040456c4b1f8ec200a419682f70eba008c160850d21ca48041a2921495bf2004520c761089e00a419682f7216e45c41d6917c89cb2004264826109ca550452044e589ca4662520c01b005a00a4011844714822c4c57d957101292906264885927222974995926b14822b7a569d4a729992a96120844b169929fe53f8abd0e0a2d9253fc7010dfa548a394c6f7114d01fe1208b4d08961afc120807f169a54743948a1b15a51ca65b1807f04822d3453f8b1f0b5216d400d951d005a06ec38e844f0e2e00a432a8703126609941368aa501de29cc10b81a30c4603649bf907312621ca44ff887f04492c7e35f8a1b15152ab62238a9094ff01fc1208b4d14fe1c2c958826515b129fe35f8a1b15a1294635f826d269901fe1208b6300fe29445a64a758a62579c59f8703039216a410c85ab2e6a21fc44187fb29462d3a528c9330e1a14c4af38219046e1c74227826d044a21fc4438a5114ea548c5f487070b5529d62d482190e2e1c0c55685ab127e51ec5434a518b52086438b8a9b14da2a8c556893f296116ae0e496e880ff08dc38e8241089e14c4af389330e1a510403f85ab0c8a29b453e8be9044a29c44438a87099645044adc44714e916ae59d826d14fd01fea20861d0e1a14c4af38219046e1c742278b630e2e006c01680290046256c54c8b570392195435694dd044a2ad449f894110fe1c144c281a30ba61eec98c9381123a03a4a3b81ed0b5600dc03f495b84322a840e494dd12824c6456d95472682068c56042418a6229448dd8ad904322c7c1208b551526579ca888a9b087a0714548895b091224fc2e990a315112d561208b1f0e3a59cc033424196c629448dd8ad9163e2a8438e8219089e531c3868225110e2d5407e8b5f2a8e2dec56d86ab0481531e5609547291e122c38294c715092c7e58f8b72a3772c7c5288aa127422dca5aaca850e5e2d7a58fd54315b255842588219119a2d54aa3951b038a074cb3f8443163d2d565b1861d0c4a18a45aa91bb150955865288aa0aa8723345bd8a511542547e0eb967e94a32944aa18b7314a2547c0e688cd16f65566a008066aa3f)))) (q (q (ReplayFast.packedGroup 6 0xdbc7d688bb1b912d3e3cf8b16968b1bc437786ed0d2a1a5c34c82d3058a3ea47c1866b02220da41b28f071f5a186c59fcfa304b222eca3f4b298dbe1a3459445438cb2150a59bc6590cbe100c79c4a95952a3cfa599c4271f292cae0af8f3e96531cc40bb872c964f14a479f4b25998a068c71c4b23840a3cfa58fc6631e412c5e32e865b0efa5392589c7d110352c360bb8f3e9607011434a868d015602940b4859a8a8715c42bc857b1f4a5cac7d344978cb6197c1428073017e00bc0268f210f4a0c7c7d58775152202547d284970a861dfc3318fae9603017409d809095ff196402882e313a215c47d3814700012bee02697dc95e7059479f41fd8cb2197c02381fc823f1bb432c86df023d2bc609a81411e0e3cfc56d8f9c823f047c2ab4ae995d23cfa577c0450cb6197c05f972e95db192c81a8fa695d3196432f81fd83fa06ea319c6590cbe5cda23ec54108fa18ca4f7c13d0b7627ba573c74f0ea2206256fc0230052049a56dc15f06d6148c1d74ad58d564d92306c71f0d2a183437c491992325c92569c3fd04e92b4640c82a926a92b3ebbe865095934dc43964ac78c6e09d255ec7cd068e2af2562c86310be142a561c7cd068e02d455ed60725ce0b92239c47508e52ac60198143012127be05d857725a227bc7a04aaf97d62ab61cb8e0295531554a6193ba954f535ca524aa58fca5ad224cc499052d025605f81570c1201cc04a4aa383fa052ca2b44778d4611da3b6c0370ed92a7605f97e88527010c1494a9b806658b20cac0c903291ffe3bb87fe95331bfc72340e98d5a03a205dc77301752a5e1f18d52952b05c4beb4a938eea4cba53ac71314e915163bd85448bab0dfc2ea48fd87ca23f2548c15726152a3e0a896d6814f1ab405340418eee0102546c3792f592a2e814802c951340f4016460f8dda183a3f0c0492f8d033e06787e0950f1c3c6bf4a85a7ea00b2540c6b3289d29fe296951294f3056cba74a778d76535253ac49d2ae929ce76e82b894e31ac49d7454580861512536c3c92791298ea9882c100ee4c3a52fc70115a5027e0eb809f0b4929360e9823a912b30fc0d18cc690cf22544334a418a2a4c92149c77b29b20a4a4dfc06d137d28ee28280030a19178602885df0bc25654a694381870257da50dc03b0b7e04e406e48d18c9646bc3274821904223448dc82cb23a9234616382c32459208690191e305a246b23b2c62117cd1d568d085c323391cce1bd96028ce7146cac2466f991e0a8c65a4605a2b645dc19d91928bf712341d984c30432074cbdf8b1b0d9a2c5a11ec101097608f2206c4dd07570eac29543fd8e1a1ccc0e886c104dd09ae3519468847349ec206867280ff14c4299859b02ba1682016c23915b200b403f826b07fa29045a743fd84d601fc2fd84e1158624ccadd870d2626549c1368aa310622614543426b8bf61c34135802d169909ae2fd826b2a3a2da456085fb00fe18141fe826b14da068c35687050eaa24fca67866e8eab1eeca7a86688c0b1c142fd826b0d7e1cb430e807f16c618143aa85a92ee203644ec85cb0fca236a3aaca9929ea2612302cb630bf62a8435681a328ee2b6a03fc02d0bf61afc38e823900fe2d8c5918aaf042256ec54a951d16521ab438281a30e1a0ff4112872d14f221fc30e85ab28ee2c9c9418b24805b17ec03f8b63005a18143aa8b370e3a59cc54a9511038a54745578b292a2e5e0cb4a8aec8eab18145208b7a8c0b17ec38e802d2ce612fcaa38aa1087a1d54560402d803600b401480230c0a5aa2369c2110479181641085fb158214c4af3870d27462da4b328b0a84c7134442c962b299d08e611c807f16c614d432d82630c0a1b4c5958a810eca2a74a8f8b77157a5a145ad8a3b1c262bca3b2c23904c61b4c03f8b2b0c0a143c0f48279157a07a4540801b0a6a196c016802916ca19840d1968503762d6c077906a8da701fc599870d29bd181630286bf14362d32302c239168a08e403f87651655098e13189330bf708e45b942638472098c5b9442f8e16098c9584239949a23445af842f047201fc5208b3284732d8c56c807f0ec21d7440b8b3316f623345a6823908962a8211cc8cd169a188437f87170d620724a09860514222bdc82b89890472019c268926510b208fc36986d90bf627f211cc3ab03922b04108823901e25aca0d9c6af295e27840d9442f91a22934217495b889609c2217c95b0e4a1934011802902522d8c542872515b22d7c13a842e92b701fc59987250c9a008c014812916c62a143b0875d09c2205c4ad80fd15b1256e31490e715b2256c5bd4a4d949a1d944104a4d969a29344668b7a949b46944104765843e137c3b2802d111a1274223847f08820f4a302c1011002134ca96860494831d843ae885f294a118440d495b8c5222ecafe954691e713aca0f48d188aa208603f8b328ec7217c2304755a2822c2a367c20904e51a9e0e4821129f517de13295568a3b087c79e44e58e024e22252c7110a62006c016867324fe49ea217c6232165090612d81d70a02554207bc11522cd02561c0812a80ff025442f872101ee2a9403f824116c628e4a5284ab0ff610bc5a28a9d26de28d45898ad524ba073410c86c3215e2d4a217c095294a1fec443885f0e4203dc5528241089e2d8c21786ff094a4dbcb4d8a3524ba1a9c2728a93151e) (q (ReplayFast.packedGroup 6 0x24e2209646800309dc0498fa71db6036c783813d00ba1a543768615000200d45aa8bad175e254431296e084ef024c7d38edb01b63c1c09e805d006a09dc2b882952c462d5214ac0950d1a1a5404982770b3a1e040408f9d07521bb406d86151db61bbc32e86590d2e0b147c187a52c92548415e88c50026207498887f10fc509de0408f9d0752024c7d38edb01b63c1c09e805d0d2a1bb430a8095006a1bbc34b82771f4a15dcb0d82c51f0659249a288c50efa20747d589ef1f5909de04a88771f5e1de406d8f071db600d432c878105c64d143e080551f061e7c79082c51f5a0fb414a40db81023e745958edb012a02047ce866b1f060b1406d803516aa25249828b53075d036e0408b271f39024e0408f9d012a3b6c01a809302c619ac7c182c516aa25249828b53164e0eba049c0811f3a2c9c76d8f0700ba02540408f9d000200d437886ed0d2a1a6406d83af01763cfc5aa895111f60e6c7d280930ae21944327861b06da09645634093806a1bc437686950d32024c14981e90b6a09dc326825906da186a1cdc6ed0d2a162c3c089d70c9e1e7c30d40db81022c347ce40bb9db602047ce8b45075d02560408f9d1db600d47d4876f05a62d544a8895311f6282c05d80950a86021c77d8a9b1e0e1ed43c88795285e3e0a04acfa91db600d41698b5512a6282c3b780951f4e036c319409581763b6c01a82d316aa254c505876f01023e740a1813d1df63c1c18b8fab2fb2025206dcfa9017604cc76d803505a62d544a888fb01023e7400080db1e0e01740498f3f03d214a413c40db81023e747d480bb02663b6c01a82d316aa2524982800105161a543468b530c1255bc3278b6b0b4217641948525075d02ee76d803505a62d544a98a0b12a223ec96b876f01023e7400080bb1f4e036c7d6839b0122017402f8f071f061eaca17439b9db615c42a18efb073616d406e80b31e0e058ca85439b8ae22c3432840db9db600d43b782d316aa254c50587930f6902ee2bd809100ba017c78380959f0650bc3c887b681033b6c01a82cf16aa25244a9894b260a282c4bc80811f4e051c04a8fad16b60e7c7c1832d067e3e8cb248fa90ede15ecb0740959db602047d38035059e2d544a98a0b012a1ee47d440959db602047d38147006a0b3c5aa895111f619643cf8095162e0a1400c8f8300be02442b8857705c63e9204acedb01023e9c0a38035059e2d544a5897912a223ec97e839100020a2c32c86950d1a3eac19280bb1f4a0e943c0805115fe143c2ad8abb03d203ac13c8f3e81033b6c01a82cf16aa252c4bc83910516020406d8fa9092e1e7c04a8f0702762a447c1828507362c5c1924a9186720e7a04ac081092e15c40008609012a193a24bcedb0722020406d8fa91f5a2d7c09d8a911e0d020676d8035059e2d544a888fb07220a2c5808f0701023bec19281410122017c7c1849729c62a42040cedb059e00d45aa895111f62c04783800102ae02045b5956f15233ea476d8b631f590206167803516aa254447d8b011e0e254c505876f010101363ca87b680033b6c5788b29009a3ea406d80008c67583c7d6449785163bec19294e32b1a3eb206dc28b0a862d5c19240019db62bc40268fa90ede3e745948035059e2d544a98a0b12a223ec5808f070002020477d8141175602560b08f3e81031edc3ca87931f0602547d6400195e23e7476d82cf006a2d544a888fb16023c1c0268b290d2a1a3432386410b422a4401a8f9d059e2d544a888fb25ae0a2c32c8efb064a0504b52809100022fa479080090346036a026cf9d165200d41678b5512a223ec4a4930505161bc437786df0d1a02045808f070c663eb45ad8f830f4a01cc15f82bd084e1084b778fa3090a125c323804d1df60c840a095a517522ecc2598ba6809b00d41678b5512924c143198fad16b63e0c4a888fb16023c1c03982851652196c32f80bf005e013454b8f20892f3e7401a82cf16aa25249828b5b1f061e944a888fb16023c1c97e828b1dd60c8c24b83248c670b3c01a8b5512a223ec5808f0716524bf430483811f06017c0488093026605040f48efb0c663c845b48aed16d716d42ed82931f492a5e01a82cf16aa254497e8a9716d3162c7d2804110ee3eba54bc2cf1b7102067ce8a9700ba017c0408f071f062d7c5b0c3811f592a5e2b88f9d165200d41678b5512a64c1c4a888fb12924c1454b8133028204ec0438efb1e0e2bfc7d2877b16c23eac5b18fad0f3e182404a8f8315da16d439b87e9055a1f0c196881a96c700d41678b55129625e44a4930516b629047c18fa306fa59225b0c035059e2d544a5897912924c1418f85dd1f42192c28b86091f5a2d6c5208f83073a3e8c1969648952f3e7401a82cf16aa254447d894f25e202345af8fad0f3e2d8458b828910ee3e7c54b8fae96c32ca4145832503d2196436f868d0e6205b43198be91726068c790439b812a17547838fa3067a0e6a5afc035059e2d544a5897912924c145ad8f830f4a0e7c196834125aa3c1a5adc33b2e792ca636f868d0e591ee6167857b0f712bc65948af096af19642b885791f4a1764b804b298dbe1a34294873095e33b6c5948af096ab496c3bc876f1f5e21dc7d44b53865a0dbc1b38fad2c0e3e0a578c3af0dde1b7c5a28bb115e23bec189831711592bc6377869715e204d47d188c51e0e) (ReplayFast.packedGroup 6 0x25402084012fc501060008f69012a012400480411f3a1bb432e86590cbe1b7c7d480db1f4a013477d87e11f5e2cdc2008f212d86198c7d585eb0b8636ec71782cb07ca3e0c7cf842107a5044602497d681b700047b48009063219640008f6925ba02542c6878f00121bb436f831b0bd1025600480411f3a00047b48edb080202540f480db1f520b54026831b1df63eac0a0811126063e92088c5c30ed9036e0008f690012100476d80411f3a1bb432c86df0f0621dcbf08faf06324c0cb6780131df60c6c7d285eb1e423eac2e186631b7638bc16483e51f063e7c2108e40812b00047b4800908023b6c0208f9d0dda196436f80950f0621dcbf08faf06324c0cb6780311df60c6c7d285eb1e4205047d585c30cc620942e08e2f139a068448480e0812b00047b4800908023b6c0208f9d1f520b540268efb02820c6c7d5876b012a3e942bc97b10b864bf45198a270e6e1eda04ac0011ed21bb432c865f0dbe1e3c96e80570bd206fc3218f2116fe2efc0d28be8809b00047b48319001100fe4838a228013002401f80011ed21bbc36f8409063a22ba004c03f088e00fc0008f690532196432f800903760132046c1592d8101367d08efb1e42089c36f803f00023da4376865907ee10247cf8faf0ffe3e943c792dd009a16349de404d8cb200047b48fa11e421bc477d8227007e0fdc7cf86ef090610247d787ff1f4a1e3c2da92dd104e062c1408039001201047ce83d905063b6c0a080e1120623fc4c383bf301a11442088fa3011a013479f408d80823e7477d8edb02823c1c02e80b311b229bc321817c809b196c32f824b04de042c281400980823e747d08efb007e0f640008f690de21bbc34c868d03d201347908039044e0fdc204843b1f3e120c7d7818b0352209c48f89230312241447c83bf269611447838fa316463b6c106814104965f24281800906fa02341648f82809b00047b48407007f197c32e86ef0de200fc0268482807f3e8432e865f07aa3e7c01f8fa308a2025406d8edb00023da402780411f3a5f847d4811105aa150c6d240958cbe00047b486592ea23bec7d0865d0cbe0f547cf803f1f461144790822707ba32da01fc65d0cbe0f547cf8fa100823e740008f69007e025477d84271f060a5402480531db63c84164822707ba323a14ac04100025f947b4409581b63b6c0008f69063a3eac027841100823e74bf084271f523e0c16a876b0a86017c3ca895f055d00fe32e865f07aa3e7c7d0803f012a3bec06d80011ed2013cbf08edb00023da47d485431c5a044632c86950d1a16842d185db0f1d036e0008f69063a00047b486ef0dbe1f844574095808200047b480d3012a3b6c02497e4812b034c32e865f07aa3e7c7d0804100023da404a8f83007e036c029978e81b701047ce8fa101a63c841138c8f2f1e0b540098e411f5102ee32c865f2ea102567d0865d0cbe0f547cf803f00823e7416480951f5201f40008f690d2a1a349818fa50b4215e46c6409580023da432c8783012a21dcb678fa51b262c7c7d7409580024c0c7b4404180023da418686f10dde197432f804107ee0f54026c3d3083e1202020c0011ed20c4418686ef0dbe57d40008f69061a3e847cf803f0dde1bc424183111f560c3c77d86ed0dbe4c0c7d285eb0b86385402084511c42147c7d140418dbe1bb498185eb091632f201fc0011ed20f741ef8f21250a3eba000c00101b63c82000cf3f009a3c1c01f80951f52000402081710a5202ec7c182c70f2a018c5aa8949260a0ab419683ae817700040b885290dda1a544df8fad0c363c1c37886ef0d2e1a641d7836502222cfa020c001040a013478380411f5e00fc04a8fa905163e7405d82d1008a05945aa8949260a06b476b8f82835b1e54be2404d80823ebc01f80951f52000414581ad052a3cfc10282e31f3a0b445aa8953141602ec0228aef28d60a142b8804d1f050b8e0008205051606b403480951f5214a40568b030ae23bec1d7836f06ce3eb47c182c72b190a5600080411f5e01a401f8659009652cc2b88a95012a3ea43b78f9d05a22d544a982e314163e0cb078b60835b056c0a880bb864222841924041800202ec02081591e7d02060259754808302ec01f80951f521dbc1f6829712a24bf40008081035a3e9402085751f4e05cc79f41ad80021bc4376865b0cbe012c1718f83050a01b4071942c810302ec0408000817700fc04a8fa90ede0fb414b8949260a06b47d2829501763e0a171c0951f521e5416380010096254c5058949260a0a2c32c8f9d2f8a3c1c171855b0ae20132171c7570f0e2bbc19240bb812a3ea43ca82c701763c1c03197c5055a3e74196834f26a23e8a05dc001009602ea14ac001009601b459180a4809b1dbc163804c835b00fc04a8fa90ede0fb414b895125fa253c49180010cc617040208571035909de1fa8320835b16d432c81ad17d1025600086592bca3e94021877b012a036c79088771f5e198c5f483ed052e254497e89250b8201042da8571035b02b488581e9035a0364ab68efa81b700040238ae881772c8cb6040958002025432c95e51f4a3cfc145800101763c8477d8133008605cc0b881591f4e0c941908f070b7a22840598faf01ba4b4c2e040bb8cb2197c1009728812b2bcc000408182e23cfa000c0951db600041628f8304ee02047ce80bb074e))) (q (ReplayFast.packedGroup 6 0xdd406d840f08420aea13bc0090002100420486ef0dbe587a11acfc31e563ed47874229844e1242085c13725d9042679885c31e590416b8f82970ef23faa005c03b00723c72004c00907ea002a030c6590d2a1a34baa97010096168a005c1090013002400580b505b60e44069865d0cb63c942548fb700c23eec0a297c925ae25fc08287d106420a6c1418767169e1eac7de8f87065e0b2c1cf410581a60c9a030c00b07b23c9400484a91f6e28fc7dc8227007202d416d839101a60184be48903064e0b6c1c881051f7a2d3c1418320820b4be496583d9020a5c7c7b741058fa2197432d82830f121d9c3d58f87065e0b2c0d68c8d07063c22030c133026e3c247a3838304964dc2004c10508020414030800b016a042c7df8f251f6e3e1c0048039044e25a44b692f925ae2d6cbe4934b1dbe3d1c0998f0900d20442085c3f7020b018400582db0722034c1ec8277016a3efc7c38f6f00120b0cb2540618216018400580b507b200e408283f707f60fd47eb8f711fb600243bc9640820b02d47df8fb7001225a496583d9080210147b781051f81018600580b500c2143c288810b0072089c11a8fbf1f723d1c004896d25ae5f249a581411e123b7c1028228846b121c084410b801602d41ec8f251e6600241fb83fb12d23c7479a92cb1ef504163bc829680c3002c05a810b0f4a01847928f331e5e0cd400492cf12ee0e7416883f71e39018605a83d9007228fc1138105089e08d4004806112da3ee496b934b1e1209fe213837d1bdd08d632e865f04fd041624382db07b21bc4377810514a6120c1e0832d066a0ccc6f78f1482171bc4243800b05b60f64377810b046a113c24183c114a60cb419a8333058201cc78a427f9f7e5afc7f24235844e0f6451f8039016a01847df8fb9001225b496b97c9269605047848edf06fa58ca085c48700163c94084c2db0722034c1fb832080c3197432f842107ad002e03084570de2121c37782db0762120c082810b1dfe04dc05a800b1e3e042417092cf12ee145c1d0410b80c2115c37884870dde0b6c1d88483020a02d40058f1f02120b8478c92cf12ee01cc085850f0a223cac213837d05e9042e16d839101a60e8409981411da204441904109865a0cd41998f332bee3bfa082c0b507b2089c6498105072a0e4cbe489b10921041605a82e114a625b41cc962080171bbc37882db07620184243848308ae02d41ec832f05c225b496b800b044e294cbe483991925002e1ec806108ae02d419782e112d2261c97c800b082610444b6890f05421bbc37882db0762121c24183911e5604147998b5b1da2042478c820504523bfc1c4810a8453092c0ac826e820b0414084c5211e3104161ec806108ae0cbc05a82e112d2261c97c800b0822034c0828133028204dc7688eff1e32081496c400b87720eec00587410561041622b832f05c225b448786ef0de20b6c1d8848709060e4432e865b020a3bfc0318103046e141c281851706420a6c5908a56820b1bbc37882db0762121c24184570722196c32f838315d62ed4281832105320422030c06105160b6c1c880d309520c8206dc65d0cb6539a04ac24b0dbe1a34564827480c302d406d8061012a1f34004896912da4b5c05a82db04fe0e4406983d90cb210042048f271fb600e40c581051f8e1e3c2da832701ba17640a28fca820b209c4c3852d0eee239c96187910bd9025604a845908023f0c2ea8fd680c3036c04a845908b6117422780b507b23dc478e8f75080a109c28d8f81104e01842828105066a0ccc7bf82351e050416b248f791166109c08296391efd04163e680090f2625bc506880280c33dc47ba851b084e062c01c8ecd054202d4329832d06fe0df47bf8f030f9a002409b896912da25bc4c392d7121e28341de934b045216e428382370206041402d80610bf239045008f79133a1e4cbe0880281b7036c2548f70837f0b2c7bc40db812a116422784011f8606fc21e80da837f14847a540db88023e241978fc3016a0b6c1c880db0ff600244b4896d25f2243c5ad81bf1e960124102808d07123c2c085c503026e018c4e440db865e3f0c14182db0722034c32e865b1fae0a6c19387d1169e1d9c7e787910596036c52b8d8281b70cbc05a8a3b0a0e0e0c11b8f0b026e257204ac0b501b60254085840108123c9c7c48fdb065e23f498d82e082173d947b88f1d065e10141708f8112d2261c47e4095816a0f64145803b0216062c04a40db81b602d41ec80950072062c08582811ee225a4202898711fa3e02140c2e12a560cb478195f700123dfa085c28d0e760b9a04ac0b507b23c9c78e840500763cd43bc829712924b3c04a80091e65036e06d84011e4d036e05a827f0072062c06d898b11ca25ac17382e10e8e0cb419888e700b60ae420084271f85036e0c58039076202d416d827f01a60f6447e83bf14461d243a282e712d2238402d80db05b6104402d92e9050a1bc4377865b0cbe1a5c72082b906fa232c24282990216046c14081bf2d820a542228dab17a60e6473d428182820a045d34295ad8211146a487e11fcd0a060a082d5173a2f0c7f141bf88023b8a06dc2850de21bb432d865f01a20a640174095a59e062417382e12a561d1419783bb077e10440c58eff046a3c7a026cf891f36102c7b2404183d20232004c3352c2100060008f690012) (q (ReplayFast.packedGroup 6 0x12a402d86ef0d2e230c1ec8039007e002c081828f129625e44a4818900120004084850f0a2e14547938fd71f863d2c0c581311e15062e1bb92bb0496113c237850b11da3eda084c3d9007200fc0058103051e252c4bc805b001200040848f3314820e94b178f2b0266050477f8ed1032a3c62084c3d9007200fc0058103051e252c4bc894f09aa016c00480010212113cb1782291fae3c2c52083a51f8604cc0a08ee3032a3d2a084c3d90012000401c803f0016040c147894b12f2042495d962f007e002c1ec803902060a3c4a892d7129625e402d8f151e163c045208227046a148464a4109865a0e72081c4a9007e016c7bf8f1d001600e400480011ee2089c0818f030a2e042464a8f65087245ba098c13706820e7a081c137020504267bf833b191a1bbc34b88c31942145c45d87351eea0ddc781410386824d2c960839e807f100437786df2c6100e60048001007e0c1401f803905860024000810306123dc2081c039037e121c026c6ef0dbe010643b88aa807f00e416482c300b60e440698659007e3c740df8f7f1daa3df4af28f770ee6170c0818a2f25a217047c08405065500fe0988039059609f402d80d308023c9c7e98fd71f9e0fdc20487c50f3204247db8fdb1f8e209c3b886630a5a281497e84308073062c01f80d30dda196436f827700721e3c96e81090bd23e4c2c682d51db100e601f82771f2e062c1458f1f0072016c7cc83d91f1e1dcc2e18103145e28cc968892125ae17040268f9b044e0ffc9a580e11f0e3c140a0829903523b640208f3a84ef062c00483050001062e01f8f1f0072016c7cc800900020f6437786590dbe3d9416882cf1f263b64af28f8f0ef60a5c4a9930702063e5c43b83091155040e3e292fe812b0a1c32e865b012900fe25482770206002400083d903161d3c3d2828d044e0a0401c803f22de3e541968371052a3c0c7ba8137269614449624295a2de3e5432e865f05a23c449a589031de64b2c02582970ef63fa2146cf7105a23f3a01fc411051a10842138f6f007e3dd2146c41105a210842138fbd1fc600fe2288511007d0a0614082d1059e3bc2140ced505aa3de20c5c2770206016c0c5963305760a04113828d084e0a52146c51105360a347bf429b859e3bd4146c439067e32a20c5c27701a600240008391051a062a140c2811ee1062e32e865f05d6062caed42959eea0b3c773428d8012000413b937b01a60e440c54281859e3b8a0c5c2870cba196c1779479065504c620486df0dde121c45741098dda196436f878f25ba162c2f441058dde1b7c4574103801200041ec86ef0dbe040c20484012c3d040e143865d0cb619640058f1d05a20b3c7978ed10dd61e94af28eff1e5a02cc09b877b052e254496b80dd021202563eb93b080b70024000827700b63c7404a82c3059e3c7c76887ab06ea58ca04ac009000209dc005805b1e3a025477f82870722034c1ec86ef0d2e0a3c4a5897905023c7c3d58375051a127c178832b01b62b442078a8d118902561ec827700b63c7400583811e3e0b0c147894f09aa00240008733093e3c9c22785170925016e13b800b00120004143839101a60f6408180c90e660dec227849f06562d3c1c081051f123dc47e781bf051e25244a8894b031223ec4bc82950a1e14547e1818b08de1d3c7db8a2308223d2c32e865b0496142ca6b8095026204cc0ac816100b63b8c7e5857b01210a56143839101a61ccc24f832b169e3e240df8f4b052a14847e1833708a50a56399849f06f60a547e183371af90a561bd95c701290416081822704ee002400082870722034c399849f06562d3c005844f0702041464f81bf858606fa0c5c00900020a1c1c8827701a61ccc24f832b169e0dec06487dd0cba196c34a868d0ece036c3fb8787255a103c3048a8d12023f847f190171fbd04161ec81051eca0a3c4a784d50a2e1242082c3810535040e13b80090002040c243822703160a540828f031e0a0b3c3d583752c663b3a082c27700160024000839101a64d2c48192cb06560a1c5a7810501b61eac14dcf6505a23e4a082c3d9081e04147b284212b850a560c5848704ee002c00480010fba0a1c1c880d307b2197432d82952696240c48292cb09aa57cc7b287ab051a1d9c195844f0f0a1244207851114963dd214ac4870fba0a1c1c883d90cba196c7818f05051e1eac146894f0ece0cac22784d50f0a1244207851114963c3a0c5c48704ee002400082870722034c0c58277001600240008287052a0b0c1ec828f129625e41408f110ede0f6428b8498852b0e440698f032696240c97c82951ef206b616581ac852b121c0c5cb4f0655040e13b800b0012000432c810304fa0a547818f7107ea3dbc059813700c60c240c58f7d05360b241658ed51ef257947bb852d0b8640c214dc339026e02cc975806304fa4c1446c87432f890a561ec82c3051e253c4a592f112f20a04785830907ea10147898f091e2e1dd46a34281826e2a42081c27700160024000839101a60a04184849f0fba0fd4202828d1eca3e6c7c38f051f2e02cc09b912d129225444a5890b03124b5c47d897911fa037450d85b50b863e447c78295002a012c17b8ed9065a0de4167805d264e3e342588102852b1964a0b85571f2615c42c682d116023b62146c7ab06ea207c00e82bc85030a1c7c4832b0f56) (ReplayFast.packedGroup 6 0x17ee0d085fa8cb7415ca4a82f48ca7007c00981c08c67374465181a3184517e606682508bdb1c4442486b90ce6567a2f2c4c509a234ba2d1c7110cf1167638097be8b071f44948456f8ade37342628dca8adf13242678e068ab7220c10c84cb2b0e51ea2abc1a50aa1155610c93fd2929154629c862b2939153e1c88147027641a22a1c33f03265512292c1c90d62297a288c069025a04ac10e95c53021135640e8ae712c9131e22a888d062e0bf44548809090657a401295d8893f1d6c99444998e2651f224bcd811a36134c6e343dd976218bc6df405b87ba147c1d384970932016c51c8d1480b71384220805a89330e9c6c14497874e360c1ee84970d3a259c03384cf1b91125e1ee84930882125c26484c11b45125e6cd84cf1b55124e28f8a38890b346c2668d9e87bb110422585250a3e462422383dd1152466c188914b07d2365a1eec4470a4a147c8c48849037a365c87a83e707ba452c8c1831105f2497cbed405b9a26016c6bd44718e9e1d64ac9445b94da533a22cc6130c2a1fec07889ed1179115ebf8943a877718bca7b81a71426174c2be43618d7e56f202fc77311c6017a17dd67925c606aa0ddc48f023f069c85180e1a53a4c82030c6b313a64c64a28405f8ee600f42a04033819204aa005c6a508ae116435286590cbe00cc005805500be11240e0405f8cb206ea005c16302aa1bb436f85e90622057c36f815502c61bb42f482ff000216d40ad813300be19ac030800b016a3d5c79b83bb01231dbc169925a80c3002c05a8ed51da23bc406e890325965c7c1f383ed1dc6228477b405f82be056c769800b02be1b7c0aa81630dda17a417f8001016a16d4099806101c2047c2b88f3b00be057c0b181331eaa3cdc162809081c3002c17f8001016a16d400c8b4f1e76017c7aa8f371eae0b142bd809181ba23d455840618b6a3cec00580b501ba23fc967845b1ebd00ce22c815f0d4a058c0aa815b0cb21e3c238801900663b4c7aa8f370b7e3d6417f8061000219ac5a780b51e763d7c1628abc80671a9422c815f02aa058c0ad847100aa00c409980330122240c0708f19044e0bec7a5409180660d840af815502c6056c23880310cb21e3c09992cb11ee3b4c24285550e9e4b5404844858cb21e3c2d1866b01233cec0488f3688e3196455d811e806704cc0ad815f0cb21e3c000816308e200ca048c05f058a024492d85710ed21552019c0b51da63cdc7ac803301ba24249838a9288e302d432c878f2eaa5c040308019006215c43358b4f01ba240c47f88f7259e3cec22d8ef51efe017c162809088b71f341a382e488b3057c0b186a51eaa1a9422b815502c61bb436f85e502b616740af8ed31ea615dc2de8ea688af05540af8ef888a720fc417440f8ff20202205c7130bd10a761b58adb0f3e0a74304816326124aac40d812d0e4222fc126824f0816103c2c992a30c961c2c327440f82c61e7c304881b0fb62c4c34686df0e6255bc2f580bf062603b4207440b8c12162c229868d11a10a761b5851f053a05541d741bb8cbe06ea14ec40b053a4c0c18897bc853b102c3c0879f0f82160c361836b0a3e4d8c0ad8adb01e20e4414e881d25564ab440d8b130e421f6c1948457049e13fc2c793430dbe17a4a9c820d0aa1115e24384ab1bea115c1488d2b1bbe37a222bc4a30a050a7620587810f3e1f041b5851f26c62bdc56d80f1072212ac38f810d022e2b1457a845915a222fc40594d7285219742c781c510ee10a422b882f0a060ca40cb8471108252b414e854f08b612146928df1195237b46e7823f042212460d3957a890b34ac11f9057136e375428c848f1961116e6f98d291ba637fc6ee9665195d11661b5840b0a3e4d8c3cf811715ea0c543c08ac50e3e1f0457b887709464f8c28188a708521b7c2c74457850e2a34b2944538f022074955812d0e42093c2c792f30d4a1ae4a1a855a88a31ae435240c78f3e1f4440c88c1117e58243c08451049e10c4b4c80c72b6e1be2228c7810b1e1a9435c855b2e025a64126829c88174d8c1d6836b08161c7c308936302b6045c3cf8413158a114445f87c110ee21ec3be89ad114e128c36f850308521a92228c40b0c224d8c0ad841306d61e7c40c87510f8110c60388a48884b1c4c2f244138d861672205c36b081605540968003075d103e456871301dd102e56d836b2852380c3cf836b1626179c56d840b081e1d5483e440f8c4237f2205c36b1bf1101e016881b2b22205a202c3b300cd1006447889114ae564a1ffc3b30782307a1fdc6b52b3d0fd626184c71b950f5e009946687ab068470743c189820a8c73343bd842e1094a7743bba81603721dcc4431789062e0c59022873f0b4c8a4439b834e068462c433f802a5152198c3b31ca50c262258c5085cf1ae4173884d10f90bd6220806685df069467642e78f021dfc93d41a9898606a44e242e3a52e0b863808a3c856304d481142afae26375214dc00714c50a5623283350a31062e0c591f4851f026410642818f5215ba13ec6070add09de0eb825f04a508d6a0c826e80a7014cbf04229868a0d348fc41bfa9e619f493541a99076269a0cad037059a488a0c5c2d3235504c60f1811504b1042632f9168820718dc2d6945b280d016e6c284d11a1d00fe32e865f08de107c1eb4039896a12e47024009807e0e4406984a90656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc4878c670bfa416425d8de2847b241411e894b1826118651c885f0a1e359c23084550a05252e28782730e0a28e4a5284ab20b225243548c6700ce1c4c93981d32cca24fc52f8c3d0ba618749d1850318a20db41c197190461252651c84ab20b2221c6328c472cca30ec491c84b0ce108f64828291047a221c60985d79ace354410b848b1246175a11ec291110e28e425584fd20b210f411e86a918ce314461e95c1124720c4338c7f90ce108f61088705185231946278c3b0916069c117893120ae5c8411e8c6a921f19149534907839208440d1870524ea08ba482c9231826248ca5287fb110e217c10884a128821874323863f1216243c4828907129216a408094cb0d0e518a4a4cc5f037630da487d2732cca243a250c211147212aca52885f0a1e19841398c730d521284628848b129230ac281843d037a30f40d381bb04763c64abd8c61038a08f436193ff18d9252625584fd102a019c63681d30c42297a250c6a915422a7ca52885f05221d8c0338c2b2cca4a1c61e86210c56212c250968b18da318445494d70d865782492c9c12cdd248ea5287fb147212ac0d1905912265104323863f1aca151c6b64913947212ac82c885f1ae6118469589131aa24fb42458d1d0ba60e4ca5b4913834615446b286c315b22b5ca52888710be143c1488067039a4f0c94c88310c4221f46b687bf11ba202c420844c88c3118427e891292431a5c49f491fa72e307a48bd3ed09162702489cd5116b2019a487c943186e4fe4619490b8e1a5294443884b10723bb44534907ad2a10f461281bb1845241661681bb188509de28093610dca09da47fc0d92c19053604386270299234625784bd1d11232e07f85ce8463085c2458230846b08d4a3a472b824a4a3a353c74b09fe078c43586410e5606149b686f722ca52a22d5c2c323950b7622582dc86c3188476242dd85ba34120a5c01302950b7616e88d10bee0d84638440d81b21c1c2d4977127710d8646882dd0e1a13841b08eb5081a2fa42d58d711d9238040e480fb29e21a044a18ebd122e5be4ad58eaa8b570d8475a88d105ba10345f4870d09c2113c26e928d041e35c476481c90d023af4b7c8eab10464ecc71c440d8e1a1274270826d2a9a368420685ab1d563af4a578e0113d6251c3538d708b573b244838ebc85bb23448638e8718e216ac468870d06c23ad438388cb17d20364b448933120a149cb7c88ff1ac6111c04381bd1a6a12340d0900505ba41c247fc1c91d92132c22388432915232e3868da11d7916ae7438c7111fe234438683611d6a1c1c4858be9119616ac76448cb8c4603642d487072d36232c49889d92792172c2438aa49197415c465490b94a22342483c8011c0124166b59689088e3afc7198901891a4a522d5c8830b5635c247fc211042e3532468cd0518e223441b08eb511fe3d8c5f48ec53002111c50a8e39263240cc17a48ff91a235c422084e100ce084447f8e01275625049958ec9254a370a47fc49d088e19d247ed6a10c9923ee37986f508fd23466828e8718e2234422384411c7223d6ada806691a331bc74288f518de0d8475a87071ade11047329495127e174c9c088d091f3186c46cc6e10de622aa41dcff52a064a921b0c5b510760d849b58ec486c323641b0948891eb110451a8e651d8e265c46848eda632070a1b0c8d925063aac46c836111d9116610c888309961162476c8d904da2fa41328c711d7a29646b848e381fa158431394ca91b316d441d8ec491a3111c71b488f8e264e8a0a7c22b1226053a41dcd050b3b238c41d88d111b2167475a8ea100ce12b424581d7089e209438987f9110e5294b3f943708922d9c45387fb1c0238e4423883f2fb60ecc5538ebd11ca2fa4447839701fe14644db89a113c2271436a860091cb1b1c12d8dc3229e0a8c8ac48d991b2238e221859c91b33ad441d88d1104a1c842278713110e089438987f9110e113c51c88a70a062d9ca4648d188961672465cd7129de380245fc0a30f811a7e4d089c48b3b1a7c45f8c71104a221c0c2859d087a38e22cec825147212ac2ce48bf88821a7e41d8eb5117e31c40338713104a221cada8e3910961a7a45fc8bf00cd230638984a70ff25ad245fcc712b6a111c71c48af84b6259a447c6291d79213630d802c904b20947644843834238e241dc83b1d69039607293cc907711547434825919a3a822cecea11ae23414247859c90474e8c743467585d61374ace847b111a22ac78d928c84d709ac33a47ff891e208a21ac0cf08e510ce2198435267d08e696f82388fef1b0412f81d704191fc604393a7029d183603a86950df2183483c402b805600640ff81b881071c8c1e983cf2f1a20b404147b980925b0a144c2890506440a3dbccb9186238847138e1f1c4a1e4e0d1855087375d6c61842ef87360bbc5fd478791aa22a23bfc25b0899120e44693130dca120a3b8c3ed24351db66f78f9502f11da6909834121891d5e0cb81e68eab2d6c8ed47458f4a5ce2309c5330a6a184c01644859b0212143a24751a92a533c6294749a6e60206040859a8e8f1274a4247459b82346c64e905918391d0e3818ad48e831c44444884311551cee19f8025002a1c44acf85a30d6e534a39bc4d318e91a7610881c924ea047234bc7172dc919e633c90c105aa3fe233cc2cb05924002339c33923b5) (ReplayFast.packedGroup 6 0xe5c28c89b7137227842e9822b01b2359cade92831ada232c6b2446b95b22b5c16b42698cc2097c42f8449110e230c3fd83c108c21cbc134846b2a9a115c9399665128638c471a93f91c59115e69c8d671ada35941acc1a70a8d0b669ef82d790be1b1c16b870d288224cc4618721291a295c41c88a70cba07e42c98eec85af57843868847114d0a6e3ad864684ef20540168a5684bf1b1c42f872103ae402c12f82771eb64d84c02863b0dbe1b9435282510b0e112422b87f680bb08f4287805d0e9a0b6414d8359147252949ef84ab09fa2054033846105ae5994bc98e3488c32e84b328bbe86b30b64354844300ce28e427b8359091e2efc69c8dd508aa4a247184425a5ea528a16cc449234a0b643548449094250dc8d2888f147213fc03384ab10be143c3828461136e26e44de89a10ba61eec50c94f705c21874314862f119e069ca38822b27963a0c73f80d30a6e16b421248cf83ae1b1c7168e351c624ffc94783af04963d0a230c449094250dc230888f87321e761cb8d8289431c145df81a7091e28e4a1b91a509fe2eec5e8806709422ec23a6c05d047a2fac2248e3b091e1d34701879d1ae6084487c94e08f3b1d345578e03089238ec24791a51d16085c25784f48e9b112471d94370baf35cc2b1d6650781117eb3783bd895e2702047c217095a13d202ec23d00ba0a6c0478443147212aca5283bd0a1e1c140338503102a0db41c182d7042249cc0e99665127e546c70d8e350ba6187431282311c5a034c051817c85af019c3828d511a72458c68e82170916069c16b966e8783110c03343bd8d52217c3908763294a0a440338359090e123c28b8d391baa2c1c5858455042249cc9438e310c3a55ec310862b033a38d4716880b101e028c2b293730f0e365c58b82a3041202721acca3909561b1c42f835924e6599482b8dd51b2e26dc9cb43599a5634e468e81a707264e5c15189b7137226ec4ca87bb12c2105c1de94a0811f1b1c12090772a3e28e4a5284ab09fe453c3fd8067011e0b66245848f1c35023e12d81d7011e0b641ac89310ba626544d089b90a324e5c6cb83b3082e0cbc22f4359842e096c0eb89cb0e0a428c82d8b071b2e06741c982a3041a455c04c815b2ff90b6610b87051b0637540d3966f07660b5e27a8931126a26544c889ab082d023e6d48de91c360e4c9cb82a309ea26dc107897104a203c41ac405d826608f436381e910be22cc3828b7116da175c701888f1d16085c24584af053638ec0d38a39294a1fec47784ff2dbe371403388cf0546135c1d98a6714ca20c44198835082e0f0447b887d1336267c44287b312c64e2c3a682d905ae0d6442d879d006a01742b1808e91df143c9ef488fa0ee35cc2248e3b2cca0a4403345d7848235cc2248e3b2cca5a5403345cf8de2094226bc3b324d254fc4c7867f0cfa4a6a250d05b277e4e5a1dec83107c621f43d982d68537112411ec50f047a0ef42508b7f0b9e4ad4615829b04de304c9589429042203ec25d870b0c3a5bb406c8c66853712842e792b516fe143c8d2940118a2019c25685d709ae319c38592b10496092414d44d7a802019c8d28c51095a122c10b870511fd0a6e28792b500ce314425685d718562dfc35f885f0e4256f49418c6d18c203fc26b87fb11861bbc14d8c2b075e307c15190bc89af03fc256848b09ad175e0338c2b0d7e0ebc60f914f23c1173e2508b7f0a1e1d8cb4a8c5100ce085c24584ad286e09bc60992b1282a1c2c49f918518cd15f6245848f185d14ee3868887109612a445544d791de173a250c6bf0a1e128413784d68943068c35691a5286e500403381cd2a5e4f149409319106237a45e889bb096a5e0428c84871ddd118651c84ab0a310ef611e870508c214ec2be84a1052230ac6098b7f18a2122c21e83bd034e30f2250c50f09421aa46158c1300ce2dfc51c92892cca140c633888f187915f629d8461047a5a542508c1300ce2dfca5284b7102a5e4c63644a1982212844a4453b88c2143c11e82790e9650dc42f8c2b28d231440338b7f096a221c10b848b0a7626dc4dc89a10ba651c49e48c3d1246319a29dcc2b096a4ad428c44f59382428a230c23d120a118414884f50bfa416425d8de889eb08f429d84610522221c48985d688c314ec2be84f5095641644898460920b14ec3b196950afb019c31c81cd2502354229dc1a30d5a143c13c885f28d21d2c03381cd2a5e4f0c940892910623a2c5e885d30afa221c3388e7e847b08f4065823d10be51a429d890518a2221c51c9437042e122c0c284ab1856019c48f8c3d07662c6248fc887030a019ca1b8c2b147212ac42f946918a2122c10b94a515422a7c382884b123e268c4ed84a92f7a19c445587e50fa21fd463386e1129e2a9c963845318c20ec431585392e22118a4a7c7fb10be31b440d81b311ba252c630491f9372247a4a5c6c310f9241629d8c728c8f1d7c40d453b90be51a429d955903461ab438281cd2a5e4f0c940929912524c6441885d30f76285444380e90ce239fc52385510b7a3a0c73e822b258e121c37088aa8a77068c356885f28d23a2c9f68935263254bcaac423d920a08f435f890f129614ec6078d41039a4f0c94088311a96128c777453b8d7e243c29d8c452cca30d4a208647121514ee2fe863920b214ec721494b8d7e243cb4a82911ace)) (q (ReplayFast.packedGroup 6 0x22f2156c50f12ce13c496d827902be5b7c88e42a7891e068c25e8859253e073458a425f98e62db45b8805d0062023c10a83d90bce062625e8859253e4f0c0e68b59124e24a498c8839132a26243dd87772f82106c1538188842b085412f894f0ccd097e10a8e3f1d96097c221848f00ce00e447b8e8f055a2fbc1dd84551d750ab6033825b22c237246f782a30946456a12fc2151c7e123c0d38ecb0cc206f463b825f00ce0ab474793ed095e174c4dc82b30a310ab63918ecb0a1e259c27892db04f2045c0af8161103a4714156911d05670e4c6e442ad8a2a3c8c88f91250c4a0d44758910d0d86003212fd29f278607345ac892910624a6441c8e8f0ba614dc11580d30b7a541c75d4215842a35dc25d84491aee416463b421588923b2c63b85e7253e07345ac931925323a3c50a93a30dc21c4c75d9801120a18845f78eb1258e3b0a047c03100ba38144668e028063017404794410ea200c49d0948f0377253c1e0846103760854b3289391aa1085642c8d391c36084493981d30916116c71886370c8238d43688e2c8377118430e870d0e0a22340dd81a7091e5994251845511b622ac6b387e510620364332822b1aca24dc31d89df278e35b20ddc88d0e1a1c1469c927303a624fc3dd84a308aa22ac71888310d022b5471a863b1c5900c6499870d28821afc330850f048600c413782350cce243c31f806500ce218c55480bd091e07cc27782150422209c63081bb18cd08566a88d6504be359a0f9c0bd091e090c33081bd03e612fc41391392e9631820f9cd651ace115c29c88bb227102f661e93851a7101962b19665182635944828d668063090c33081bd2882187438686bf0e3a0cb438286550196248438c806500ce218c27d81e329565d1c709821503e6085c24588830966416c49885d3134227fc4dc846308ce119429783b10f9e02f4a11843705ca0acc4b485190ffa0e640188c1f1b2e4a041db81cb11c107ce6288e1b1b52123c1ea839903e508565bf8bbf17a22ec435695c127b220c45f0894910f901961968e130bd2019449c8b591879019625c88590e32090c6288b2d1662386c356929f039a1b24247892712524c644ca85d31376106cbe090a30456254c1da879b00ca085406b839926620ab2490c0cb0486510430e870518ee38fc5f7848f1242019c27d81e31b920f541cc820f042e4a34491492196b2384c7474751811e510449986bf07b210f4079806712a2112431cc05d0a1e17f41378639121e18fc10b888316b2319c6368c1312421d424a8c08f087a019c07983d900ba4e84065895112bb17a431c848b16b2085c25c87052f7a1fe463380d92c1a0e6460f46398972216438c865518a22cb459886ad253e4f0c0e6892712524c6441c8995131227f43dd877708365f043cd81888bd32dfc5ac8bd08ac730f431c8d388487069c0d18c3c811f017412185e9011e253c4668d730ac638ea4a7cd770ac638fa047c5e90486023c4668e13129d254e25c8518811f17a412187051c7e069c2478e131d1e416c4988935088626544c880670766023c256841707de0b0c6e445e98892090e2f482430cce23346b9938518e5199e63b8d77118e38fa121c6610bd206f4382850f1c26199c4668c731d1638ec3e581a30d5a085c44184b3270224e441e89310ba6019c34489a1131226e427d8739117a119428c90f50ff60b6c1c882430715199e70985e90e0a143c7658c771c7e3a3c3549381290e56d4ae0883d0cce4f5c2e98067106207142bb8a1310c61ce475886f10dee1b0c9ff8671238a291c75d45e98bd2254c2f345fd98ee35dc2fe8e8e92a7254c46684b912ab35cc82c8c7292a731dc31c8d768bd31c147098951119a31cc74581a30bd125463828c7703463a3c2f4d05b0bd224d24a7ce8b1c7624e41e049498f7a1efc2c993e30cba49c4453492398a638746d583d503e7021410781eb03e6096248fc895082215f494f93c3039a24a441c88312502174c29b822b01a6036474087f928de19c2047c48b011d22067088e49042e428a2bec57d187e312c0478c52906f122c2478e1c904f0844382822f126a4c6482f47cb8916123c70c43c7911a0f1a368c6ab0da117a698c929f0bcf10f403345af877a4fb22a4c1ed0286047208dc11b04a10efe2f385e90a9216ba081c70b0205063635280071319062641386ad0e321c1432a93e5106e220452188bd03121f2c1df818d1405244e0438a7e912b069c44a473989f61ce2463c2110d5a123c46348df91be4c82097c8590e32533c0e9812e920b073496448f7876623da47fc1d704b6272c12886e5043622ac4538099062a05e247bc217091e2c62477c6ab2e59233e845908f06a24202463c8b52072428a447c2790e9520e6382934f12aa03a23fbc1a70c651f8e879918b0cc646523a6d38d0fde4d6a397d0cb259a481a323c6e10fc517e646488c70d46602227bcd11174a363c6c8840d8c461032250c21111c511ae40f87330bf1075600f81d5287109a619196db064d097e10b81ba847b54bc9ce939680bb08f402e83c104d2112412f846b10be221c46187fb147212ac9399665128637549c580fb22f2365a235c21110be221c46187632d2a205403396651c3638d42458cd311c638c49418e2c84bf217c224888711861fec51c84ab04d2198412f86c71a72069c247846b1a56) (q (ReplayFast.packedGroup 6 0x27c04c802f0a0a5fe408783a90dee05e418f88a6896b23342309339095e104482e84b92bce14c463981d704b606bc98189cb1d16371471d8b6f27a20ecc04c89a5228e403c99582c5082d1186466841d836a31ca05cc03101ee107405c88cd086f122c74540b9919a02e2070c8630d72196421b40b983d2062435c86590e461c4442493392bce129402a80e12b3e064c0c880e510c60b9c43e84630b1e02e2072c0671c76265c74540e1a67207a435c865911661c8c287843d01c2039428296c508ae4fc48f740e583d21ae4252850f16de03941afc86110ba45ea072cdc516de045421e93390362579c02a88490e2207a435c86590e460b9c43e93f108f222a437986f727c654cc3de81e128624ccc75695d501ca03442ec808b208a0d7c0be441d806203dc153c4af031106e624584608313233476240f781960a9c3918031083a549c25a97750cb21ae438888492672579c02a84af0372096c2218189022a03dc37b8a771156229c0518315063e05e20dcd3392bce015442487110d72196426381b9032212f4431887d05ce163c97144bda672067463b84ef097a019a277c7011252174c82d8e8e898f4ce40ce8701087a3a3c82d89352632019c63b84bd8d6254ba25ad5270e463b1c5ba8eb926721c1c0ce84af1d1a122c82d89310ba626544dc81bf03ae096c0da9705035e110c6e389cb013e0264735905d09560ecc28c84170592403a0dfceb90e0e4ce40ce905b0ba626e449a93191262265424595e700aa212438886b90cb231d425a8e3d2b3e06fc0c88e6b10c621f4173858f0ab112d621e8e6b2a5e12b49cd851903d60b246e344af90921c448134437801a10da0dfc4ad037d119e3159786883b0a9c018850f08663ad451c84ff234a019ca1b885f083a3b147008e391d0e56d41d98c710d8e096c47283d12fb65fb43a9875b117e21f220ec70700ce52943fd8a390956112476287151c023a1c6388217091607346e182a3272e0e4c4db89bd2c1a25c44ca8a1906ae105c20e933d08ba1a0c2db8a0088c3123c70b4433910e217c39186590d721c4442493392bce40fc455887d25c6100c2c781d70865115e0338e0305463712217cdf71cba0a8c6de43bd8c2a00b2153c031085e16d439183bd054e196435c8a870e1e2124af3979b2a4e154c22b84610ce21bdc231825b01ee110c0c4446391164ce442486b90cb2567cbac819127c64c5ca99887c88c34ce40ce979b036a10f476587011d1e3ac463b806720b61abc5e4445f8ff25ef222bc723043e223405c43bd85660ef2219c887030a11321dec42f0b6a167476241898e46143c28281892d8a16948ae8b1d15f20a8c57242b39092221c33842a78b3a3b1a14ac70511bd085627d912e84271c5ca5c41f38dca4cda047c0d9011d06260c48e49095e37820ddc399072e36120c4c4b5095a37aa070c4b90966391205ec0d924c5023e070822a80bb122c492403990ee22a2018c05d011e510401c8031291e11240dd406588aa38c2018c039011e5104499870d0d7e00c402e86610a1e08d4137890f0c7e02f42fe8509031201940338863155207ca0c4c05d0062023c01c80bd288224cc35f83d9087a18e403340bda882143c499826f0c7e20740bb81610d7e243c38682350e3a198407981bd0486199c032806710c62aa40c480bd091e07cc1098f23214a4494219843506a64762109c4a321520d0489a4189985637544638d2a8073023c018805d0e0a4e8406582b3077a090c01c8189097a08542478295072e084c4928c508427123c3828519137226ec2e987bb26324fb4851822b014e03a49a781eb165a084a14ac48f097a1c145e88b7f042e220cb3786ad0529085602e8031011e0acc9d080cb077a00e40c484bd187a386c157891683131c146158bbb1bd2375410b848b07aa360a01cc08f27420ef41218661037a017401882b301961c3435f871d111a0ed40338039042a062424782a7256a2dfc28c89b908aa174c9ca8c66831330f45828b090311085610a8c2a876b087c43181e309e24b6c30686a51e5614541da43bd80ba00c404782b301964e841ec843d01e6257403342b381964e847028c7717de0e5c159843d01e6019c5ac8e8e8567032c9d094410c3a1c343828895056620dc22b8461077a117c62984af27b5117e382889508be20dc2318519137226ec2e987bb26324fb411590a3014e03a49a781eb166a084e10988350396244a231c1e3106e12ac2578922877b20dc72483bd1101118641b8c3f0b5e387222fc8371782117c5e94457906e10442be8b59123e2f4a159d3a1112a19840de80cb0e1a1afc38e888d05660ed47088bcb091e128c22a911b098e398406c9070876b087c287886303c64b6c30686a5075e3c8a159c895096a0acc2478519137226ec2e9931904564a7c5c080d908aa31a2159c215187d097e33087f6842b223438693c310623f72047c03100ba023c10a88cd011e0174018825f089238ec2eb8443089238ec10a8067056624e474542b380ce5b7c2248e3b042a216424781a7097a146427a89b713721b644c485d3117a08ac4008ec1055a2fac06c84551d6d0ab608b916084bf023c639825f26fa35ca12fcc730d5a068c047805d0062085425e87050cc2097c71d81bd091e0a9c03382ad1d16085c44193ed052b20f449885d30d1226844c489b9052a) (ReplayFast.packedGroup 6 0x208c0458ec90916220c118851920c615520dfd461295d06ee37d87070e621cb49f98eb48327009c01881bb032606fc157844303be4ce40ce835f06c2123c32b8935263229c44668c7686c3233471f435f83be23346bb42b3a2ea45fc1f19144855f06ec0df84431ae6077c6398ecb1c7612fc247973f06be5efa0efd33903be110cbac41dfa672579c02a853110921c4435c86590e42221cbdc82b308861fbca69873b03be150a0dfc1bb0a1e3b143808d711c7220942478a3909565efc2218c70832700c401381bb037e4ce40ce82a7032623340338d771e9238fa0c9c2a72672143c6b996e3032612bc28382af00ce38ec6318e8a855f417471e8e6b1d1a0ecc0ff918283270a9c0c980e598e603947654193a672579c02a819310921c4435c95a1054e06746b996e304220abc0338c73092a54ec1afc7070d663adcbcd8eac855f22342878487265a5d3423f42a7abce14c499c88490e221ae432c872110be28e4a5288872f720b9c43e88ab0fa2237415384530ece5d640fa858f1dd90a9e234905c837f143c0df88251d8906fe0dd94a50ff63b142ce8d711c72019c24781d324e625044a190572656279c4db8dc3272e38043b188151d0e3af493683612d8d06ee21e81bb037e0a9c38881b5119a4e8c26342a7837e5dd40dd41bf910e06e42248a39095652940dd884b0b3a35c40df8487091622a43fa954716ce31c47438525078e0d84a6b8ebc837f16740338dc318e249cc292905706c226dc75e9397102a38020ddc43d0a1e06ec7628711267206d41398d732dc64e8c2838403086e46220ddc8871d8a06e699c840308f106c6318977682571ae443e411b8c3e511204fc47b2abe120202ec5650825009e018809f00ba046c01395e710924e84a8e870d28821c8c431843d03c64acc173812b0b020bea013c50f2742009c226419f932e019a095c849150e118a013c4af274254740d8812b004e4ce4af3805510925474a2086bf033e121c2458479203e117c445941710fa2cbc98b419fa672579c02a8537033a2124a8e94410c3a1afc287845f282e21f4430885d13e64fc4445901f0ece067c28c89b90d162d720cfc4b909662c3a013d33928821afc1c8819f004e0a1c254845f24b104ae9d0812b2a3a510435f8b79033d06c6a8e94410d7e2a0c0cfd3392bce0154424845f282e0d7c43e411ba8824e845f481bf0362500421e819f03720b8c71c8ec9023631c40d08519137226ec74385d32632085c9e481eb1d6a021c0dd411b91a2046a0cfc88d274206c421e81bd037e1c3435f8723033e0ed20d8c2a7037e2fa4a2093a112661c8c0d8885f298a28e4a52888709560924122824b0a7606f415782e318e206e438694410d7e068428c89b91376174c98c822b03d6036409a80871d6a3bfc32086710d4a4a8c5a8906085c70e5c70042af83722fa461c8e171c160abc10b81cd0a3226e44dd85d326324f249ab8eb50c8238aa153c1bf274246940798ec9054e123c71c42a79c7231c45f481a11c02019c1cb895308aa26e475a85d3272906fe709943717d24e84a2086bf0e4606c4431843d03c613ec0de8ec91d0e12cc6388e391b8606840428f2b27d2401a0d8cec917d251046388e8700ce073410b848b096606c428c89b91376174c98c93c926ae3ad40ddc6411d5506c65f483991b85067e4218c70825750dc38486590e46217c95888871472230c122824925465a1c37c411b8966379207bc1a1033d02f61f88991137502e6bf8927680bb027c01880b9017a233402e83c100ba2fac07b8b6511661c8c28782790236196435c871110924ce4acf833f2eb2007c10d81912b0a09440d885050256218c352856b0c1a0b9c9f141b189f6019a08dc7cb1d0a38dc0338c6f037a12cc0d090f509f6370455680850fd901765f580f70f96046c7459339033a38ecb81805c82371f2c7428e3727a2268c4dc89530732370207bc4490bce143c13c8beb16ca22cc20884b91d8a1074745848b01ee1414254918881ef4ce40d881b70a1e09e407b84a908f22dbc37b811a81ef4ce40db81e1014a100c87b8dc4817b02e401882a68173027c018850f0172118421981bb01ee0f0438081b526720674bcb8e8f20b612b449889370ba626844ef8a13147a579c29b8e3f1d622714bcd86d5017a3aea07bc50f08c210cc0dd81b5106e4ce40ce8e8d17da5c142218e6b01ee0176256851900ba26dc366869e8377143c21993392bce01540ce88490e221ae413c81bf0e0212d427785e7106e567c0c9958509563a3c82d85d31372284c28c82e30e7206ea171cc4b05c6600473044ef8a1e10cc2638c77097b3a3cada8e3e896b143c2199798837f143c21995e70a624ce40ce88490e221c8c7468bed18ea06fc543979b1d5e021c35984b51cd610f4231c4630ce112d62458217095a54bc9fb89270d9a26844e2845f1c7910ce159843288c33b245f48a3909fe019c23084491d8a1c042ce80d90c5e3a1c11889310ba6265450987270cfe19f49368e3888c32fa476287010b3a036474382310ba6284cc008c7085c71c0495c927d033a396c171905a8313085c1ea410f90ca09da05cc031095e02e207bc3991b8d02e68d28ec8813f032c07b8031031202e446684b508c24ce4af380550a62212438884af1166143c63981d704b606bc98189cb08860f3c7068b1125ca)))) (q (q (ReplayFast.packedGroup 6 0xcac3f68035808616d40199227064646d464f9037058a477c16992230ffe487445d86eb006a48943e2877506561fa40758a2f006e4b442ed921f0a82022407a4043806640dc0199227064646d464f82c523be0b4c91187ff243a22ec37590cb0656010c8bb816d244234342fa82ab1a05010e0199227064646d464f82c523be0b4c91187ff243a22ec7d987a508c61bac7d8832b018600dc07780131c8210b4b5d8593172a022467d4037a196489c910813d0bea2fbc1558be680670c8c1958c9f006e03ac0768043025200cc16d8b93072a0e646588cf105d60e3400184eb19c612ac2718c891a1a220c2aa8066825301b40528b93072a0e646588cf106e20814295403380860cac01b80ed01d60c8c061806915725b0431a802d006604a4102836080870cac01b80eb193e0c8c426873d0dd6010c8e89019217204ec3ff91c7117603d6a0f8b9480871bac3d985b504f60b3c826904f1dc23ff43e287750fd21dcc1a087ff145628bc51993070c3a176c82289b3140e4b444c09047117614542a2852d00861cfc40183a10a8203e407a80fd0f2e1aac47384d9039e15fa01bcc9f06460cac0618037051a473c2c791ab2b9e4734aee91c9106e15a48e5458f806e0a348e88f711ee60cac022806d0b0e472cad690b90bea04fc2c785f982ca4522146cc9f06460cac06182d105860a348fa91f72bba47c441b91f30ad316ec67f428d8656327cad682d1008a01b42b4925321b20a347e892510b0e492c2fa8cff1a0616ec30c86172516491c34786e1296a1e84a15458f81524a2c5f3458780da01140b485868ad301b419580450646030c14395dd0f3658fc3d286132c6600bc175837124ee5aec67f8d0d19c632242658568806f327c01b91d1059e413a01bcc9f109a1cf43d283230dd63b9419585f90ee63dc48e791cb203242e401b91c908c6163c4e147738dd60b3c7fe9049068204fc2fa87ff208a22ec28a873f104e0e8239ec73d20320b548e6473d85a20b3c82545f9993e2134195832310ba17e48e7901921721f1416a813b0682473421b87ff2392471c3b9873c8bf3217464f884d06460b44167904b1ffa0d043ff9045117614546588cf11a1a0bac2fc977319c6322426180668e7b145439e485d993e2134191832b02ae0dcc427cb93072a32c2426d33b059e0b0c811484382ca45da3f6c0450fd920f65dd862f1c0520de022816901dd209e506898090470cec1a090be8fff0dc4b2442938af20a4a3fec1470276435a3fbcb9319620e5c67847edab520c8a3efc04502ce24b23e7c7a506ba58ca3e5c5970e1d0b063d587dd06ea577c160829110311e8610095d48f3701b439a476b86fe101a3b2c20504f11d462c592de8e7718ac67c45958b2e1b622c3c92d0152161c2ca89588e6b01140b48f6c8e2f1d945f1458f90e6163a387c79f27f51b660ba86508da321cc89b46cd972633e40438c068727143c1c997f28d93394c6f982a31b691abeb6f8ea28d3f2facb818ea28d330114b60468b8d1658d467284b919911a2e66b8cf3098a332a341c70d2d691a063ef97e68cff5fd49ff46678cce2edc07d810117b1199e5cf8d5901fe3492198c3311ced19163228b9102022e1a322c0fb01fa32b2320c1a50d5a54d231cc27706da1732312cee905ed183e3078cd7099633ca307c4bf09623392306c5a90c19169e30785a729023a92307cd5f1aee12cc6a845a7897e132c73c423383461c142e982330b4d156604386b313a64c642ac460d8e36247449f89e3293117f671085391c3d17a674985391d31175e29389328b6f0e546e245afafaa41ea2d3c7050caa1eec48e80e90b4e53222d2c217052906ee4318849037515f674e88011be9158e42481bc8ab351349a04553900238d229dc2eb006514be06c90968a13464c1a3916a89ff0b448a444f5894613c60f9928c89df483c91e834323e9131e0168117151512d681b81352195119609b85fe85bf221416f8464892b1c143838eb4891f128c46d973b24e1122e243957688f3011455144778dfe54321fcc76b07f100de01b89ee88d31e044eb44638d3211da048c0350121114e42e8452826313ec09840e98e0a03a2230c2dd19d910de02889d088671b9c307441d89863122201c74f0f41100619c873487e31c84a7e43b5869a49e21b0c28722e50d7e7fb900d02763fba171c9952f810abe9ff881a851f20044654239a846077a118c71f10da5da208dc5a90235077e0eb825b13960a3a0dbc5330a6a21320c9c40126bd00c644381b8804f009c0c9803103be06da0ddc1ab2cf2015435f81ba83bf110c42488630d7e143c0d5967900aa06ee27993b710fa09bc322941681c7038c0be41b7832600c48cb850f089a00c40c98027109e06ac0db96790e121afc28784f3276e08d4137890f02da05dc11c94d308060caa018c193004e00c40ef86bf087a110c386850f037608d46b8821118e238e475581c90342123c82a41df83261c34013803103be523c5f48d7100ce08c476482af0916123c4118e38855f499c75a845f08aa38e46318e86846312dc5b395470422523c5f4888708920b5c71c82e30ffd077e0c994410c3a1c3449986bf004e00c428781bb04de08d4099890f0c7e3ad46b8806718e23aac75e84b703a649cc3598561127e25044a190572e7e174c98c89e7136e38e40f8935d1216) (q (ReplayFast.packedGroup 6 0x1bcc3ec95d28a8b0da41b3854511f9244e0b380452d4520f641e8df88fb71e7c40e881915ce1f6ca25930c8a47016c2918d82920b19443de949091ef14a447347b58f6a4122473d15b20220b148a448cba3e648341a3924e8abb178c2ae48c983f621c49ff4867a3f24744162904e8b5b219c22645758b5a57ba291c52304d10d0e817834320890d262ba8348910342e416290be8f6b472c16291f28cdb41247f981391ff90d563da925321b20d5491e457b8cda413a1a4c57b208d0d161a483448aeb15d42bb904a8fdb419c85f90d90a1242e23cac5090f2a02447f947698ed2456a3f3d24b23960b4c824434fa292456c163918e86930d2485f834321890d261a7834923b50d1686a91ef068a482a312d04d209e28a48254479a4a6483c1a690d886c311e41b0862523ed08a61348adb06a5073e0e7924d0452426a1b0c47906c20b3492885c321311f7609a90188f6b1dbc169904f1ffa0d54822476fa3a242e41aa91c68ed341ec28491488d7b28dc15c82bb05e65ed43a795c88a131e543b787b52b1657b20c5c509031511c62c7836508e20afa284c509058e0b3480c4691869a436a048c76f05a65934048466da05e19b47fe45bfa05e413c1a68ffc8a13473482582c523e9114632c845088f3491c82382cd23e10d4e284915a84d30d4c13491f90686484a1a9d20b24820d1c8f742c18b721c84b5d88c90d225b12134c3510696476a114c5bd2491073eb7985bf0b764252019c03323f2476c1a690be806700cc114834721b900ce90983532189003600684790066040e35f890e806709a401987dd001a1c344568479150a23dc9118887020620247d88fb30de622a4160878d28ba204c681928319f22e4c3139221039e17ac02b88492965073e2ed81cf243d0b06006870d115a223401982690fba11e454288f719c6221c686810310120c8c19580c306f60de416087ed243911e60198269001a1c344568889110e22a491287dd11021e343b4922319fe11e4a0c8cf925be487c2dd85790b86488481b8169211111e61348033001a1c3445688a911021e343ee9225110e22243b4922319fe2e4c23c86bd2df2074440e97df21120c9c2e1837b243e432caf588ca88f333fc67c92df243e14e42bc85c31a0a40dc84484f30d6a11e43f34769acb600a455a88e70ed24222440c03304d2003438688ad110e223440487dd06460cac44080c306f60de490e88e711ee343467182c10fdb132c3f68c8891ef22244d6965a91cf006c54480ee8583004c02282c12e1d23861bc8192801b09a47d88fb30fba23dc56088a910962124a468d051962239c22186c700ce00349f58c9e8cef19dc47048f784d2342468688a910962124466846119e2112c473ccc5180e06f40d2911a91cb111c43b887b2d9e4c0c91486772236487c470c66305b9237e139917691a30b1481b44b5896a4222465c135206d19e609e90ca84d300e445480331582212c4248cc51a0a327c13488950f561e7439f878f2db65adc9428cff09b201240d28679180e112c44248c7ac3a3252134c269115107de10381f70d491f761418287064516c63ee92ad0b620bda44ac2870fba1e1a442ccb12e3633c2440c3230fba577a411c01d002a02aa312c5c3210510d606784350c4919e61ba837b060604a433c813b104521b6c0880ee866b1f1419a479d8f3a0b0c16591cc8f3b46ac16891f482074a0c40e8ae70c6e4edc08143938f3a0e4cbf9839517b91e765d8879d1b6d2176199956f241a0cbc8f9453d8a2a14f46af4837898a13446a84827a47248fc2e190929047408c976904a9007111c14f45e38e46178a3fecd3d1f891fb6a1882588ce71fb409b86728fdb426416590828ce7436416590be86670ccc862832f217d0cce19986728f8b051c0a090968f371ff4824813f1ff9022604490b0839f15e43cd4033839e0e6401941cf839e489467f80331152212c424878f243e170cb6d90888f371f8481b4797969a2dec4668b728ee7012476b47698b8616fc90f875124410e6645484090e7d073e01981cf0732111c39fd3030e2622a445696db28dd0e66678852d1a121afc4878b930732327a296c8cd1a1a1c4cb5a41cf806615540e7441d83a61072146cdd90149073e1468033039e33fc36888a9250a5f1c2048057198a136422588490a5a301a368ccff19e222a442494a510964a143c78d051a1a331426c88cd034a3424a478c06839f00e41468327193e2e4c1ca813b19620dcc0e74617a13a0cec841458f89fa5aea2bfd33510f915a674c8ea11d26154475145558fc222a22a2c6e10de622b2296c1a505b900260048efc89b344cc83885c3226110b641191f906724372064c0c906ee10c21d0d1fb23e2198c88843619fe641342e19046866b3fcc0a28186827704ec7f981371ff904ee09d814120cd0aae0a0904e83b302a405686c703b10a36019804f809e09eebe388a8839f04a482582cb204504a616a82c923e903d6817904f20460cbc1ce897b12ee4be4967923281db2d6c19d92ee811304ec80840438f4a21ec36840378ed20cd419990dc806b483c19a92528067327c0198035006e03b404491df2b9e488c105804324424a9c5c98d090c6218a467c86351a05010e2cb8043015903b601a803310860caa044c03500da0cac0228033014a010e1029176806f00d4019832b1086) (ReplayFast.packedGroup 6 0x1c84d9211016a0b2c92a817701520eb44ea834d0696436c497923e8153058c1658007065248440aa909b016a494492a8177015205bc82640a9a4aa3f4c7ea8f952c6602a41d6815b0d222752054c04900da1dcc8e080a882ef1f34196836505ca1fac91f415582c63f4c7ea82cb000e0ca43d293fb0d8605541b496391f0a218c03b818c82c70b2c003832902c6059e1b487ab057a004c13d41638596001c0b383ad07520ca4454817702c6102c41e896c82ef0ca4454878d10120a140db97c70732004c02b86d112da0af415c802702ee1d6421384211d320954ac9932d0b4e209a0edd5f12885059e003847302ce076c0b7c2cb000e0ca40b783af115220246f7827f0a525f1c21582532d3105be0038329075e01f40b788a90732073c41e94910b3d076e1658367074e21bc296892282cf001c194855508e60b2c003904b1fe640bc05a81e503b640bc3128a2b259e059cb1e41dba09e15ec2df896f177632c498381da83cb0cb41b283670969076e06c83f882df14a44a84155850a1e943c1866b036e520c9f186470f0d001e0038981000e0c3c8e782cb02aa1eac4df8369057a41341d7814b02de16d40ed92510bb60b4c149924882ab001c18791cf059611cc928815503ca0e9c169904d2c9e0ed621f8f94873f21ac434416b8e26520a003c16b075a0c3c165800706d21eac01c816b057a052c2da82cb07020ed44a78529073d076e3d582bd09ce15d440e400782d60eb418782cb02d60e9c2a2964f122658cc7ca86c503b61ebc3d694a9115a1b74003454582d60b2c01c81e5074e14a428f854500e637bcb65842b13ea4054129454586aa2eec25a808528c907963a38c9e82d700e416581e5137e15140b5895f061e152e1cf90108a8b0b2c0f28369075d0ed64df902f20323ff43e387750fd228ac96796170baa41120f2c03902a9059e81781e5209d05564ae82cb050a05540b3806d12260ebc4378367036e11c4296928b238a18a442a415592be0ed40aa816b0752275418785bf073f0e7c8c743b585960ebc437830f06ce24dc1da87e70a5b25742a2898d0a5a33c225ad02f209615ec82790450f8e1faa1dac3b5027a436416990b8876b3ff4817904b0af6413c2a583b483cb0d2c47240078dbe001a0b7c66b06d258e47c281e500f21f640b7814b096a21ec85a44b595ce2074947930c88e70b2c33581b70f4a0a144d693e30f0e191c45641cf8ca22f8c96f81ce827704ec25a40cd8df211cc066881e931b22a4418802710921c4cb3d88ad1d4238a444686a92b8239e230bc33311a10e8e30b83a31fe62d6c84e498b826e42c233cc679244102260449176930f221cabb48e591ca41124c0c16b2321254683d81352161248e4919097026a435a491c143027a419a472cadb2021234665880271be921be5c985f9804e2f721a1c06b203906b619c92ef03590b2e1a182cb0bf11d1e6e280271b6e22a4404884b109252944188d9705ba37240d394a113e227ec4d0893b0cae34743a382611ec628846d493d100cd1d1e6e280271b6e0b74354870123d61c4c3a395c11b510cce199916c90ab1d948c6467780925ada0fbcfb31f6207da2fcc00d004e36dc4548849088220c46e1806708964f0c60f42cb86860b2c2fc91df007221522fcc2cb068617e433b88558aaa1e7233bd2230aaa573a2fcc2cb0aaa17e20ecc86f10ea07622fcc2cb06860cac7c580450cee0b0c7b885f90c9d19de19580451f62210c327c87310f624b40ecc9c703b10b2e1a182cb23be408c01c812885970d0c01c8195832a0b2c164904a859b0b3416582c920961e0c43d844710ee5b3c9819051200a19dc82342cda06e0b34911878311c907de0fb917686c3213446891b486870d0c249836089df1f8c16e434389de0e6427788a9107a0d841d683430fc221dca4844ef86860d844918329075a0e9c277957708aa222c3a882f712a21634885452fa7aa1a92277c361075a0d0c328852900b6239c2cb834e868b186c327434386c2248c4548981075a0e9c205898705f214bc41e81cf107a20743c68be31b7e37e442583452f96184427784130e1e0d0a41ed30310aa1e3a297c2691bf232c45dd883d0a5d261e1b088a90a52016c43b834e8817102cabb49818a3e0d8248fc24904e50db642f94a306da23123a8c6e328dd1ade02b87510f1e4b7c35b944286c3247c49188a90f1a212c39f9303053e01241b0497f85de30c21b0c96b10ee0d844af4979804e301a4bbcebb1d32233475b496d839e25aa48fc91f12be22a443b896492d733fc4b4c0271d3125960c5896382e20d3a205c6f3081513be8419023028647ca1a1c96315b60d0c16684ee92c7463c166901092470bf449183ad1246059c0b5830f12c3239c4afcdb7004e327a4aecea312a7009c684492392a6011449183a710122574b608a8f0a3e57124aec8a91062248c1d3884b10920b744ae83451962380c5dd8dd50d520eecae08df914ea37a24aec51f12452566294834e92a7248c187895191ee253e294805a92930d146c14923861e247e49183af126e00e448f4923875e248c49bc8c7124b52941b68a38918f231c0138db6924700e40c5427584ea239a490c18b123f1d941a749179be6009c65747db8f56570c15e801d0522207a2bfd7f50afe52423ecc7db09cf1eac1c09639057a139c4358079118a))) (q (ReplayFast.packedGroup 6 0x212caf3895d104a5b3c3f141f9815e529446380070ff2003418e830f04f61e2414596cf10ee4ce43c781f902c20cea0fcc97712ba2094921834507420b2482385bd203502be187827b001a02bc02497e308925b02057d4a5000e1fbc3fc800d063a0c3c13d87892d9e21dc43d887326721e3c1a3875b0cba22243e0845311560fdc36e96c3015e005c114895d066a20942c992430b5e091c0fc842303cd0d1e14182290f2e0cd44828766867725743f18824865f0c44003432982520cbc1944129832a04a2155c2ab213904a60949022865f0e9407a897b25f20cec8fc921324a60cbc50f4345a0e24254331909e8677418c3aa4335866a40dc844814324410ca684483a321050c3e003831100190bf62d184ee85971fe40034229af322faa0c6c7b111a9003617e82cb0642063400682291b0500360c682cb05fa00341c48387022a13ac27184dd088e112c134cdc51a3a37240338da91b2e307c3588a1c831b0b2c19082fd000e0c3c6c1833304d2063405f843106522ec42db8ae315c21fe43f787f507ba4c5c465864d0cfe1942194cf8906763f5a187c2cb06420bf400683870a42112c1878d6128090c3e28791932022456c07691768597003417e82cb0a450c0e2ee949085fb0bf4190803905620bf41908039008a030c7c582530c9e3e241618f7085fb0bf41d6800c85fb003417e8958851b011c14642fd801a23dc2948877088e112c05685912bce0b960de84ee85970e9c00642b182ca0a4e8829148801b0034a5288c6801b0034190827b007209d40a88007294a095213dc3330712275213ac0691ac20ccc4ea4255818600e4022873502ee094c34f97990c5e1fe44bb4253818600e47c58fb10c9d08a6199815306a506368ef9207068e489a0bbd2210b5647ca061c79d23be573c911403986c221348ef400d801a00e411489d480d71fd43a64039926e0034035836b283e24dc00387f90072030c3268125124205be2ca8274818721543da4039800e1fe430e8613007200ce019895c81232354a24406b82be056c47340338c5e25da006c03313aa00cc003838f126e003485f90c521ba42e444087cd058e3ff486c88730efa1a6c7858f0d10f621dc35290df0fbe07ec214877920ce113405a803b07b21062027cdc5119a372201cc7f500710036006895d004e23344928d0c80732fac541804e801b00340c58963124100361c780070efa024418b800d10ce427434d813900d6464c1028038801b001c006809080d704cc7e68fcb041621cc352918d00d624b40fd84290492005c0f3400d862e04cc3be838f01861a6c00685950b2e17441a2400d826618640068e9d1f9a3f2c07e820b10e6357c35282492319030e099803300f205ac06187dd20fd05ae158908281871e64162902f0af61f344b78a0d100a17bc3fc864c8123001c0db877d075229ec5ed804f8e9a5e6201cc597280500362fa8e9c800f00e40488007001a013c18180c282ab5f840098e408187111c981844100ce112c4548849073220c494282dd04864f0c26c8c66812300e445480072fbe0c9a01cc00706560c8c061804f059600e4b4d84e1103e063201cc2cb000e0c8c0b5800d0e8e00e41b8809116660792048c7ff064500e6003800d05960c8c0b587470656013c048852b02ca00e40f2404f82aa217c00382cb009e0c9c0b78177283d013e0278155000e00340138b4d05960c8c0c687ab1129063642f8323283e528cbda83711122577a0aac007001a009c75188a92cf621247508e29034e20c4a5089fb12760554baf873f250a4c0c26c897682ab5d7c1954091800e0b2c048832702aa063412a816f04a509560aa969b0319073e2d79176831b001c006802717ba055442f8091064e0b2c0b7818d02ef5ed41b88427146d05be1ba87da82ab001c00682cb01220554195816f0882111c15d82b90e9e004c14f416f800e00341658091064e0554195816f0882111c2258399115209ec9818773039e21e400997ea82df0dcc1b8813b0a5601b40884155804e05545ee416b8f560dd41544037806e1cba0aac02702ee3a8a048c2cb01221eac003816b057a004c0aa827b064505ae1658091000e0dd402783228123013c003800d059602440b7816b04aa096603683b52809094ebb986bc82d705bc003832305960a143d286eb1f0a06dc0b5814a82df0244003832301860034165837306e206dc295816f04a609560f2874684a70814a8041e58e7a46d481b82d3244502460038323001a009c1658bdd007206341b8842707260aec7ca91b5206e488c3c88090831b009c751941f02ef22a44c6967b109225dc71483bb1d4105be142844110e6112c43d800f1c8209c4009807704b21bc42f141678f3619e481b416392a2404203cc9230cd9001e165800706ba01e40aac7ab01531f6c1544079800e0be403c8155075a257c054815b02be152a054c155075a257c165800706ba275417e82f902c602a4b1981750e9e22a4424840b29fe25b20b1c155075a257c165800706ba275417c8f9505721af41aa80770a1642b4bde877e82ab0b2c003835d075e1104165800706ba28dc15c801f1152147c98f880680f30b2c003835d050a1e9433587cf1f0a591c0db801300f201dc43188a9135a520c0b5884910ea4d1436e86df0b262aea054c42706a9001e16580070652059c0b1815524a2) (q (ReplayFast.packedGroup 6 0xc141998447000e1e2402482830fa2212c22487f9087a0fdc46c804100de5a3c0558023262e03b440988d081db4f8c417927080df00b432493171295010646c80070f121fe403e82830fa21fec07a931710fa0654361811300ce25dc4ae91c50dfe3aa40d9940918c100ce00c8007001a1f443cf8eed102e0086b4786e10de6010200cc03b000e00cc010831d00322ec422387b90275006600380210f120064019803b06a5008600c80330076001c00687d101862ec42238063004218743fa87f92fea19442c695e700de173405987a710fa112c418827b05b902ce0fc887d15c62352037c0190076030c00380331762111c03187f9008a112c436402180762ec400380c906160ccc6c1803b000e2ec4064800d00660064223806306161fd4022892d01ea1f441c2844b0a42029419d802100de177c7a6931708a1018e003813b0112059c2ee94910bbe014499c81ff067e03ba00cc0330076001c00687d10b0658243cf8eed102e1b0c2b2928f088200640318039088e112c4398283060a5f845a783850026005c9ff84e903cd018e003800d0fa200ec01996090f3e205c7768565251e00642c18bb1027602241858521070900663be92af01ea185437086ed0de602444558019125a0762019c03b000e00343e888c7045200cc061812905061e2418e804906a20d1422f884b08925fd443e80a500464c5a019c229007600340038033063a04ec3e580c88067001c00687d10f3e205c776928f0452231c01d8039255e00cc0bb403b800e00ec03180b302b60eb44638311031502ce00680070fa2018c1b78819103a15ac984803b075e0c4422580b30316253a059c0ad2d821b0c025859a80c7001c01d80630622256417f851f074e2522031c03b000e0c440318965118d018e4638311124100ee003800d0fa2160cb04879f1dda0cb41b788172f16159418b8311074e0ea411488c710ee00ec2ca88d90c2900ee43985650bde1b0c166807902d6018c234816f11ce08dc07680b3026a041c80c8ee3208e243401d877b27fe082496581e3052e0f6422640eda0fe0b147f940c981920d5407641ada31e42c48bb81ad22b50c1e183908886a7111c1a8c0c32f9604a21a2c0c90ce603b219dc0ad280a1b0c037859a841742548f891c90a12491a0edc027183236bc6d68db50f2636ca09bd23b212616f491c40f58a6614d41de40c986a2419a006c0c9000e0034a0f80f506ee4aec44994a281eb0324003800d036e0a1c03540eda19604e491040c9800e00341828007001a0c2c06481db01860d1428787d7050e2b8c6e287f9088e082c22584411b2e307c03381cd01ea03b409b8159028104de06481db068a143c003800d0616030c6e287f9050e1f5c571844b183e110403381cd01da082c2238d9701ea0cd40b0833a81db030c6df86ff17620f74b5680ec81eb030c6e4850f0fda03d41838137085a2ec46c1955305d634746d483b30ab50d1600680c903b60d1209bc137060d0d46844813f212d0d1600388c7060a030a105c6a304150c1e06191df236a142491142ab802e0f3a146c98b22ed05063b4918e81db030c14682ab060e05040769082860f4064811879520950a3606191df236a1e54911420b8d261a840c6887c819300340038305000e1fe400380c906a2076c105828d0b2e19240ae8eeb0f4621dc47c428dabba001c3be800d0fae579c1438613262e21ec2258447088221dc14685890f7a026c04a876727c60d4c22988ab04c21b743ab86a4851b5774003877d061601f43e088230f460a3403481590f4213ba146c067000e1f5c0bf86190a420e3416e81bd05ee0e849218acb2626115c21684150df63aa41838c2a84170324aee80070efa00343eb835103b60c2c14392af0c26111c98b95e70416112c43b80ad051a16243de809505ba0d141d08f2924861f8c352852104e22b2c1238337071a575c6584355828a04dc86b4353861614ac0bf8a79257611d4237882e81eb422484e908301ea1004833435186a2032400387f92bba003417f830b118e603c07a835302e60a4a1a9c1770b7a25da1a8c0c9000e1fe400682ff255e08a40198177118d0ca67ec8fcd148a3c3207ad08921060b0c83f40c98652076c01c8007001a0c2c19a80c906760584290838d01ea360a19dc039001a14ac0bc83770c0a360a13dcdc51b2e526c60f40c9800e0c2c3be87d7050e2ec409d87f90ca21934bfa87bd0b0a1c7c04a81f90d4a0324295844b04f50cd66e280af1762060c0be826704c203c460f8c9f1a3a0844a1f893f0ba6195c272819d2672370a194c1db0072231a187c2ef0f6d0b364408ffc81eb10b407a427b848e09c20edc00705fe003207ad1df244e0d4490e40af815e03d491087c5209103d60a18145206d02be84487c51fe50036006800701ea012405784472d8503d6057850f001a001c18e80f5088e4c0c18887f9025209d409981da84eb524419a8bb081eb001c00680af0a1e1e24187844b088e5b3c43b930326720b7492183a1059a327c07a824301da44d20fccae3262d076e194812923be481c9139037158642220cac04903b502be1878007001a02bc0ca827b04ea01fe024831d0f120a0cbf295f10fde1124a2196c1015601fc98b4195815e529418788c70253065409491de815f001c3fc800d061e09eca528789015e07e4bf181592bba) (ReplayFast.packedGroup 6 0x36c48f28db28043000c0448069004224941d7402180d200840ad815f000e0c4405940c7ab6e2112059c08912c100860108007011201a418880b302e20d3c4af40c38b36212420740b3800e01a404483110316257a010c00700d2000c492800d0fa21e7c7768021103501a60618089000600340038a390ff202cc219956f0416217c2e680c707260c1c08380690329041e05781291761031e105885f0fa21e7c7768b4f10361b0c30893ff018e104c1279699125902ce003800d00061fe451c885f018602cc3a787890f0a578419088d90d1e5fd41bc950e8167001c3fc80c30112173408381810006217c003800d0fa21934bfa880f016621f44258350820f030c0448181001a001c00187f90186022432692af102a04ec5dd8333060a00e464f80271751030e0838007001a000c04487f9024a082c086885f02ae01a40ac8195018605020abc107000e003400180890ff20494105810d0252257a086c4331472217c44387210fa21df43cf8eed10361b0c2e68117021a2d3c0ab88bf014205dcbc78733019a2a341f881ac82ef10f4281925d1081055e3e8879f1036045c308877d0222060c2988156824b001c3fa8107000e003400187210112217c51c817d02fe04940bb8617060a042a0bbca39110e07e431c832108a601241fb829e824b1df43cf8eed117e16642c485cd169e0492083c003000e00343e8885f0ff2041c105860902ba206c324874f0f3e1b0c02781772fee212419093110e6651a4b2b410b8186257a083c007001a000c04482551472217c44387210fa21fd42e6825f0216041c40d864900de227c0bb84350641041e003800d0006022412a87d10fea173412f863d03b6076400388b12bce0c14061810683b7001c3fa800d0006022412a87d10252076a085cf891e163ec477e810b1f9d076e2e6880f0c7a02cc36386b903b6327a12fca39102a18e441f806e84ab217c39087d10efa1e7c776863d0b0a165c016881b02f250dc2e6815782ae0242105c81510220e0c1bd8041064107e640a802d050e23820ecc0890c2d06ce218887710f60f1445541ad913e03b20c0c0c910dd05be7548ead1d6e187c76041578dbe1b3a092c91f0d49048e139817e8113000c249808882231f443cf8eed10361844209408985960222067c63304be06945fa408981120444001800d000e217c2708123019e049422580c31b06371460f8da91b7e2ec41ee86b108ee48848f98d1d10ba0cdc19c84ed2a9e1a04870412590be1f443cf8eed103628e42b286c3088e21dcaa488d90dbe18549ff8a9d0861048e0018111000e00340678123018637146df86ff0896307c51c8a35088e12ac68e8d972f7e327a091c4e10fa21e7c776881b26de1b0c2d884470642039c15396ff02a20082067c4e10f120c741828a3526de033c22383512f1e048c6c196570665033e9b784e10fa21e7c40d8447024502260888003000e003404480cf0ff2112c42f8721000e1f4432697f52ade203c51a844726de21f4af0925d06a205bc46a40cf8596000c04484e110be04443908007001a1f44092881b0c921ea402786c3110e28e444f884929da05dc06781570e660c82067c18102d20c840678f4b019906062d085df02f105de36186b70fc25fda092c089001a182431e800d0006203c2708007088e4dbc09187f5000653b408880c302de111c2258007001a1f4405986b910f25c041724123901e1f443c481248113000c2708111000e00343e8877d0f3e206c30481231dd6165c2c58447147228d49b795e70956049401c94ed089602245be8be9174e2ebc5d2976d172d05be143833315b90496141829f002e006c1e794d711aa2192091c00d000e1f44088879f103618f47764111ad36000a027c85f129501063e882830f12101a01dc197079d0066013801880670c3c2b44019919a3432001c007003200cc3c480030092200a001c007001a00ec00180190066013c18e82830252111c98187f92bce09d416e844b00824c240b083830a55010600380411b8a365c6df8c1f0aae36e2027c7d10b061e7c7768383102e14ac08c81230c22182422381112606104a019c019000600ec00680070066030c027832106f61ccc3fc881d26125ea430881070d861d22083cdbf1b8636e4b8085390415013e003804f0ff256b2027c007009e055c0a98ae1231e01049798db90bc20d248c6404f800e2ec4b0a80071b8a2b8402092f31b721784318924b209215e492240418fa21b0c53593730f5202ca019c7d10b061e7c1c188170a560464092895a8033000c01d800d000e231c00c8033025201a4182807e8067001c18e87d10b061e7c40b81190246182411480af2fc6012422480a48033231c3e880c30072160c3cf806906f6205c190811904a9000e02088c70066111c02780190076041c03e800302da05cc0d6416d82fe37146cb826704c2307c64f8d1d0d62068495440038082231c22380190076001c0b2852b0896110418583331b06000c26e8268820f01044638447003200ec00387f9020e05f40bc861d04ce09840b5cdc51a3a365c6df8c1f193e1bfc358872703425492083c041000e1fe44638033088e013c00c803b0616041c0b681ac822721242ef41078666060413382611b8a34746cb8dbf183e327c6c186ff2f7e12ac1c240418066006401d800d000e030c094878906a2))))) (q (q (q (ReplayFast.packedGroup 6 0x161c37688fc808f000c0208039008e018ca5282290eca0a3483d40698ee6012422496c280c701b41ba92e9088650143b98320808f000c01c806d001a01040038441001e4ba415f87ad089602b405286c3008e012c2cd887d088e20c430e933900c64ce430e86c300ce23cc3fc867511fa193437693ff038a0b7403480891a12301c67e94da81134f1412180e52842319a034cbeb16fe4a645c9406384f6370a01cc039001a01040038063294a08a4463813b063a0792031c00d000e018c09d831d03ca111c0444063807211040068041000e2ec45f581e5088e1e24b67844b060a2efc99c8b7f071619d45f481a5095613a45e892f7174100e6003800d008200e418e81e500d22ec4463844700c50226006804100a3018c5d8403980060dd400387d1008204ec1908789011202cc114400d800e1df400187a5050a1f04361800d06d206dc3f7803924e24c5c048865d0842030a011c71717d5003600380030f4a1df43e08041050a008c02881b7084a08a4006809502ce01b4b1f8443280902560db85dd11fa1fbc05540518f4a1df43e086c3050a1f445a7960901120dfc2038797262e118c9ff40238006001c22080511c82008c04a830b018e0e2a04ace4100461df4223809502aa0c82028ce4100461e943be87c10d860a143e88b4f2c124c5c89b4041800e010418b805081eb46348c98a45216102ae46a88d880a3000c02880ab015202ac00185d5147102ae020800700a20c2c18e80031516008401b89d51b06024c0f284411f290146028806980d25292028c041000e0c2c18e800300a206dc1c580c701ea001c06387ef0fea0a1498b80aa81eb231c0f2884302ca038627f918e8157039c003831d0882111c26e844b001e019c07081e500da05a4af880ab10fa044c2cd40e19b8a36a460f8d972b6a327a063c7ef0fea0a143d287c124e202443619317084e1974061c6dd226d014600387ef0082039c18e80030f56205c02880030f56001c3f787f5050a02cc3cb88c727ba079403695f081671eac3f787f5050a110422392e90cea007c01183cf0071014638f87ab050a118c0594043a7c6114a020c0410006010c028941f06ca02a2028c043008206dc00180070186231c07a89d505fe0c443fc87ef018e11e402882d30b7e58cc0ba81711f2a1ebc30c8427084210ac4bb832908f6038412b840f020f169c09b40c7ac8e108406340f58752010a064cea5004e3432061c3ad008501468e890b9069a46c2021c0410006010c02880a9873e4e32028c0070086010405489d5006e0c143eb81b700060a1446380510f4a1df4b23952127c6108422940438082529405480410006231c02180c880df01b436391548087001c18283710fae06dc02182850ff21fd417682eb00de0ad4210803880df06dc142931703ca003c3fe80c302fe03d4226884b11b2186c03740f580da0a1436381fb0132197cb6c40c383ca05cc10280c3089a1b0c9c740c9800e000c02081b70152010c190838b084e032403682bf0f5a0652064c0a9000e0c84020838b000606dc021817902fa18742138067001e1e24b679339095606dc14282a10fde1fe498b878f12ba2094a7b8a11132a105c1d880392c4e0adc064844d04e6212c14c8245284623640688a7281931b1c10497f70dda59f2021c2850f4a1df43e0887310ee4f8c45586dd0dbe1b9423180430b2604c42218122818703d430c816e8153010400180a901860b04bb985210ed9030e05480c3000501460f28f95084e1dbc02890cb05a24362061c4470882112c15d96471f2a0ae43b6874f0026098414f80c300cd02a600387f90151030e0be81e50c3a37246e28c9f1a3a307c26885248153001c3fa800301920dc42958007060a1f5c02081b7012a0104003826704c206dc0018285088e110498b800f015201f40b9816d0c3203d40b786c3018621f207ad22123960b4492540a982fa079405440958fae0a143d280950882024436e804281930104003832107161e2429096cf02fe05e4af587e105f9031e14287a50efa00e2054c61d02d5010600187ab000e1f44020836910320da4b1c886b0baa28c2020c003000e031c05483210f121eac3e8828501920dfc04480410e3e118c059879727ba00e4363842107ee1132064c7ab2c720af4ae583c300265e3a063c003018e02a63d583750151031e00180bf888e1104bc7801325d102ce7768b4f10e621ec9ff40898f560a1440a876a80d3000c3d580070fa20a1440a837f0fea101a028c051244e58dc90e405186820cf49204039a62e23540764021850a1f443d58ae7093e1d9a006c0c90b2e04ea001c0b300a2001c001808900420c5c51c885f110e1c8400687d10f3e3bb4063881b0aca00e405f81b280730c2c18e8069066600e4bf9804504a5031e003800d00060224010831700a2031c18e943712be2b4c14940c7863a1774ab7864d255e205401c806880a3001c0448021062e0c74028810a816702240038021063a0c5c085406986160ccc6c14051800e000c0448021062e28e4443800d0efa02cc0348151070604442ef8051018d01a6003800d0112008405980f50616076401080070ff200343cf877d063a034c04480030fa21f9440a8069056200e2034cae1193e0244013871100d102ce776831d01a61f942ee8169086e18f401c95e7193e009c034cdaf1b6a) (ReplayFast.packedGroup 6 0x56f405984550e5a1874941860f017b33e468180fd284a2444a7c8c9e816700443859361191102be44382d9147102ae01380110e164d849b58d5e8023040c00840a989fa064a008c70b0d7e5694008407fa92622eca1240118e161afc398872d2506121c1378011234a1a9c03f80a917f631546268217110e242c1538c3118b2295433840a98e161afc39686a7234a4a0c443890b054e19c44188cf101521acc7148e792b823a82054ce4b1c3e3a440e6955c80ff009c60380270e161afc396873104de004435391a52506121c03f806d171612b4443890b286e0a9c5c487f717d219c428c83b3034a20c405e407f804e004442f870b0d7e1cb4398826f0d4e4694ade9283090e221c518938d121650dc12587fb054e1fdc0de86712fb601fc054860319ba020466740a9804e329c0408ca480ff33d466c8ccd197632ac67b83b301fe069485340118122117c008807e812b1acc43e87b32751004639280270e161afc396861d2b7a4a0c4378ea51d263a7446b8a09136a25f422a80271c5206842b080870e322d2c5a384871cf21fe410b8883012a0044054828f073a0f541b186cb08c902a601389e313ca08cc4e9931915023a82008c087029e035406b8011039603e49a093a5029902560e383b72682063c494407f99e2117c243928319f234343668cc50d6601fc0338859288e12e44938455132a024e9358ce280ff4a0c36686bf2b7a340c437870b0e6209bc396861d0e3a078c22a8ce30966024c27d87f700fe2342049c863198a1b340498d050cb2212499f93d2812719840d281bd015a401a048cc070113009c62e4081839a12b43e4407f81fe246203cc6ad034607b2039cb39004e2aca037cd5b004e3212036cbcd004e2e32034cb9f004e2e0a031cd55004e31fa028cbd5004e2e3a023cf51230e0fb48a340439ab6132c73a4041834656e49a74035876654fa010d01b20120f84820400f822a5d12004cc3d1a7251ec70d4007827e05147f6400582864192001c003000a001c1b3800902b6003c1d74009801e00240018005000e0d9c3358381075e02a40af854b118d003e0018007000a0d9c0204009865e001e0018005070200840548007001e002402180731f0a37bc463803508860c8495d804702b21d92023c96701c2237a021d2d50f5a01cc7c2819480134b546f78073008e0564a5d95cd0012096429084210642558c95d40098f5a1ebc18e80490ee65b0cb51892d040e07dc49580092e0d00860078003000a0dcc0108321006b054434c844302a21a641428aef2bf201ba010c007001e0124b618003000a0dcc039807f087a1d12007c003000a0e0400780a900e63e14010803503ca231a01ac003000a0e0400780a900e63e140108007060a09fc46389d5205a00d4903921d0696489a007c04310c6000c00283810b1e0ad4003800f063a008414288c703ca3f243be87c10d86108421588772d2603b2021c007001e0c74001800506fa008403982852e7239043a7875d03ca064c463400f800600141b983810642003c15a858f00421e5c003878900060a14210804324e1003e003800500060dcc1908789050a0df4b9c875d03261d6c3ac800f0042001c11481cf00a2112413c40518f124c0c3fc8346801f001408a800306e60c84003878900e63904b9c875d050a0df40c996cf001e008499c805103064dcc96e95ff2d861fe4bd9897708f6041a028c003000a01cc7208067000e0dcc190837d2e72008408a811902c2014422483f711be11ec29e918880a3113498186c70ff25fdc3244021800e018c028831d0006001401080730882112c00797391c821eb40f28bb1183e37140349373036236e2034c3030bba15fc99c85de80c7000c020800480a3000c00283730642008403980070882111c225800f1c824c0c3fc806704ea5244057937317d62f8c5bf8be100971bfc23340218006001402381530041011e13f852a8043000c0028021008311046f7403585aa00d2010c003000a0df408c852b02c2000c0028073000e110419a800f1c824dcc3fc816f2092492c16a9220801b009c67c400580060084002800d1f2a010422083ae80734984ab6400580060084036800d0082001cb1980051f2a3e143d587af088601a42138421015a5014c0880a50d860c8417b804b08aa23ec47e859a806f0714a2f4021801a0104001800700720ebc0238a8b11a208a4010813b061600da023ca390baa02a201cc00700720c5c00380030082003401c8093088e0c740f28050807300340208003000e024c01c8047062214a42a5805a808f01e45dd8bb103ca0c1405f80368073001c0018041001a024c14287f90fea1fbca4897f50c9a14c438f93dd0f565a8422086ed2d89003601c800300c6011c1b481b7001a010414280070ff21fd43f793170112024436193dd10fa1ebc42480808123000c020800d0072011c03180070ff21fd43f78369036e0224142806d08e202b42218205001e186407a4089850a0da40db93170db25fd447e864d27ba21f437688c9056a4f82031c00700720c5c023800300720da40db8365001a01041428007283e08a403c81630ff21fd43f794912fea194447e93dd262e160437686e711b20ad410493e0808f0e9c01cc0030082003401c806300da001c0238045280a5a8caf88443001e0afc3d6887d1092177c2cd96130bba)) (q (ReplayFast.packedGroup 6 0x35e6f782b903c2516206acbef099e2eea063c81d18ee30ac60f8c6d017f2004bdb40b38d46454446240a99ca6009c66840939aba009c64340819396131c04c406f8d5258a2021d7330b39010605497a100590046253806f0086004424384a90082032ca478093092a28e42558027016601ce04497bf1abd010603780430952221c008848700824e8403980bf054d01ce037871d0e1a010c2548887090e004402093a10946089451c84ab2946009c06380730a06205416b8b3d159a334c53d4073910e009c59d80731aae0b5c04040c78952121c008804300de110c020c933110e09bc8d28185054e031c013886f18ba019c0208ea0818f12540138e2118ae393475a8e710d5a53cc81c9380817f196436081d10c3a1c34c0180270e3a21acb4a93772dd6457c25587fb0abe181c3d4864b0cce206c2c092a32cba083c0ce80bf0e0e08bc498905713c21b4c9ae8d58817f2f5c6ab96a71d2d02ce0138e28815f009c7148e9306b23a72040c0271c422f5c6f68eb501f6084485183c90da501be25380810952010c44380110e1a600ca0c94a32882032c3fd863f00de33a465c80f519ce33ac2a38461012706ec153406f8102510431f861d0952010c44394a30ff6032c38694193006004404982a700de2ffc5fe8c03180214e4a5786ab0e0602ba037c01101021c34c019419019612a4021888729461feca20863f01260a9c30e80bf00de28e425584a3018e02cc6808cdf19ee06fcb1d40b38f1602ca063ccdb0f163ad2037cc8117e2018c6418a4f00dd02fe65e8bf7197632fc66087030d6614e4a5780af815e278c3f287bb28e6229a049c2910376024a059c0c319b1024e6718cc51912301c3c58d048103129c00880430952128c24380810126104438e870d110e089451c89330a0609bc55f82d68127121c00880430952128c04088870e3a1c341128a39126609bc9ef969515560b5a040d55919fe33c466294012742221c51c94a3054e5104a1b84ab0ff618743fb8519136e26ec4ca89e12632024c31d80808127024c344867d0d0a4d7460095051a01024e0498c06815f14e438180c6815714e40814081980e2e4c0338ce3010233e2047c1c90d66084438387190b521584b6986db1172251caa540438bae010a020c1cd01b20102036ce2d132e39f2021c0ab008601460138ea480871c34055801100da02bc0289803095225a402195e710924ce40dd805529a6229c446811280871c1c01384870946023c62c806f1c4a010cbdf408f8e0e009c06a8d5f04220a5462a8e6f252a387a028c06d126609bc8cb80f7015601b405780bf004e121c0478069177a2fa40288211023d023e07b80ab00da02bc05f893304de00442438443004e038404781a71c1202cc698408f81b2009c115808f01ae24c4a8c8d5481ef01b4499844904dd02fe499826f004e00442438d57232e084475a84a91c42428c49890570886533c72640af80da02ac386941910de121c0089441004e02fc4b4406d8e1a02ac00893a1015e12a40368849095e0bec1738863022501b625480cb274200442438495021a128c07b80d500da0354013808f18aa387c737821707aa36b2036c06d0b4a0142057d3a128821c3435f80112df200b425481112bce212499c854d0b165d6443e9293015d0446065886f0156004424a84a92742121c25181108227009c7148c5d033e39e2088c0271c52317473c81891b6d0436008896881ef009c7128c5917d23a4404380f681af009c69f80d71c950386013806f17d23ad40598e508157343467880e10d7e032ca47870d28320044086811119fe301c6628c8900ce33e463180c319c6341444688490155044600881bb19fe301c6628c8919f2030c682410d81c2510431f80cb291e1c34a0c801101e610f43458cff191233e46818ce31106301c10c86b31ffe24fca9d86970217067499c8d04820f022c952950303e1040e2d485610c3e27f44ec85c481c3038468640f9833a4ce468340e181c233c207ac19d26720bba070c86f01c2301c9d08c89089233142518ce318c60f02070d4410e1a038400881e901f2340c31d86cd19f212a42518cc519c61f542598d0510924ce417d819d05ce07ac42b8863124e03d403340f983d2510435f8011090e17bc016864b157e12a466284a319c603e468295e710921534057858b252621f207cc4b3034a1fcc64f40f5932a49aa061c6b3018503860088cfe81af084414a40d58cc2009c0d1897e818f158453440c38e06069429c92e1116902fe31d8d5f19a63a72059c21108b502be32c870d0e3a0fec0d588a7002e1fbc2a140aba07e0bea008c70b0022600c9b5886f015602bc00886c12b7a1c2c9b0936b2506221c0138d5f1d263a7442f84a0815702bc013870b00221b04ade936b30064a0c05580b300a22f645ef8561232e2fa432a86ab025e0ee2059c0af004e004436095bd26d63a7405580af0422009c008936b25063a94749844300ce4e6435591971d4102ae05580af80221c2c9b5980310de030c05f80110d8256f4016870b26c24dac0598ab7015d02ce05980c3017e4a0c67c8ce310be086444388e281871c2c008936b300621bc00886c12b7a340c05f80b30e160044360872d0c3a4a0c07e8893052233e4033885f03a6238c36b9462817f00449b58cf100221c2c9b5980310de1c2c008936b0d82) (q (ReplayFast.packedGroup 6 0x3c42f8887030a1b140eb8723004e096c9c180a320ba047c0058ea101f6221ca52804b03ae096c4e58113281a01bc9c1819d0146121c3fd8a39095650dc0c286c5042e1c8c38080270caa1aa404c8831114621dc99a94a10b425fdc4f8855f0d2a273c4f0821b049a283c0bc839101d6043408b82a3006a362a08bc99512e2105c1ab83b308ba38841098e22821b5d8c72640eb9b9e00d46ed4099910e0614227905d0e4a03eca1b804b03ae217c43485710e46009c02788a70f7e1b7cb6795390b2602646c595fb1b3a35f41d9904123d248d48e182a52c3502660138e991bea019c1518e291d3a0ecc731406fa94a50dc45087ef029d002e32187130ff203acb8a817b021a159c005400f809601b4362872501f6113c0a281d70e46009c114844304b64e0c0518113118e04ec72a97ef20ba00b437286f10dea086cb6c811f00ca283c0e0927123a6003c02a814111a2141426082a3210a47fc2e191fc80db01bc0a28887030a1c9407d844f0096075c3918027022e090403680032aee5b442468e2515fa17f47048dcf0d8e217ca5288691b1202641518f8f0d49045e07d85f880db0514392844f0096096c443818503ae1c8c363885f2cfe5294036809904021a9436f86ed0de204640a88251022e002c324818280df051407d8725004e01bc08ac003091a38a2037c72501f6113c0a2804b0452110c09d821b079e047c37b86f10dca009c0eb86c7104a01bc10b8723090e020445388312cee23a403640818452231c36388a1062a0c6c18f8081022a2d3447f408184b6075c391813700f602049389533144905463fc972101d619c401685eb00da0154a5941458892012a036c25b00da077a04cc1d704b6272c3d492f304a2086c04c81df141e194c13e817a8277096c9da4113822e504207dc44b00950356246800281830c74b6d88a880fb37bc51b825106420c8c3fc80c080f71c8c6f785cf2d8901b60eb87230436508c12883d1022e1d6c41580fa80cb2184a07404b80fa012c392807b00ca09e406a806d04d6044a06ac07d0e4a01ec032888e80fb012c03686b10e4a01ec013806500fa08a472a94f326322854c00814108aa044a03ec06d00961c9403d806504f21c040138967045239e410b848d07aa231a036c0650121012e02580271c52019651a807d00f6012c220806d043e137c24e888d09020194709849d2f521c9400181a10e020b740de8067039a517c94c883107d222a417f8305061641b48809107028a0352032c06d093a01f403d804b177e5ea416e81a328420192036c07d00da1104358807b0e0204ec0a69381094e019c0e694f3124e4c64a9b8989142a504cc0086291cfe3a3c73e8e832aee2164395863510fe37a43fd84cf1179053635889352632053209dc8f517a101b6025807b00fa11045df80671c7e1ac43808d97010a502454c883b0c6218a47188dd500da1cac71a407d80fa04ec22a815118ce12bc1dd82dc82a301ec5bf413b946a314409d807d00961c9424680030a4e17b209dcc5100fa0b74083c44118ee038e49c806680fb012c61e407b80f6469403e80e3020e01ec44381850227009c47a8e78820f009c03e8c5c81c701f4013804b1c5101f651a807b8096041c2268113022a04ec0258107004e38a40d08b4d16921c9438097d10e72231c73c820f0436521c24693f70c3a01f40458e93075201ec07141138276012c08380271c52068475286b102661c0438a88d102a6054472a8113124e24a498c81cd10b2133c25789951312174c3dd8a150836209407480a728260f7c32a877704564e7c4fe803d0b7a02242b9847c82a7041c392813b0096009c71481a11d4a054c25792db12ce06f40b08117103a15f474e913d0c42055622a897682a7218c0f180271d4a1c8c73c948702a65c840a0862b1d264b1c2b286c32781054e38093811262262446884c91106009c2be88bd0d1255c20a8c0271c520536a79806680bb18f402e413b8122041e092813b0882012c7b18067097a1104025813b1ec6019c358810729e656d44938de9132a4a946d4410780ce21640e686b104c21c0470d8dd50ade085c441814d022e365c08392a51c5a4cacb6e8a5d2f3905364418dd50d621c5440e8e350aa63d749c88a5b14ba298448e88eb143217c4a09413b827604962538124827711040258f63187a31dc0338c2b18a2123410b888307fd04c63fc88a881132164267951480971c94223804b04f204c43a580270062022409d8e5117d2167454c8db28277117c2548027034625a4a108bdc82631c9438080910452117cbde81410fca600406c862f1426174c4ed85cb0b921b5c29b811d2bce2092025c13b0262111c2548027087a221c22f884b2f7a50dca52803111b21fbc0a7814d1ca21674748804b1b65053e02792c711ba206a0a6c1a30e4a009c2b4413b82621ac422384a9004e117c42597bd11b21fd40a0813b104a4ce4af3843d033a4b8c72a92c7039a07bc0a1931c8277009c0a084a9109623640d1813b258e10f472a81cd2532050e3928621238905063928976827719843928568826f131c53e4131888e0222094c801142d049627482610755033e33080ce82470b1c28440f7894e03da08fc88908a504662548afa82230044777410da19e0efa081c48909ad03ee32f81d481ef110433a40e1893a120a02fc5c300bd) (ReplayFast.packedGroup 6 0x144436193ff002e225a038c49b013e2a746f784e12d32043404c9529025a5b5403a807108aa03bcbc782f32f52112c0de80c104e214ac089846f023e02fc22a84e10132126c98988d911525f3418292712fea525c51240c1aa521c34a20931326e202fe43b88710319027e44684e10936027c12e821f09be147406b9277090211fcbd48a7507a64c7c16e81bd093e236445496a1061603040058003017e380c07d88cf01b2089c217910c817f2f945dc8bed017e2f1a060cb93018230146578cd11a161ab441d40c19a1a32c406381291a05027e24d809f0a421154bd4844b037a030415d8f95057203a43a7801302960a7c1af9181177d0306225809f0a4224ccbd481bd08aa1384545849b020e207424f8ae702260454141930301820a7c19380170092160c93883d329221ea4b58932c822b0c84191814b0b065014512411395ce581422a888d050e0bc4179846f05524c5c3cf87a902260c1414f88a9115a004c00b88790dbe599a089ca25230255b483a811317ed041e8558e03001232c204fc4e11516223424d973b2f5229d4225852b04e21c7438694410d7e4c4c46d884710ee20fc43887ef27ba027c1828107144a045426a80ac820f03a408396c4822b28949f387b082272e2463d8cb5194639b466340c7818e019a086ca9d024d041e378847e81f70e545f540e985760ae43ad801f07a500a60148a251ece24b480e80a481c702140a440299f2a395a00ec16f10410056014801d002a009403740dd89360bac4fc847b04424c7a05bd5a12646567a057c6b11635026656f8a8a80df5cec111404395160584037400988960b7402180990776069c1ec8009093a138409980350e4a09c40de844121e629d407b8067015e03740748c68815f00d40578d688133112c04c80098896038c05b969b05ba002402186a9088203ec41889852b82314207dc72500860b741dd84a7000622a424687f901ba3a02071c0b72d360b74004803501f6110c6bb80e31aa103ee16e8009016e5a6c0d380350e021104075814d2cde3542075cc15181a24e460540b785ba002405b8a39294a12ac075914108964dbc16e80430776069c1ec8133006a1c9413881bd0baa23048758c27188a0a8c60d40eb816e529451c936f05ba010c00483bb034e0f6409980350e4a112c13881bd0baa23048758d411a4e0a8c68b40b78012112c16e81a707b2010c09980350e4a09c40de8441094e143400190f5091a34846f5953d1c91002622580b72d36010c16e844701d6386c00484c305e903ae01a8d38816f010c16e80b701d628e425580a3089603ea051c2110d52072405193ee81f7111c61e40eb88960b7405b8043088e386c004844107e9002671f82110d5200d461e80090392028e0518524816f00d42238d388147068c49f89410ba64c642a4404385ba028c2238043016e12744468725000655dc27080f70882112c06e806718ee03a60e99141099a1a7494c88390b7a37ea06ec211034e1aa403384d110b253048098c66816f1274392800309c200d407b8441089635dc057c0351a56019c42c84cf034e00d43808c13039a40cc97d89568147112c0218099888e11042708067006a34e416e8099187e574407b8dd6813300d469c8211299e30f4121893f2af61eec7189579014d02268d192a10e85020628d800280a32e645d189971735010e0288043088e0b7451c84ab0102386c8a083088103014401a8d5080a3112c22382170086221ca0d82dd147212ac121806700a252540e9957b047612344608e3080a300d469c95b51825010e02184471c363a3c22580351aa20b746289141088220dc033404385ba1c042238051008638fc0d3966f0cb624c2021c44b00a21c040218901020d010e0218c3c80a300d469c8d77089600d4609899705e9012e21c80668087132c44182170d5219543808715034651ec0e48525127e2504abd85d30f76247498c811d01d202dc0f6803d0aee037448192d1014e1ddc2a0400b801603ec0284035801603ec0138089234a3a92005c04301f6002c25780348087010c040804b01f6009c75083bb089238a2040c0810113002c07d803480871c9402580fb001622cc01a804301021c0401397991d424af48b088af24de0ab42249383095603c472a88d1238a050c2be8e29033a231cab588590546266420b856d09460f7c0014081916603ec3928154808722cc07d80432f3101be3ae87611032184a021c027009603ec0058449006a0ab495e84ab22c203c49378443043e1154037859d1ca23a6c74880431be236cc08d88591002266415189eb082e25d41d884a306b60b6c996406f809649bc15680fb004e15f40578e98806b009c73c400f8c5203fc40094f7142227844c486010daa0222005c027001603ec5a4400b801e00d4005806d910e06141534035801606d4025400f8096002c35d86590e4a03ec22781d70e461c0401381b50e224ce442495e71c5206740d784430a6212341e78e550006047c007966f257e174c50982e11d2a153403294bc801f110c114813b0dee0204453400b828a002c0078887030a03ec10b8027147250dc2558e29091a00d4728859d1c0236cc1d993c90546251449840358d5257041dd88310ce225aa007c14501f6012c01388250886395471489391d49002e0a2872501f6009c2fc811501f6113c0a2804b00da)))) (q (q (ReplayFast.packedGroup 6 0x12c00a95bb002200ac00a96890036010cadd80170052004400982dd037a068c22089331b46361c29082652c161234897401b802a56ec0098c1e802f111c02180152b76104401480110026003c015893305ba06f4a76852104ca006c0d186ad002e366468884c51635006e60b801b1841010e00780131b51005e4cb85fb1a3d005600a81e9002600a422384a7001e00ac00480171b4d00a60098c9e802b004c00a8445183d00560098015193d007e225802a802b004c0078014802f03546ca40159b52365c25380d48027111c253800f003e1104225802b05ba06f400a89330a42099401487050026085c00b8043034601bc69693c5269e20c449389291152415c2e987f928f608b469980d900a101be10b8705091a24e448083d51735010e220844b002e30f400dc48d034e03ac265912e802f31dc00b8e112eba34ea00bc2170e0a12341ea89071745004e35f94410e1a3a3c62880131c0e34bc2f290588027068c02181c312521eec0538831051222a445587f50ff21fbc44483d122060a7c00980170036079c9f1931700b252a2021cb9d17864502014cce31a1a00740148043171243a463d40438d5a010a014c01d17ee2fe45f888590766396200ac015094e112c015800f003e1104014402b8cb21ae438888492bce4ce43a084a5005500a600480e4802b112c02d8441003e003c68680290a3e14a41d3801480b7129c16e95230cb21ae438888492bce4ce43a0802b915622a4acf975900aa49c437487f929a60644032401599c6005460386ad00562e2465a883b194500ae33081bd034a43d2014c01f0882112c686800f19c6129c01482710e46016c16e95230cb21ae438888492bce4ce43a088a92b3e4c0c01583d72976015493881dd2db2100c512405b980e33140d28b930386249c4ca809700cd00a6007801f0882112c67184a70a5600a4274802d198a016c16e86b90e222124af395a128a5016e02d8c070087019c50e8c88805b342c66a8c09191603e45164029894e14ac007801f0882112c2869531008600b42258441094e0b74a9186590d721c4442495e726721d0445588a92b3e407c981975900aa49c444581dd262e100c014402d8cc206f4016405b8d521ab4602404385760ae43a7801300ee0a7c03e401f894e003c9b78a392d3653b428f886908960a9c49981bd05ba00b4004801f00b6000c877848d034630ea016c84f21de455c067866f054606945fc401f979e39149e78de6803b132c2628c7c802b00542648ca4802b005426084cf19c9005665384c51965003e220844b001e138400a97a9088e3d8c07b8a510039005622580151062003c53a844701ee2944bd482dd1ec6138400f8009008600b403a93792786350a021cc2926f234a2016cc7326f2029c6a18d7513e20a8c0e682e2803f301caaa801f1986321c68594eb19a1007e67e945f1989005600784e1002a12ac26e84df09b61484989870d0e22112c223801f003a0b74016800912a900b60de8c0700ce331465882a3034a43aa00fc49b11520eb43b680e90616038200ac49b09e2110404693130e22003c136826704c2138400a801d803e327a00ac49b011a4c4c9ba800f088e03a4270804311521fd43f7973b262e567418288d904da099c130888d09320eb40018015005a21f4512868f02e6056430a801c805b21ec3e0875b292e065c1e9401589364c4c9ba844701d21c440de88a90fea1fbcb9d93172b3a0c1418582dd0dbe1b7446c888d002a0eb427086c300de21f42c180a10c3a18f42c9809f038a002406381a3278a00b48809003059243fa04fcc072aaa342404f94f6814305f4a5f976a813f1ab450a931903de02660d28b2480df1b0c037887d032e271a037c0a1013601ba046c00f075a4d1a03ac737182101c60508179030618f4b2b400f888e003a02dc0fb1c05003e220800e805b0fa471d401f85ba002468d8c1d092e4162007c88d0936003c26e928d01ba07ca007c88d0936003c28f8529005a42ec17f88071052260c007851f005a126c44690bb05fe201c98f8017003e4f5445686df0dba21dc074870d05f20bcc22a973b0a52016c270809908961e1c423887910e2029403295b700e252442b5816f229900b624d853f2625003e007802d0bee138405c8c9e801f112cbd481bd14ea126c0078a9d005a1384b4c8099011a03bc290978f00ea24cc2378305090a46040048c8e801f00b444684e10936027c10f84df0a3a516493b847f0d425ea49ea83d305ba236424f861b01722e146468c91194232740078c988173002c6e2409f89c22a2c01697a914ea112c16e808d0a4224cc24280090d5231e45c28c8d192e4a24648408d805a112cbd482dd14ea1384446849b2e7614ac138871d0e1a510435f931311b620c4423887710e21fbc9ee805900e211fc37886a5038a02349e28c1e811b31e45f98c91194253ac6474071af1a14ba02cc5670ad6192a016c88d0936027c6f780710e46097410f84df090211fcbd4978d0a5606f4123808d005a005c1e9931f0ea61d6c41588a9060a0c2c512934900b100b604f807104ba137c446849b043e11fc2958247011a5e3453a965509022a746f780ef005a01d43fa8305144a21dc43d88732626525c871407591525f1c195402daf1a1c8c6f7802d017214ec1e980750ea620ac14f91430ab90236bc680ad011a) (q (ReplayFast.packedGroup 6 0x317203dc07719e2002c02a4077819201dc466808e80ef0324466801301f10156004803781f2023c009c013019200dc11b813300220ff430e80551d3218dc74e807f13e204c4099823707fa18dc74e92831d2601dc424810c80ef20c467885610caa1c144c286ab025e31743348067034e10ec03e40558266004c11b83fd0c3a1c34064803719e20844016801101b21c1c02a883100ee1b04424810d0caa01ec3f288ad0dde21fc445888d0c1a169c74e863b1d2653443a1807d13e2033c82b94cf299a019c0e2823080f7036430e840d0cca5c2474e407782660244137812100ed0156099823707fa33c4108801111521f942068e9d0c76015203bc4f3021901560998cf101b23a4c016800f12660434137844929a201f201bc237005a04cc01384bf1266003c137810d00aa33fc01b807880ab510430e8027250618dc05e4037a88218743868027002200dc67c83c10a721c0c0138c6319c6223445588ad10621f943a189f113ee415c4ef92650dae171201bd4410c3a1c3425f80270c76340c2d480fd006e4cac221806710b2074c93680ef2e925f04b7b8ce30762250c150855f11b6047c4f3809f2ad221843de94e8806f03f44a089e52f7608fa009c02d00221c7402a80270e1a03eca20800f012218740868077010a4a0c03d8cff1a061c0c2d4809500fa069405589dd0b961f9445688a90dde222c4188037002502ae01388ed193d0256016800f021a1c0c32a80910d5a1c3401380c9002210f49d1884b00ce1a2c67188a912be21640e688830fca59c49d6408580ee00b40648055001e0434a20861d004e03ec0488c890266004467c86cd010a33fc29c87d500fa212c45480610fca27742e44085804e33e4a20861d005a003c00886371a061584042807d109604c2042c10d0caa0244356802702660f640d281bd0fe202ac3fb85150a2e08540334077805a032402a800f021a009c07d80910e1a32240088085115622b4425807d00ee33e43ea87f919fd01de02a8027019203ec04880110e1a322404288ab109601f4418802d001e0434a20861d250601ec67f8d030e0619042d4945f13e227ec34389e111e217fc09a8076810b00b4007810d01221afc01380110e3a1bbc445888d19c612cc042928319fe1c0c04388a92f7a20c4009803700f9021e444889901ed021644486ef01a600b4007810d01221afca208933004e04cc008871d19f21b3404287f919fe5b4429c87d500fa031c4308059015a1a941249052810b009c09986cd19f2223408680911152212c03e81bd003e1f540d2900519fe1d4495b946c80ab357c02a93a118b901e6224807c80ab33c402a80c9010e3a4c9418e9900f63a7467881a312be01e407f8df511da24d49bf82171c2639e203cc0850c4603640718911122a278498c970b0d0e01e2043c1a30d7e1c142b880871d3a56f474c85e901b223bc31685590dae27742e34087810e068c35686550c4e1584055806710c6025441889ae81571c6442c81cd26024d0202ac02d021a003e9db86b500224ce442495e70e8202ac45480550bb2003ca6940ab8022407c4289678811f002407c808f10de02ac0658d5e8157009c0658c88811f032443786bf121e041c0868655046e523c3869441012208d431f80ab00fa030c01391411d263a6474e88b7011d030e67f80c319f102ae35681c90caa1c6c11b801101e610f442585a700ce22a442c87e520b233fc67c8d030e0602aa083c709300608dc11a86bf121e041a086cd05004e3a82083c0111092579c80f82fa81f74e8464440f98012257207bc7f5001d03be25c958081db1be43e985b281d748bc88f83ed237101be67083b319a1005e0378016801f01bc00740e980de08e2072c06f01d90386037848e81bb01bc47f406b80de01aa06bc06f0f0d03560378aa6819f01bc42940c780de45ea060c06f108102fe037819a817301bca4640a780de535a052c06f11a90286037935a813f01bc938409980de1d9a017c06f005d025e6ab80271901008e04b80230c4618a475b40979d821c5c3178eb2802701bc00988d4811b0ecc15182012352105c81082cf12e6266a040c487207500ae0158009169101f60048e29004e331203dc70d2df101de0d281ea80df002403740758a2e000a037cac1004e2d32032d1b3237e0f94880405b8bba4a9a028c8871089012e441885903a60864b7e84588087216c961402d969200ae0138abe803f33c4662848919c500766be80271919005e9f195a280271b0c032400f8fde49c498b979e8013004c528800f003a005c00484470882112c0724009803a00242538447003d005e00e802b00120b7451c84ab26de28d400784470896005c016848d1c1a30ecaad8d36805b39146a7955b189d00ae9b78029910e06e4153401d8882111c6848c9f00ce004c01581250052010c225805b005a00746628c892eda301a021c00f19c500ae0148013094e0eb4007804304c200ac51d852a8057003c009802919c6129c02182610546112c02d802b037a012c6628c0707660694001910f2fb6006c88a83e921fd012e15c8def00ee094403d887903e5010e6588ce31a1a322442c8e68805334242238a3909564dbc51a84a7001e338c225805b005600a465a8bf92eda31f2014cc07013228b4644401b8556507200ac8830029005e0408a38802b216420e4013802e) (ReplayFast.packedGroup 6 0x1dc008803f192232546498c9b0dfa040a024c0b9001500fe6da8027193900e63ad8038807b22a404388aa807303042d6401d804e03d41cd40178a26000a007c0b71b69001e004800f124a001a007c00700c60eba003c0b5003a001c35f870d0e5a018c02d864b110e00440158111107e217caf0801711ba016400796bd0b424ac439094a5018a00e40fe865f040a02e451c936710960c74b44826f2802020c01e401d8d7e217caf08111005620fc06a4007803a1afc386872d022200ac0088721007e0c8402485d1110e001c51c40498fae1c844438a39017210d2003c007294500fe386801100a21afc396811100c600ac00887e110ee261ca52883f013e1e3c32587a90b41007635f885f2bc2018c01580110dbe19742dc872d014e007402689870c9500762dc86bf022200ac06d865d10be578413b80a70f562d3c3f2801106421fe400e403d80fa2344024886f01fe00f47d88f6b07ce3c8a01ec3971d390076088884b0dde4e4c01f80630dbe4ac49b39689002202ec9d08205144a00740368049007a346403440bb889a50041374097a7260de4a5140638d7e243c088883100561c34b44800f2882212c065948f046a18fca5287fb147212ac03180270135018e03e8063021a00dc4d481a51906151c04b406380c633dc4d48bfc816b0044341409b9abe00dc82c810c80af0db41d740499e163c241ed8f02807b199c01386448003000401e84a9260500f6024803c809b1964000878f0bb21bbc4f440498002015cbe3403d800219643c786ef093100060008409000212a47a24001850602d402680490d2a1a34bf1859b01920c0404d8001001a1f8400880bb019a0814008800d0079026e37886ed0cbe026c0ae80d1005d033600482790079032602687e1009a0124b618104809b03243468695009a1682064c68d0d2a1684006887705d100f677c8f591ea6170c01e40b5863a0c64b6d8104807b196477c8f531ec23c6405a803c818f1a7c01a87f681870b7462c8027180502f68dc82c9235902be43d86a5084600ea036c4f7191d01562d4862109760404057823f2ede1a1ca4f4031806201b2028c71100a1011e3fa80e4800f0de40664005800a061c00380551ff500160238004816f00d464a4007800e153c0c340078a9e001a057d0571422250c4f38a470cf6509a056c443005600240568a39001502b628180b90a0d02ae25485628147121c0508037021a33c498a8d5e8143009c04ac015191101ae51282010899019603282c722420f8490b4065a3ba0f848864055827e04e47f84047827a0152002d069028e0012020c065006700cc88c83e3224d00ce1f08770804b011cb3190fc801b0094254802b1142227425187f50fde002c390806b01422314006879f169e039440d841f014600eca1e860b26a5003600480411142128c254802b0fea1fbc00580a1015602b401b87f9113a23144b5802506360c7c03b804f025604340d2800d0122442420f97ab0129003600880f9095218ac0068032815b1b1c43e40ab80561fd43f7800b01422284055820310f902ae254802b0fea1fbc00580a1114204ac0de404180161fbc3fa87f9113a2284254802b0022002405088c50156113420f811f01ca035446e80408157227401587f50fde028403584a31142009400480b30d8e21f43cf930d169e0aba01ec03d0012170433189cd1212037c013859d1d3d00963fc8024814712a42368199079d01060278648804b00ac01288a100161fd4087806a804b12a401584a3021201041e783d1004a066441688a50146002a020c02b0fea010400540a38e4201ac40a80ec812b02541f6911320e6048c89d40918122475c8e183e522110256850925702464812048c091246e0f8489f409187c60fb4895408f99d600546414081802a33ba03fc011003303e4b558e98802b0054221807f003212c40138077006e1e2c08592f680f7004448b4015802a019a00cc019004e338a00cc01500ce0a440054015802a01ec00c401580f601dc0138011090e342c00a84a319c101ee03d84a9110e4e4c0e984b7082208dc013850f0056128c153850319c634148cf80b90432340c338951b0c4225aa03fc01112a501ee00880f880ef12a403e40558a9e41a409a908c8097261c005403792f2002462e401388864172005c009019201dc67880131c52012c73c8883006e1c040058d5f03522404033844318b9012e03b80131c5233c4064888d0096019c42c80550016357c10881d324ca134449f89410ba64cac03d8ea10d522534abf90a280f71c4499c8849033a22ac2438a4c809701dc0098e2919e2110c62e81a100aa002c0258d5f095602ba025c077002638a4678844318ba068444680c90e4a1c0400586b104e6357c025871110921ae404080b6809731746788e291d4206f48a084d31bea06842519565251a0f2c37288bb08aa07cc07090fb1d3220c440996ab2935004e03b807b1abe33c4064802d0026023c03f8ea10caa1aa42f387011abe212c25488a903a613440978a5f009639e41e393a30e263a643158e93010b1b0c07b404b8c3a157c1089265127e1c64441804b04c617cc74e407f836a5a3421e933918ba39e4ba980668027212c25488a900ee33c403d8d5f04220324016801312ba10f4033926509a2415c50882e11d261b0c03f8ea1010e06e203fc0a30892))) (q (ReplayFast.packedGroup 6 0x24005802b001a28e42559437004a026a006c00919e20024018800b006a003400c8e99001e357a006c00900461b0c42f8a390bde0084405880f001a5ef428195e10181003e004800b147212ac01186c3004a217c38080310ff6221c10885250066030c6f88449001e008474d403380121c0451c84ab042224f429280230d8653dca8d8a1103a627849ae800d1c9e31042248020801b002401186c300060a4421e8021001900c6a52800a804703e400480311d323a4c00580251d42000c678802300fa154422481a3006d00c60058003004e03e4018873b19fd00c60048025004e33fc0868cf929ee14e40188a1500fa112401b80610116257a010c00900561c7c4438a3910be5294012919f1016203c00d80a52bc20054010887d01aa1b7cb24811f083e00a477585651cbe0824019805700fa00745ee8df31ca64f3c6da40338012203c45f96ff258e039c038839100fa0074364809c80530024226401d80060074011c009110e0f646788e99091a00d473c8d5f052208440118491004a3a82011c00900ce074cbb394cd11a212ac175802309e9005e004888707b200ac0018027091600a401294a510be007c086896b04d60a443b186a91912019c46880552512340c437880b101e006c05287f5013e011c1e68017006233e4027895f05460272018c08907d6154200bc009021a0674a9c8f390aa2017467c40018002005a017c001007900a60008074804b00040284023800242ea010c00111b1007600089868037000406b4015800222aa009c00106410046000804a801f24f4b7d400d804e39ca001c0010005001645480018016002451c84ab000222cc007828b00ee12a40088487000a13e4a00850100620034013801d006a2d045a180131ca639dc48b8e9f11a6021c10b87050d5a54fc53383ef106a20cc4c78995134249ac16f8042801b001451c80310a0250040008cf100ee00442438d05006e019c07c8cb10d52069411e895e800b28e4255800d000a005404a8cf0802b000499c801500ee121c013870100e5005600884870102024c0368d450022005474f400f801628e428d8001001a001499c800f1062006c051400f9472146c00d800d000a28e428d800100ee00441398025083e003a002c0010952001200dd401001d004e008800118b5001600297b90379003e25480010899001605580018026000422184a909465f6a000c00b0026112c00786c700364a142548677004621bc41f88a303ae0834391878d001a0c34981831910e200ac0088a39294a02e406a82450496454c0028001159d006e007801310ee110c225802b0036081444d800b12be02e402b93688037004c007844b003601241d7401b804200340098871064a128c44d801b03ae002c04b846b1185008601080238946006a010c00b00420c4c007801310ee21c4221844b0d8e00ac0088a39294a02e486680c712be1c8c254802b00ee28940358045017e508c03291671ed608741a1802e80430c4c00988770886112c102800b294a28e48668a2512bd003e0058013109221dc221844b10621b1c0158077294a28e405c85d50946140c074819d250a0804010800f0046338c202904301060432011c077002202a403d806f0546008a007c011004e00d400780870047410c8d44021802200fc01a804c803702b4009c4a90026110c251801b023e4c0c18c80090d8e00ac03b8011001a0c347a7800b10be529451c888710fa19c4453879f0f06014c38786df04ee026405380210ae202cc28187c300b2016c2c980e900be008c91540218952004c221801b023e0024363802b0022217ca52887d0f061c3c13b80408027128c00484430d8e12a401580770022004c005885f294a28e4492888710fa1fec25593510baa02cc281825b062603740788d79053a5fb4106895f01f2019c01a808d19c5004e005800d01423d3c00484430d8e12a4015801110be529451c8887005221f445386df006600840ff81f50026194c35280b50f7e043c28186af006a2212010c033294a1b1c42f887d0f3e221c3388a390012110c254802b002200843e0875307a203e44b5803b0a0603a4063403b947201dc0088501233e018c3248090804300cc0068887114e1b7ca5286c710be21f43cf8671147217547a78009088612a401580110f7e0104087919f007602bc03485930b120082020c5032706031a010c02b0a02043c02080770022257c07c896b00c602f4010406380fe1884013808e8083257c4b582cf058602c481285bb205500ce0068887114e1b7ca5286c710be21f43cf867114723d3c004844300ee12a402080b700660f4401d87530ebe4c349ff8593103603ac2808062816f12a403b81ff00260aca05aca39016e5292020c00d110e229c36f8671294a28e42ea86c710be21f422184a9005202847a78009234e01040ff81f50026194c35280b50f7e02de14092f3233e246a05ac79f00d246dc0158011261a043c2c98503001e46f40138cfe808346fc3cf80770952010488083d100761d4c034930d236e164c33191bd1d6902863728728810300440408092802b00546b7406d802201b2043c07700220cc202dd08721220f94837400f801e1b2401a805a810701dc24383f313265282036cc5b002a3042034c7812691018e050807e80b7332c1518ca880b348c489183e5243101260158048809b) (q (ReplayFast.packedGroup 3 0x2a64963886e801f0024002800100164694006802700060054425801e800b0034466802300061b8c443888d16f23a3c3618489005e212c03e40018016002401186c3001a000401387211472217ca528025001e001400a804f2bc21f4436f87bd19fe3414644802d0132011c20f806703a6004c8cf85650a065a2c01c807d0412005a009c29b1a061d8c310967519c5003e0138c89001220fc0158847294a09dc06a80271a0633fc02a88d0801b03e4005801d00f2002400580310056003405c80230d86217c408880d0036578408787e514720de44928025102a221cb91802907ee004c069800f19d233ac8f28460801f) (ReplayFast.packedGroup 1 0x80070015000600880f900120014000800d004e008c001800b294a06148d2943700ce003c3708cff005a007cbde8449109600dc042895f0536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40235 : (runProg 6 (evenMask 217) (s40235,get4 s40235 0) p40235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h86 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2807,Z6743,(R u1 Z3 1)⟩,⟨(R u92 Z605 92),Z3721,Z7543,(R u92 Z605 92)⟩,⟨(R u92 Z1344 92),(R Z4914 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2020,(R (R Z5573 u56 56) u120 120),Z2020,Z2020⟩⟩,⟨⟨Z148,(R u45 Z3119 45),Z6947,Z148⟩,⟨(R u49 (R u1 Z850 1) 49),Z4032,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,(R Z5065 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2216 43),Z5731,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z320,Z3373,Z7190,Z320⟩,⟨(R u86 Z1126 86),Z4448,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1618,(R Z5172 u78 78),Z1618,Z1618⟩,⟨(R u45 Z2333 45),(R Z6106 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z404,Z3551,(R Z7344 u16 16),Z404⟩,⟨Z1193,Z4750,Z1193,Z1193⟩,⟨Z1864,(R Z5335 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6342,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2839,Z6795,(R u65 Z26 65)⟩,⟨(R u109 Z663 109),Z3769,Z7654,(R u109 Z663 109)⟩,⟨(R u92 Z1388 92),(R Z4951 u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2051,Z5609,Z2051,Z2051⟩⟩,⟨⟨Z180,(R u126 Z3202 126),Z7025,Z180⟩,⟨Z936,(R (R Z4108 u56 56) u120 120),Z936,Z936⟩,⟨(R u126 Z1552 126),(R (R Z5087 u78 78) u84 84),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u107 Z2239 107),(R (R Z5775 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z344,Z3415,Z7233,Z344⟩,⟨(R u86 Z1142 86),Z4514,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u92 Z1657 92),Z5223,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6182,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z471,Z3589,(R Z7384 u16 16),Z471⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z4780 u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1887,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z2976 124),Z6833,(R u1 Z44 1)⟩,⟨Z750,Z3830,Z7773,Z750⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4992,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2086,Z5653,Z2086,Z2086⟩⟩,⟨⟨(R u65 Z225 65),Z3255,Z7090,(R u65 Z225 65)⟩,⟨Z988,(R (R (R Z4176 u56 56) u78 78) u120 120),Z988,Z988⟩,⟨Z1583,(R Z5121 u78 78),Z1583,Z1583⟩,⟨(R u107 Z2275 107),(R (R Z5843 u56 56) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z365,Z3463,(R Z7293 u16 16),Z365⟩,⟨Z1158,Z4569,Z1158,Z1158⟩,⟨Z1754,Z5250,Z1754,Z1754⟩,⟨(R u49 Z2496 49),(R Z6244 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3620,Z7435,(R Z510 u78 78)⟩,⟨Z1281,Z4837,Z1281,Z1281⟩,⟨Z1961,(R Z5403 u84 84),Z1961,Z1961⟩,⟨(R (R Z2677 u84 84) u120 120),Z6526,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 (R u107 Z3033 107) 124),Z6872,(R u1 Z99 1)⟩,⟨Z811,Z3885,Z811,Z811⟩,⟨Z1488,(R (R Z5025 u56 56) u120 120),Z1488,Z1488⟩,⟨Z2155,Z5686,Z2155,Z2155⟩⟩,⟨⟨(R Z273 u22 22),Z3321,Z7146,(R Z273 u22 22)⟩,⟨(R Z1063 u22 22),(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1602,(R Z5143 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2315 109),Z5993,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z388,Z3510,(R Z7314 u16 16),Z388⟩,⟨Z1177,Z4648,Z1177,Z1177⟩,⟨(R u43 Z1789 43),Z5276,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z6286 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3680,Z7504,(R u107 Z556 107)⟩,⟨Z1315,(R (R Z4872 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1988,Z5531,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6606,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2812 u56 56),Z6758,(R u1 Z8 1)⟩,⟨(R u92 Z610 92),Z3737,Z7585,(R u92 Z610 92)⟩,⟨(R u92 Z1348 92),(R Z4920 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2032,Z5588,Z2032,Z2032⟩⟩,⟨⟨Z160,(R u126 (R u109 Z3137 109) 126),Z6973,Z160⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4052 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1520,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1520,Z1520⟩,⟨(R u43 Z2224 43),Z5742,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z328,Z3380,Z7196,Z328⟩,⟨(R u86 Z1130 86),(R (R Z4455 u56 56) u120 120),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1622,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1622,Z1622⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z411 1),Z3559,(R Z7362 u16 16),(R u1 Z411 1)⟩,⟨Z1197,(R Z4755 u78 78),Z1197,Z1197⟩,⟨Z1873,(R Z5341 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2928 113),Z6801,(R u65 Z30 65)⟩,⟨Z689,Z3800,Z7658,Z689⟩,⟨(R u92 Z1392 92),Z4974,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2058,(R (R Z5613 u56 56) u120 120),Z2058,Z2058⟩⟩,⟨⟨(R Z190 u84 84),(R (R u126 Z3206 126) u128 128),Z7044,(R Z190 u84 84)⟩,⟨Z957,(R Z4140 u78 78),Z957,Z957⟩,⟨(R u126 (R u86 Z1563 86) 126),(R Z5105 u78 78),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,⟨(R u43 Z2243 43),(R (R Z5798 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z348,Z3433,Z7239,Z348⟩,⟨(R u86 Z1146 86),Z4532,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u92 Z1668 92),Z5230,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨Z2476,Z6200,Z2476,Z2476⟩⟩,⟨⟨Z480,Z3598,Z7400,Z480⟩,⟨(R u86 Z1230 86),(R Z4789 u84 84),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u45 Z1892 45),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u124 Z2984 124) 126),Z6850,(R u65 Z64 65)⟩,⟨Z756,Z3848,Z7778,Z756⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z4998 u56 56) u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R Z2096 u120 120),Z5662,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3262 u128 128),Z7104,(R u65 Z232 65)⟩,⟨Z995,Z4206,Z995,Z995⟩,⟨Z1587,(R Z5127 u78 78),Z1587,Z1587⟩,⟨(R u45 Z2298 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3488,(R Z7298 u16 16),(R Z375 u16 16)⟩,⟨Z1162,(R (R Z4574 u56 56) u120 120),Z1162,Z1162⟩,⟨Z1769,Z5258,Z1769,Z1769⟩,⟨(R u49 Z2502 49),(R Z6252 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3637,Z7454,(R u43 Z519 43)⟩,⟨Z1292,(R (R Z4845 u56 56) u120 120),Z1292,Z1292⟩,⟨Z1966,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1966,Z1966⟩,⟨(R u49 Z2692 49),Z6576,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z3042 107),Z6895,(R u65 Z115 65)⟩,⟨Z821,Z3890,Z821,Z821⟩,⟨Z1493,Z5035,Z1493,Z1493⟩,⟨Z2178,(R (R Z5698 u56 56) u120 120),Z2178,Z2178⟩⟩,⟨⟨Z286,Z3326,(R Z7173 u16 16),Z286⟩,⟨Z1068,Z4376,Z1068,Z1068⟩,⟨Z1606,(R Z5149 u78 78),Z1606,Z1606⟩,⟨(R u109 Z2320 109),Z6005,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z392,Z3521,(R Z7321 u16 16),Z392⟩,⟨Z1181,(R (R Z4680 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u107 Z1819 107),Z5291,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z6298,Z2522,Z2522⟩⟩,⟨⟨Z565,Z3686,Z7516,Z565⟩,⟨Z1325,(R (R Z4890 u56 56) u120 120),Z1325,Z1325⟩,⟨Z1993,(R (R Z5538 u56 56) u120 120),Z1993,Z1993⟩,⟨(R (R Z2757 u22 22) u56 56),Z6634,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2831,(R Z6770 u16 16),(R u1 Z18 1)⟩,⟨(R u45 Z622 45),Z3758,Z7601,(R u45 Z622 45)⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2041,Z5597,Z2041,Z2041⟩⟩,⟨⟨Z164,(R u109 Z3145 109),Z6980,Z164⟩,⟨(R Z905 u22 22),Z4072,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1540 u22 22),(R (R Z5076 u78 78) u84 84),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u107 Z2229 107),Z5755,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z332,Z3392,Z7206,Z332⟩,⟨(R u86 Z1134 86),Z4494,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1627,(R Z5195 u84 84),Z1627,Z1627⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6150,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3566,(R Z7366 u16 16),(R u65 Z434 65)⟩,⟨Z1201,(R Z4761 u78 78),Z1201,Z1201⟩,⟨Z1879,(R Z5345 u84 84),Z1879,Z1879⟩,⟨Z2575,Z6378,Z2575,Z2575⟩⟩⟩,⟨⟨⟨Z35,Z2946,Z6810,Z35⟩,⟨(R Z695 u16 16),Z3814,Z7683,(R Z695 u16 16)⟩,⟨Z1400,Z4981,Z1400,Z1400⟩,⟨Z2067,(R (R Z5628 u56 56) u120 120),Z2067,Z2067⟩⟩,⟨⟨Z194,(R (R u126 Z3210 126) u128 128),(R Z7059 u16 16),Z194⟩,⟨Z962,(R Z4152 u78 78),Z962,Z962⟩,⟨Z1575,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1575,Z1575⟩,⟨(R u43 Z2249 43),(R (R Z5813 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z352,Z3451,Z7258,Z352⟩,⟨Z1150,(R (R Z4539 u56 56) u120 120),Z1150,Z1150⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5237,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u128 128),Z6218,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z495,Z3603,Z7414,Z495⟩,⟨Z1254,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1254,Z1254⟩,⟨(R u109 Z1931 109),(R Z5375 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z6458,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z2989 126),Z6854,(R u65 Z68 65)⟩,⟨Z772,Z3866,Z7787,Z772⟩,⟨Z1467,(R (R Z5008 u56 56) u120 120),Z1467,Z1467⟩,⟨(R Z2101 u120 120),Z5666,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z244,(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64),Z7115,Z244⟩,⟨Z1002,Z4224,Z1002,Z1002⟩,⟨Z1591,(R Z5133 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z380,Z3495,(R Z7304 u16 16),Z380⟩,⟨Z1166,Z4598,Z1166,Z1166⟩,⟨Z1774,(R (R Z5264 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6264 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3653,Z7458,(R u43 Z530 43)⟩,⟨Z1302,(R (R Z4855 u56 56) u120 120),Z1302,Z1302⟩,⟨Z1972,Z5515,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 (R u92 Z3082 92) 124),Z6908,(R u65 Z125 65)⟩,⟨(R Z825 u78 78),(R Z3980 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1504,(R (R Z5043 u56 56) u120 120),Z1504,Z1504⟩,⟨Z2202,Z5709,Z2202,Z2202⟩⟩,⟨⟨Z300,Z3339,(R Z7177 u16 16),Z300⟩,⟨(R u86 Z1076 86),Z4392,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1610,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z396,Z3536,(R Z7329 u16 16),Z396⟩,⟨Z1185,(R (R Z4695 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1837,(R (R Z5299 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6314,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3707,Z7532,(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1330 u28 28),(R Z4904 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1997,Z5545,Z1997,Z1997⟩,⟨(R u86 Z2770 86),Z6719,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2835 u120 120),Z6784,(R u65 Z22 65)⟩,⟨(R u45 Z634 45),Z3762,Z7639,(R u45 Z634 45)⟩,⟨(R Z1382 u28 28),(R Z4942 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2047,Z5603,Z2047,Z2047⟩⟩,⟨⟨Z172,(R u126 Z3189 126),Z7004,Z172⟩,⟨(R u86 Z926 86),Z4092,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1545 u22 22) u62 62),(R (R Z5081 u78 78) u84 84),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u107 Z2234 107),(R (R Z5764 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z336,Z3397,Z7227,Z336⟩,⟨(R u86 Z1138 86),(R (R Z4499 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5201 u84 84),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3575,(R Z7374 u16 16),(R u65 Z449 65)⟩,⟨Z1218,Z4771,Z1218,Z1218⟩,⟨Z1883,(R Z5351 u84 84),Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6390,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2970 u60 60),Z6821,(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z3820,Z7769,(R Z746 u16 16)⟩,⟨(R u92 Z1440 92),Z4985,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2079,(R (R Z5639 u56 56) u120 120),Z2079,Z2079⟩⟩,⟨⟨(R u1 Z205 1),(R u64 Z3218 64),Z7073,(R u1 Z205 1)⟩,⟨(R Z983 u84 84),(R Z4166 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1579,(R Z5117 u78 78),Z1579,Z1579⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5831,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z357,Z3456,Z7265,Z357⟩,⟨Z1154,Z4558,Z1154,Z1154⟩,⟨Z1742,(R (R Z5243 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R Z6236 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3615,Z7428,(R Z506 u78 78)⟩,⟨Z1275,Z4821,Z1275,Z1275⟩,⟨Z1950,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1950,Z1950⟩,⟨(R (R Z2653 u56 56) u60 60),Z6502,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z87,(R u43 Z3018 43),Z6863,Z87⟩,⟨Z776,Z3881,Z776,Z776⟩,⟨Z1477,Z5015,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5676 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z262,Z3317,Z7140,Z262⟩,⟨(R Z1014 u28 28),(R (R Z4240 u56 56) u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1597,(R Z5139 u78 78),Z1597,Z1597⟩,⟨(R u45 Z2311 45),Z5974,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z384,Z3501,(R Z7309 u16 16),Z384⟩,⟨Z1173,Z4628,Z1173,Z1173⟩,⟨Z1780,Z5270,Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R Z6278 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3671,Z7489,(R u107 Z547 107)⟩,⟨Z1307,Z4861,Z1307,Z1307⟩,⟨Z1981,Z5521,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z6592,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 (R u92 Z3094 92) 124),(R Z6920 u16 16),(R u65 Z130 65)⟩,⟨(R Z829 u78 78),Z4008,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1510,(R (R Z5057 u78 78) u84 84),Z1510,Z1510⟩,⟨Z2206,(R (R Z5713 u56 56) u120 120),Z2206,Z2206⟩⟩,⟨⟨Z307,Z3355,(R Z7184 u16 16),Z307⟩,⟨(R u86 Z1122 86),Z4418,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1614,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2328 109),(R Z6038 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z400,Z3546,(R Z7336 u16 16),Z400⟩,⟨Z1189,(R (R Z4718 u56 56) u120 120),Z1189,Z1189⟩,⟨Z1853,(R Z5327 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6330,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u92 Z597 92),Z3713,Z7536,(R u92 Z597 92)⟩,⟨(R u92 Z1336 92),(R Z4909 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2012,(R (R Z5562 u56 56) u120 120),Z2012,Z2012⟩,⟨(R u126 (R u86 Z2780 86) 126),Z6734,(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2809 u56 56),Z6749,(R u1 Z4 1)⟩,⟨(R u92 Z607 92),Z3724,Z7552,(R u92 Z607 92)⟩,⟨(R u92 Z1345 92),(R Z4915 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2021,(R (R Z5577 u56 56) u120 120),Z2021,Z2021⟩⟩,⟨⟨Z152,(R u45 Z3121 45),Z6950,Z152⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4034 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,(R Z5066 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2217 43),(R (R Z5734 u56 56) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z321,Z3375,Z7191,Z321⟩,⟨(R u86 Z1127 86),Z4452,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1619,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1619,Z1619⟩,⟨(R u45 Z2334 45),Z6110,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z405,Z3553,(R Z7345 u16 16),Z405⟩,⟨Z1194,(R Z4751 u78 78),Z1194,Z1194⟩,⟨Z1866,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6350,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2893,Z6797,(R u65 Z27 65)⟩,⟨(R u109 Z664 109),Z3773,Z7655,(R u109 Z664 109)⟩,⟨(R u92 Z1389 92),Z4966,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2053,Z5610,Z2053,Z2053⟩⟩,⟨⟨Z185,(R u126 Z3203 126),(R Z7037 u16 16),Z185⟩,⟨Z941,Z4120,Z941,Z941⟩,⟨(R u126 (R u86 Z1554 86) 126),(R Z5102 u78 78),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u107 Z2240 107),(R (R Z5779 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z345,Z3417,Z7234,Z345⟩,⟨(R u86 Z1143 86),Z4516,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1659,Z5224,Z1659,Z1659⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6186,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z472,Z3591,(R Z7392 u16 16),Z472⟩,⟨(R Z1226 u56 56),Z4783,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1888,(R Z5362 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2604 113),Z6418,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z2978 126),Z6834,(R u1 Z45 1)⟩,⟨Z752,Z3842,Z7774,Z752⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4993,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2088,Z5655,Z2088,Z2088⟩⟩,⟨⟨(R u65 Z226 65),(R Z3258 u128 128),Z7092,(R u65 Z226 65)⟩,⟨Z990,(R Z4188 u78 78),Z990,Z990⟩,⟨Z1584,(R Z5122 u78 78),Z1584,Z1584⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5849 u56 56) u120 120),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z366,Z3464,(R Z7294 u16 16),Z366⟩,⟨Z1159,Z4571,Z1159,Z1159⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R Z6246 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3632,Z7438,(R Z511 u78 78)⟩,⟨Z1284,Z4838,Z1284,Z1284⟩,⟨Z1962,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1962,Z1962⟩,⟨Z2681,Z6570,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 (R u107 Z3035 107) 124),(R Z6885 u16 16),(R u1 Z100 1)⟩,⟨Z812,Z3886,Z812,Z812⟩,⟨Z1489,Z5030,Z1489,Z1489⟩,⟨Z2175,(R (R Z5689 u56 56) u120 120),Z2175,Z2175⟩⟩,⟨⟨(R u86 Z276 86),Z3322,Z7148,(R u86 Z276 86)⟩,⟨(R Z1064 u22 22),(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1603,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1603,Z1603⟩,⟨(R u109 Z2316 109),Z5994,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z389,Z3512,(R Z7316 u16 16),Z389⟩,⟨Z1178,(R (R Z4660 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u43 Z1792 43),Z5279,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R Z6288 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3682,Z7506,(R u107 Z557 107)⟩,⟨Z1316,(R (R Z4879 u56 56) u120 120),Z1316,Z1316⟩,⟨Z1990,Z5534,Z1990,Z1990⟩,⟨Z2731,Z6610,Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2827,(R Z6765 u16 16),(R u1 Z9 1)⟩,⟨(R u92 Z611 92),Z3739,Z7597,(R u92 Z611 92)⟩,⟨Z1351,Z4925,Z1351,Z1351⟩,⟨Z2034,Z5592,Z2034,Z2034⟩⟩,⟨⟨Z161,(R u126 (R u109 Z3139 109) 126),Z6974,Z161⟩,⟨Z883,Z4056,Z883,Z883⟩,⟨Z1522,(R Z5072 u78 78),Z1522,Z1522⟩,⟨(R u43 Z2225 43),(R (R Z5743 u56 56) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z329,Z3382,Z7200,Z329⟩,⟨(R u86 Z1131 86),(R (R Z4456 u56 56) u120 120),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1623,(R Z5186 u78 78),Z1623,Z1623⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3560,(R Z7363 u16 16),(R u1 Z414 1)⟩,⟨Z1198,(R Z4756 u78 78),Z1198,Z1198⟩,⟨Z1875,(R Z5342 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6368,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2934 113),Z6802,(R u65 Z31 65)⟩,⟨(R Z692 u16 16),Z3810,Z7667,(R Z692 u16 16)⟩,⟨(R u92 Z1394 92),(R (R Z4975 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2060,Z5619,Z2060,Z2060⟩⟩,⟨⟨(R Z191 u84 84),(R (R u126 Z3207 126) u128 128),(R Z7054 u16 16),(R Z191 u84 84)⟩,⟨Z958,(R Z4142 u78 78),Z958,Z958⟩,⟨Z1572,(R Z5106 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2244 43),(R (R Z5803 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z349,Z3434,Z7242,Z349⟩,⟨(R u86 Z1147 86),Z4536,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R Z1675 u128 128),(R (R Z5231 u56 56) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2479,Z6202,Z2479,Z2479⟩⟩,⟨⟨Z484,Z3599,Z7402,Z484⟩,⟨Z1235,(R Z4790 u84 84),Z1235,Z1235⟩,⟨(R u45 Z1905 45),(R Z5372 u84 84),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u124 Z2985 124) 126),Z6851,(R u65 Z65 65)⟩,⟨Z758,Z3849,Z7782,Z758⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5001,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R Z2098 u120 120),Z5663,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3263,Z7109,(R u65 Z233 65)⟩,⟨Z996,Z4208,Z996,Z996⟩,⟨Z1588,(R Z5128 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3489,(R Z7299 u16 16),(R Z377 u16 16)⟩,⟨Z1163,(R (R Z4575 u56 56) u120 120),Z1163,Z1163⟩,⟨Z1770,Z5260,Z1770,Z1770⟩,⟨(R u49 Z2503 49),(R Z6258 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3639,Z7455,(R u43 Z521 43)⟩,⟨Z1293,Z4848,Z1293,Z1293⟩,⟨Z1967,Z5509,Z1967,Z1967⟩,⟨(R u49 Z2693 49),Z6578,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u107 Z3044 107),(R Z6901 u16 16),(R u65 Z116 65)⟩,⟨Z822,Z3892,Z822,Z822⟩,⟨Z1497,Z5037,Z1497,Z1497⟩,⟨Z2196,Z5701,Z2196,Z2196⟩⟩,⟨⟨(R u86 Z289 86),Z3327,(R Z7174 u16 16),(R u86 Z289 86)⟩,⟨(R u86 Z1070 86),Z4378,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1607,(R Z5150 u78 78),Z1607,Z1607⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z393,Z3522,(R Z7323 u16 16),Z393⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R u107 Z1827 107),Z5292,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z6302,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3688,Z7517,(R (R Z586 u16 16) u28 28)⟩,⟨Z1326,(R (R Z4894 u56 56) u120 120),Z1326,Z1326⟩,⟨Z1994,Z5541,Z1994,Z1994⟩,⟨(R (R Z2759 u22 22) u62 62),Z6682,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2832,(R Z6773 u16 16),(R u65 Z19 65)⟩,⟨(R u45 Z625 45),Z3759,Z7602,(R u45 Z625 45)⟩,⟨Z1371,(R (R Z4933 u56 56) u120 120),Z1371,Z1371⟩,⟨Z2043,Z5598,Z2043,Z2043⟩⟩,⟨⟨Z165,(R u109 Z3147 109),Z7001,Z165⟩,⟨(R Z906 u22 22),Z4076,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R Z5077 u78 78) u84 84),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u107 Z2230 107),(R (R Z5757 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z333,Z3393,Z7209,Z333⟩,⟨(R u86 Z1135 86),Z4496,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u64 Z1629 64),(R Z5196 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6154,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3569,(R Z7367 u16 16),(R u65 Z437 65)⟩,⟨Z1206,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1206,Z1206⟩,⟨Z1880,(R Z5346 u84 84),Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2956,Z6812,(R u1 Z36 1)⟩,⟨Z696,Z3816,Z7703,Z696⟩,⟨Z1403,Z4982,Z1403,Z1403⟩,⟨(R Z2072 u56 56),Z5632,(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3211,(R Z7062 u16 16),(R u1 Z195 1)⟩,⟨Z979,(R Z4158 u78 78),Z979,Z979⟩,⟨Z1576,(R Z5114 u78 78),Z1576,Z1576⟩,⟨(R u43 Z2251 43),(R (R Z5819 u56 56) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z353,Z3452,Z7261,Z353⟩,⟨Z1151,(R (R Z4540 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5239,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u128 128),Z6222,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z500,Z3606,Z7423,Z500⟩,⟨Z1255,(R Z4798 u84 84),Z1255,Z1255⟩,⟨Z1939,(R Z5376 u84 84),Z1939,Z1939⟩,⟨Z2628,Z6460,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z2990 126),Z6856,(R u65 Z69 65)⟩,⟨Z773,Z3868,Z7788,Z773⟩,⟨Z1468,Z5011,Z1468,Z1468⟩,⟨Z2102,Z5667,Z2102,Z2102⟩⟩,⟨⟨Z247,(R u64 (R (R Z3287 u60 60) u62 62) 64),Z7125,Z247⟩,⟨Z1005,Z4232,Z1005,Z1005⟩,⟨Z1592,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1592,Z1592⟩,⟨(R u45 Z2308 45),(R Z5966 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z381,Z3496,(R Z7305 u16 16),Z381⟩,⟨Z1167,Z4604,Z1167,Z1167⟩,⟨Z1775,Z5267,Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z6266 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3654,Z7459,(R u43 Z531 43)⟩,⟨Z1304,Z4858,Z1304,Z1304⟩,⟨Z1975,Z5516,Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z6586,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 (R u92 Z3087 92) 124),Z6911,(R u65 Z126 65)⟩,⟨(R Z826 u78 78),Z3984,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1506,(R (R Z5047 u56 56) u120 120),Z1506,Z1506⟩,⟨Z2203,Z5710,Z2203,Z2203⟩⟩,⟨⟨Z303,Z3345,(R Z7179 u16 16),Z303⟩,⟨(R u86 Z1077 86),Z4404,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1611,(R Z5156 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z397,Z3540,(R Z7330 u16 16),Z397⟩,⟨Z1186,(R (R Z4696 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1838,(R (R Z5303 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z6316,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3708,Z7533,(R (R Z591 u16 16) u28 28)⟩,⟨Z1332,(R (R Z4905 u78 78) u84 84),Z1332,Z1332⟩,⟨Z2002,Z5546,Z2002,Z2002⟩,⟨(R u126 Z2777 126),Z6722,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2836 u120 120),Z6787,(R u65 Z23 65)⟩,⟨(R u109 Z657 109),Z3763,Z7641,(R u109 Z657 109)⟩,⟨(R Z1383 u28 28),(R Z4944 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2048,(R (R Z5604 u56 56) u120 120),Z2048,Z2048⟩⟩,⟨⟨Z174,(R u126 Z3191 126),Z7005,Z174⟩,⟨(R u86 Z927 86),Z4100,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u86 Z1547 86),(R (R Z5082 u78 78) u84 84),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u107 Z2235 107),Z5768,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z340,Z3399,Z7229,Z340⟩,⟨(R u86 Z1139 86),(R (R Z4500 u56 56) u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u92 Z1652 92),(R Z5203 u84 84),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6172 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z455,Z3577,(R Z7375 u16 16),Z455⟩,⟨(R Z1222 u22 22),Z4772,(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1884,(R Z5352 u84 84),Z1884,Z1884⟩,⟨(R u49 Z2591 49),Z6394,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2971 u62 62),Z6823,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z3821,Z7770,(R Z747 u16 16)⟩,⟨(R u92 Z1442 92),Z4986,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2080,(R (R Z5643 u56 56) u120 120),Z2080,Z2080⟩⟩,⟨⟨(R u1 Z206 1),(R u64 Z3220 64),Z7074,(R u1 Z206 1)⟩,⟨(R Z984 u84 84),(R Z4168 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1580,(R Z5118 u78 78),Z1580,Z1580⟩,⟨(R u107 Z2272 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z359,Z3458,Z7278,Z359⟩,⟨Z1155,Z4560,Z1155,Z1155⟩,⟨Z1743,Z5246,Z1743,Z1743⟩,⟨(R u49 Z2492 49),(R Z6238 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3616,Z7429,(R Z507 u78 78)⟩,⟨Z1276,(R (R Z4822 u56 56) u120 120),Z1276,Z1276⟩,⟨Z1955,(R Z5391 u84 84),Z1955,Z1955⟩,⟨(R (R Z2654 u56 56) u60 60),Z6510,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R u43 Z3019 43),Z6869,Z88⟩,⟨Z808,Z3882,Z808,Z808⟩,⟨Z1483,Z5016,Z1483,Z1483⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5679,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3318,Z7141,(R Z268 u22 22)⟩,⟨Z1042,Z4252,Z1042,Z1042⟩,⟨Z1599,(R Z5140 u78 78),Z1599,Z1599⟩,⟨(R u45 Z2312 45),Z5978,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z385,Z3503,(R Z7311 u16 16),Z385⟩,⟨Z1174,Z4632,Z1174,Z1174⟩,⟨Z1781,Z5271,Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R Z6280 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3672,Z7492,(R u107 Z548 107)⟩,⟨Z1312,Z4863,Z1312,Z1312⟩,⟨Z1982,Z5522,Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z6594,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z139,(R u124 (R u92 Z3098 92) 124),(R Z6923 u16 16),Z139⟩,⟨(R u49 (R u1 Z840 1) 49),Z4010,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1513,(R Z5060 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2212 43),Z5716,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z308,Z3357,(R Z7185 u16 16),Z308⟩,⟨(R u86 Z1123 86),Z4424,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1615,(R Z5164 u78 78),Z1615,Z1615⟩,⟨Z2329,Z6050,Z2329,Z2329⟩⟩,⟨⟨Z401,Z3547,(R Z7337 u16 16),Z401⟩,⟨Z1190,(R (R Z4720 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1856,(R Z5328 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6332,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u92 Z599 92),Z3715,Z7537,(R u92 Z599 92)⟩,⟨(R u92 Z1337 92),(R Z4911 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2015,Z5565,Z2015,Z2015⟩,⟨Z2787,Z6736,Z2787,Z2787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2810 u56 56),Z6755,(R u1 Z5 1)⟩,⟨(R u92 Z608 92),Z3733,Z7555,(R u92 Z608 92)⟩,⟨(R u92 Z1346 92),(R Z4916 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2022,(R (R Z5583 u56 56) u120 120),Z2022,Z2022⟩⟩,⟨⟨Z158,(R u45 Z3125 45),Z6951,Z158⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4036 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,(R Z5067 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2222 43),Z5738,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z324,Z3376,Z7193,Z324⟩,⟨(R u86 Z1128 86),(R (R Z4453 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1620,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1620,Z1620⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z406,Z3555,(R Z7350 u16 16),Z406⟩,⟨Z1195,(R (R Z4752 u78 78) u84 84),Z1195,Z1195⟩,⟨Z1869,(R Z5339 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 Z2898 49),Z6799,(R u65 Z28 65)⟩,⟨(R Z665 u78 78),Z3792,Z7656,(R Z665 u78 78)⟩,⟨(R u92 Z1390 92),Z4970,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2054,Z5611,Z2054,Z2054⟩⟩,⟨⟨(R Z188 u84 84),(R u126 Z3204 126),Z7041,(R Z188 u84 84)⟩,⟨Z953,(R Z4124 u78 78),Z953,Z953⟩,⟨(R u86 Z1556 86),(R Z5103 u78 78),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u107 Z2241 107),(R (R Z5785 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z346,Z3418,Z7235,Z346⟩,⟨(R u86 Z1144 86),Z4520,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u92 Z1662 92),Z5225,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2435,Z6190,Z2435,Z2435⟩⟩,⟨⟨Z475,Z3593,(R Z7393 u16 16),Z475⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z4786 u84 84),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z1889,(R Z5364 u84 84),Z1889,Z1889⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z2979 126),Z6848,(R u65 Z62 65)⟩,⟨Z753,Z3845,Z7776,Z753⟩,⟨(R u92 Z1451 92),Z4994,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2090,Z5658,Z2090,Z2090⟩⟩,⟨⟨(R u65 Z227 65),(R Z3260 u128 128),Z7098,(R u65 Z227 65)⟩,⟨Z992,(R Z4192 u84 84),Z992,Z992⟩,⟨Z1585,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1585,Z1585⟩,⟨(R u107 Z2277 107),(R (R Z5853 u56 56) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z369,Z3465,(R Z7295 u16 16),Z369⟩,⟨Z1160,Z4572,Z1160,Z1160⟩,⟨Z1756,(R (R Z5254 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z6248 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z512,Z3633,Z7442,Z512⟩,⟨Z1286,Z4839,Z1286,Z1286⟩,⟨Z1964,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6572,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u107 Z3037 107),Z6889,(R u1 Z104 1)⟩,⟨Z813,Z3887,Z813,Z813⟩,⟨Z1490,Z5031,Z1490,Z1490⟩,⟨Z2176,Z5693,Z2176,Z2176⟩⟩,⟨⟨Z277,Z3324,Z7149,Z277⟩,⟨(R Z1065 u22 22),(R Z4310 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1604,(R Z5147 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z5996,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z390,Z3517,(R Z7317 u16 16),Z390⟩,⟨Z1179,Z4676,Z1179,Z1179⟩,⟨(R u107 Z1815 107),(R (R Z5281 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6294,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3683,Z7507,(R u107 Z558 107)⟩,⟨Z1317,Z4884,Z1317,Z1317⟩,⟨Z1991,Z5536,Z1991,Z1991⟩,⟨Z2734,Z6618,Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2828,(R Z6767 u16 16),(R u1 Z12 1)⟩,⟨Z613,Z3741,Z7599,Z613⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨Z2035,Z5593,Z2035,Z2035⟩⟩,⟨⟨Z162,(R u126 (R u109 Z3141 109) 126),Z6976,Z162⟩,⟨Z898,(R Z4060 u84 84),Z898,Z898⟩,⟨Z1525,(R (R Z5074 u78 78) u84 84),Z1525,Z1525⟩,⟨(R u107 Z2226 107),Z5746,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z330,Z3385,Z7203,Z330⟩,⟨(R u86 Z1132 86),Z4468,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1624,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1624,Z1624⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6136,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z423 1),Z3561,(R Z7364 u16 16),(R u1 Z423 1)⟩,⟨Z1199,(R Z4757 u78 78),Z1199,Z1199⟩,⟨Z1876,(R Z5343 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6370,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2937 113),Z6806,(R u65 Z32 65)⟩,⟨(R Z693 u16 16),Z3811,Z7673,(R Z693 u16 16)⟩,⟨(R u92 Z1395 92),Z4979,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2062,(R (R Z5621 u56 56) u120 120),Z2062,Z2062⟩⟩,⟨⟨(R Z192 u84 84),(R (R u126 Z3208 126) u128 128),(R Z7056 u16 16),(R Z192 u84 84)⟩,⟨Z959,(R Z4144 u78 78),Z959,Z959⟩,⟨Z1573,(R Z5108 u78 78),Z1573,Z1573⟩,⟨(R u43 Z2246 43),(R (R Z5807 u56 56) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z350,Z3436,Z7246,Z350⟩,⟨Z1148,(R (R Z4537 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5235,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),Z6206,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z485,Z3601,Z7405,Z485⟩,⟨(R u86 Z1241 86),(R Z4792 u84 84),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u109 Z1918 109),(R Z5373 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z2986 124),Z6852,(R u65 Z66 65)⟩,⟨Z764,Z3854,Z7783,Z764⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5002,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R Z2099 u120 120),Z5664,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R u64 Z3274 64),Z7110,(R u65 Z237 65)⟩,⟨Z999,Z4214,Z999,Z999⟩,⟨Z1589,(R Z5129 u78 78),Z1589,Z1589⟩,⟨(R u45 Z2300 45),Z5895,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3491,(R Z7301 u16 16),(R Z378 u16 16)⟩,⟨Z1164,(R (R Z4576 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1771,Z5262,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6260 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3641,Z7456,(R u43 Z522 43)⟩,⟨Z1299,Z4849,Z1299,Z1299⟩,⟨Z1969,Z5510,Z1969,Z1969⟩,⟨(R u49 Z2694 49),Z6580,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u107 Z3045 107),Z6902,(R u65 Z117 65)⟩,⟨Z823,Z3976,Z823,Z823⟩,⟨Z1498,(R (R Z5038 u56 56) u120 120),Z1498,Z1498⟩,⟨Z2199,(R (R Z5704 u56 56) u120 120),Z2199,Z2199⟩⟩,⟨⟨(R u86 Z292 86),Z3328,(R Z7175 u16 16),(R u86 Z292 86)⟩,⟨(R u86 Z1071 86),Z4380,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1608,(R Z5151 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2322 109),Z6007,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z394,Z3524,(R Z7324 u16 16),Z394⟩,⟨Z1183,(R (R Z4693 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u107 Z1828 107),(R (R Z5294 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6304,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3690,Z7519,(R Z587 u16 16)⟩,⟨Z1327,Z4897,Z1327,Z1327⟩,⟨Z1995,Z5543,Z1995,Z1995⟩,⟨(R u126 Z2768 126),Z6713,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2833,Z6779,(R u65 Z20 65)⟩,⟨(R u45 Z627 45),Z3760,Z7609,(R u45 Z627 45)⟩,⟨Z1377,Z4936,Z1377,Z1377⟩,⟨Z2044,Z5600,Z2044,Z2044⟩⟩,⟨⟨Z166,(R u109 Z3150 109),Z7002,Z166⟩,⟨Z907,Z4080,Z907,Z907⟩,⟨(R (R Z1543 u22 22) u62 62),(R (R Z5078 u78 78) u84 84),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u107 Z2232 107),Z5760,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z334,Z3394,Z7213,Z334⟩,⟨(R u86 Z1136 86),(R (R Z4497 u56 56) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u64 Z1634 64),(R Z5197 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6158,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3572,(R Z7368 u16 16),(R u65 Z440 65)⟩,⟨Z1207,(R Z4767 u78 78),Z1207,Z1207⟩,⟨Z1881,(R Z5347 u84 84),Z1881,Z1881⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2966,Z6815,(R u1 Z38 1)⟩,⟨(R Z697 u16 16),Z3817,Z7712,(R Z697 u16 16)⟩,⟨Z1404,Z4983,Z1404,Z1404⟩,⟨Z2076,(R (R Z5634 u56 56) u120 120),Z2076,Z2076⟩⟩,⟨⟨(R u1 Z200 1),(R u64 Z3213 64),(R Z7064 u16 16),(R u1 Z200 1)⟩,⟨Z980,(R Z4160 u78 78),Z980,Z980⟩,⟨Z1577,(R Z5115 u78 78),Z1577,Z1577⟩,⟨(R u107 Z2269 107),(R (R Z5824 u56 56) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z354,Z3454,Z7262,Z354⟩,⟨Z1152,Z4549,Z1152,Z1152⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5241,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u128 128),Z6226,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z501,Z3613,Z7425,Z501⟩,⟨Z1257,Z4815,Z1257,Z1257⟩,⟨Z1943,(R Z5377 u84 84),Z1943,Z1943⟩,⟨(R (R Z2650 u56 56) u60 60),Z6476,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2991 126),Z6857,(R u65 Z70 65)⟩,⟨Z774,Z3875,Z7791,Z774⟩,⟨Z1470,Z5012,Z1470,Z1470⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5668 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z249,(R u64 (R (R Z3289 u56 56) u60 60) 64),Z7137,Z249⟩,⟨Z1008,Z4236,Z1008,Z1008⟩,⟨Z1594,(R Z5137 u78 78),Z1594,Z1594⟩,⟨(R u45 Z2309 45),Z5970,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z382,Z3498,(R Z7307 u16 16),Z382⟩,⟨Z1168,(R (R Z4608 u56 56) u120 120),Z1168,Z1168⟩,⟨Z1778,Z5268,Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z6270 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3656,Z7474,(R u107 Z542 107)⟩,⟨Z1305,Z4859,Z1305,Z1305⟩,⟨Z1976,(R (R Z5517 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3092 124),(R Z6917 u16 16),(R u65 Z127 65)⟩,⟨(R Z827 u78 78),Z4000,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1507,Z5050,Z1507,Z1507⟩,⟨Z2204,Z5711,Z2204,Z2204⟩⟩,⟨⟨Z304,Z3352,(R Z7180 u16 16),Z304⟩,⟨Z1083,(R (R Z4406 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1612,(R Z5158 u78 78),Z1612,Z1612⟩,⟨(R u109 Z2326 109),Z6018,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z398,Z3543,(R Z7332 u16 16),Z398⟩,⟨Z1187,Z4706,Z1187,Z1187⟩,⟨Z1849,Z5306,Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z6318,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3710,Z7534,(R u92 Z594 92)⟩,⟨(R u92 Z1334 92),(R Z4907 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2006,(R (R Z5547 u56 56) u120 120),Z2006,Z2006⟩,⟨(R u126 (R u86 Z2778 86) 126),Z6725,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2837 u120 120),Z6788,(R u65 Z24 65)⟩,⟨(R u109 Z659 109),Z3764,Z7652,(R u109 Z659 109)⟩,⟨(R Z1385 u28 28),(R Z4947 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2049,Z5607,Z2049,Z2049⟩⟩,⟨⟨Z176,(R u126 Z3193 126),Z7006,Z176⟩,⟨(R u86 Z928 86),Z4104,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u126 Z1549 126),(R (R Z5083 u78 78) u84 84),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2236 107),(R (R Z5770 u56 56) u120 120),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z341,Z3403,Z7230,Z341⟩,⟨(R u86 Z1140 86),Z4510,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1654,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6174,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z459,Z3578,(R Z7377 u16 16),Z459⟩,⟨(R (R Z1223 u22 22) u56 56),Z4773,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z1885,(R Z5353 u84 84),Z1885,Z1885⟩,⟨Z2600,Z6402,Z2600,Z2600⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2972 u60 60) u62 62),Z6824,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z3823,Z7771,(R Z748 u16 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z4987 u56 56) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2082,Z5646,Z2082,Z2082⟩⟩,⟨⟨(R u1 Z213 1),Z3237,Z7083,(R u1 Z213 1)⟩,⟨(R Z985 u84 84),(R Z4172 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1581,(R Z5119 u78 78),Z1581,Z1581⟩,⟨(R u107 Z2273 107),(R (R Z5839 u56 56) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z360,Z3460,Z7280,Z360⟩,⟨Z1156,Z4562,Z1156,Z1156⟩,⟨Z1746,Z5247,Z1746,Z1746⟩,⟨(R u49 Z2493 49),(R Z6240 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3618,Z7430,(R Z508 u78 78)⟩,⟨Z1278,Z4828,Z1278,Z1278⟩,⟨Z1956,(R Z5392 u84 84),Z1956,Z1956⟩,⟨(R u124 Z2662 124),Z6514,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 (R u107 Z3028 107) 124),Z6870,(R u1 Z89 1)⟩,⟨Z809,Z3883,Z809,Z809⟩,⟨Z1484,(R (R Z5017 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5682,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3319,Z7142,(R Z270 u22 22)⟩,⟨Z1056,(R Z4258 u84 84),Z1056,Z1056⟩,⟨Z1600,(R Z5141 u78 78),Z1600,Z1600⟩,⟨(R u109 Z2313 109),Z5984,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z386,Z3505,(R Z7312 u16 16),Z386⟩,⟨Z1175,(R (R Z4634 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1782,Z5272,Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R Z6281 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3674,Z7501,(R u107 Z551 107)⟩,⟨Z1313,(R (R Z4864 u56 56) u120 120),Z1313,Z1313⟩,⟨Z1985,Z5527,Z1985,Z1985⟩,⟨(R u113 Z2720 113),Z6596,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z141,(R (R u124 Z3099 124) u128 128),(R Z6926 u16 16),Z141⟩,⟨(R u49 (R u1 Z846 1) 49),Z4012,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,(R Z5061 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2213 43),(R (R Z5721 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z309,Z3359,(R Z7186 u16 16),Z309⟩,⟨(R u86 Z1124 86),Z4432,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1616,(R Z5166 u78 78),Z1616,Z1616⟩,⟨(R u45 Z2330 45),Z6066,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z402,Z3548,(R Z7340 u16 16),Z402⟩,⟨Z1191,(R Z4735 u84 84),Z1191,Z1191⟩,⟨Z1859,(R Z5330 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6334,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z602,Z3716,Z7539,Z602⟩,⟨Z1341,(R Z4912 u78 78),Z1341,Z1341⟩,⟨Z2017,(R (R Z5568 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2803,Z6739,Z2803,Z2803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2811 u56 56),Z6756,(R u1 Z7 1)⟩,⟨Z609,Z3735,Z7569,Z609⟩,⟨(R u92 Z1347 92),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2028,Z5587,Z2028,Z2028⟩⟩,⟨⟨Z159,(R u126 (R u109 Z3134 109) 126),Z6971,Z159⟩,⟨(R u113 (R u65 Z875 65) 113),Z4048,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,(R Z5068 u78 78),Z1519,Z1519⟩,⟨(R u43 Z2223 43),(R (R Z5739 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z326,Z3378,Z7194,Z326⟩,⟨(R u86 Z1129 86),(R (R Z4454 u56 56) u120 120),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1621,(R Z5182 u78 78),Z1621,Z1621⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3557,(R Z7351 u16 16),(R u1 Z408 1)⟩,⟨Z1196,(R Z4754 u78 78),Z1196,Z1196⟩,⟨Z1870,(R Z5340 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 Z2902 49),Z6800,(R u65 Z29 65)⟩,⟨Z688,Z3799,Z7657,Z688⟩,⟨(R u92 Z1391 92),Z4971,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2056,Z5612,Z2056,Z2056⟩⟩,⟨⟨Z189,(R (R u126 Z3205 126) u128 128),Z7042,Z189⟩,⟨Z954,(R (R Z4128 u78 78) u84 84),Z954,Z954⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z5104 u78 78),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨Z2242,(R (R Z5792 u56 56) u120 120),Z2242,Z2242⟩⟩,⟨⟨Z347,Z3432,Z7236,Z347⟩,⟨(R u86 Z1145 86),Z4524,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u92 Z1663 92),Z5227,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R Z2457 u16 16),Z6198,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z478,Z3595,Z7399,Z478⟩,⟨(R u86 Z1229 86),(R Z4788 u84 84),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z1890,(R Z5368 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2612 113),Z6426,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u124 Z2983 124) 126),Z6849,(R u65 Z63 65)⟩,⟨Z755,Z3847,Z7777,Z755⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4997,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2093,(R (R Z5659 u56 56) u120 120),Z2093,Z2093⟩⟩,⟨⟨(R u65 Z231 65),(R Z3261 u128 128),Z7099,(R u65 Z231 65)⟩,⟨Z993,Z4204,Z993,Z993⟩,⟨Z1586,(R Z5126 u78 78),Z1586,Z1586⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5856,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z372,Z3467,(R Z7296 u16 16),Z372⟩,⟨Z1161,(R (R Z4573 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1768,Z5257,Z1768,Z1768⟩,⟨(R u49 Z2500 49),(R Z6250 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3635,Z7453,(R u43 Z516 43)⟩,⟨Z1287,Z4844,Z1287,Z1287⟩,⟨Z1965,(R Z5411 u84 84),Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z6574,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨Z113,(R u107 Z3041 107),Z6892,Z113⟩,⟨Z820,Z3889,Z820,Z820⟩,⟨Z1492,(R (R Z5032 u56 56) u120 120),Z1492,Z1492⟩,⟨Z2177,(R (R Z5694 u56 56) u120 120),Z2177,Z2177⟩⟩,⟨⟨(R u86 Z285 86),Z3325,Z7160,(R u86 Z285 86)⟩,⟨(R Z1067 u22 22),Z4372,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1605,(R Z5148 u78 78),Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z391,Z3519,(R Z7318 u16 16),Z391⟩,⟨Z1180,(R (R Z4678 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u107 Z1818 107),(R (R Z5288 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z6296,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z559,Z3684,Z7509,Z559⟩,⟨Z1324,(R (R Z4885 u56 56) u120 120),Z1324,Z1324⟩,⟨Z1992,Z5537,Z1992,Z1992⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),Z6622,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2830,(R Z6768 u16 16),(R u1 Z16 1)⟩,⟨Z618,Z3756,Z7600,Z618⟩,⟨Z1358,Z4929,Z1358,Z1358⟩,⟨Z2038,(R (R Z5594 u56 56) u120 120),Z2038,Z2038⟩⟩,⟨⟨Z163,(R u109 Z3143 109),Z6979,Z163⟩,⟨(R Z904 u22 22),Z4068,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1531,(R (R Z5075 u78 78) u84 84),Z1531,Z1531⟩,⟨(R u107 Z2228 107),(R (R Z5749 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z331,Z3388,Z7204,Z331⟩,⟨(R u86 Z1133 86),Z4470,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1625,(R Z5194 u84 84),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z6138,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z429,Z3563,(R Z7365 u16 16),Z429⟩,⟨Z1200,(R Z4759 u78 78),Z1200,Z1200⟩,⟨Z1877,(R Z5344 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6374,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2942,Z6809,(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z3813,Z7676,(R Z694 u16 16)⟩,⟨Z1397,Z4980,Z1397,Z1397⟩,⟨Z2064,Z5626,Z2064,Z2064⟩⟩,⟨⟨(R Z193 u84 84),(R u126 Z3209 126),(R Z7057 u16 16),(R Z193 u84 84)⟩,⟨Z960,(R Z4148 u78 78),Z960,Z960⟩,⟨Z1574,(R Z5110 u78 78),Z1574,Z1574⟩,⟨(R u43 Z2247 43),Z5810,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z351,Z3439,Z7257,Z351⟩,⟨Z1149,(R (R Z4538 u56 56) u120 120),Z1149,Z1149⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5236,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2483,Z6214,Z2483,Z2483⟩⟩,⟨⟨Z489,Z3602,Z7406,Z489⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4794 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z1924 109),(R Z5374 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z2988 124),Z6853,(R u65 Z67 65)⟩,⟨Z767,Z3861,Z7784,Z767⟩,⟨Z1466,Z5007,Z1466,Z1466⟩,⟨(R Z2100 u120 120),Z5665,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 (R (R (R Z3285 u56 56) u60 60) u62 62) 64),Z7112,(R u65 Z239 65)⟩,⟨Z1001,Z4216,Z1001,Z1001⟩,⟨Z1590,(R Z5131 u78 78),Z1590,Z1590⟩,⟨(R u45 Z2301 45),Z5958,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3493,(R Z7303 u16 16),(R Z379 u16 16)⟩,⟨Z1165,Z4588,Z1165,Z1165⟩,⟨Z1772,Z5263,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6262 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3652,Z7457,(R u43 Z528 43)⟩,⟨Z1301,Z4854,Z1301,Z1301⟩,⟨Z1970,Z5511,Z1970,Z1970⟩,⟨(R u49 Z2700 49),Z6582,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3080 124),Z6905,(R u65 Z118 65)⟩,⟨(R Z824 u78 78),(R Z3979 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1503,Z5042,Z1503,Z1503⟩,⟨Z2201,Z5708,Z2201,Z2201⟩⟩,⟨⟨(R Z295 u78 78),Z3337,(R Z7176 u16 16),(R Z295 u78 78)⟩,⟨(R u86 Z1072 86),Z4384,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1609,(R Z5152 u78 78),Z1609,Z1609⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z395,Z3525,(R Z7328 u16 16),Z395⟩,⟨Z1184,(R (R Z4694 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1833,Z5298,Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z6306,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3691,Z7531,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1328 u28 28),(R (R Z4900 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1996,Z5544,Z1996,Z1996⟩,⟨(R u126 (R u86 Z2769 86) 126),(R Z6715 u16 16),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2834 u120 120),Z6781,(R u65 Z21 65)⟩,⟨(R u45 Z628 45),Z3761,Z7638,(R u45 Z628 45)⟩,⟨(R Z1381 u28 28),(R Z4939 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2046,Z5602,Z2046,Z2046⟩⟩,⟨⟨Z167,(R u109 Z3151 109),Z7003,Z167⟩,⟨(R Z908 u22 22),Z4084,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1544 u22 22) u62 62),(R (R Z5080 u78 78) u84 84),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,⟨(R u107 Z2233 107),Z5761,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z335,Z3395,Z7216,Z335⟩,⟨(R u86 Z1137 86),(R (R Z4498 u56 56) u120 120),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u64 Z1640 64),(R Z5200 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6162,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3574,(R Z7373 u16 16),(R u65 Z446 65)⟩,⟨Z1209,(R Z4768 u84 84),Z1209,Z1209⟩,⟨Z1882,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1882,Z1882⟩,⟨(R u49 Z2586 49),Z6386,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2968 u60 60) u62 62),Z6820,(R u1 Z39 1)⟩,⟨Z724,Z3818,Z7721,Z724⟩,⟨Z1412,Z4984,Z1412,Z1412⟩,⟨Z2077,Z5638,Z2077,Z2077⟩⟩,⟨⟨(R u1 Z201 1),(R u64 Z3215 64),(R Z7065 u16 16),(R u1 Z201 1)⟩,⟨Z981,(R Z4162 u78 78),Z981,Z981⟩,⟨Z1578,(R Z5116 u78 78),Z1578,Z1578⟩,⟨(R u107 Z2270 107),(R (R Z5828 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z356,Z3455,Z7263,Z356⟩,⟨Z1153,Z4552,Z1153,Z1153⟩,⟨Z1731,Z5242,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z6234 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z505,Z3614,Z7427,Z505⟩,⟨Z1260,Z4816,Z1260,Z1260⟩,⟨Z1947,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1947,Z1947⟩,⟨(R Z2651 u56 56),Z6498,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2999,Z6860,(R u65 Z71 65)⟩,⟨Z775,Z3880,Z7835,Z775⟩,⟨Z1471,Z5013,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5671,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z258,(R u64 (R (R (R Z3290 u56 56) u60 60) u62 62) 64),Z7139,Z258⟩,⟨(R Z1011 u28 28),(R (R Z4238 u56 56) u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1596,(R Z5138 u78 78),Z1596,Z1596⟩,⟨(R u45 Z2310 45),Z5972,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z383,Z3500,(R Z7308 u16 16),Z383⟩,⟨Z1170,Z4626,Z1170,Z1170⟩,⟨Z1779,Z5269,Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z6274 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3660,Z7477,(R u107 Z545 107)⟩,⟨Z1306,Z4860,Z1306,Z1306⟩,⟨Z1979,Z5520,Z1979,Z1979⟩,⟨(R u113 Z2714 113),Z6590,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 (R u92 Z3093 92) 124),(R Z6918 u16 16),(R u65 Z128 65)⟩,⟨Z828,Z4004,Z828,Z828⟩,⟨Z1509,(R (R Z5053 u56 56) u120 120),Z1509,Z1509⟩,⟨Z2205,Z5712,Z2205,Z2205⟩⟩,⟨⟨Z306,Z3353,(R Z7182 u16 16),Z306⟩,⟨Z1094,(R (R Z4408 u56 56) u120 120),Z1094,Z1094⟩,⟨Z1613,(R Z5159 u78 78),Z1613,Z1613⟩,⟨(R u109 Z2327 109),Z6022,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z399,Z3545,(R Z7334 u16 16),Z399⟩,⟨Z1188,Z4708,Z1188,Z1188⟩,⟨Z1850,(R (R Z5309 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6322,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z596,Z3712,Z7535,Z596⟩,⟨(R u92 Z1335 92),(R Z4908 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2008,Z5561,Z2008,Z2008⟩,⟨(R u86 Z2779 86),(R Z6732 u16 16),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2838 u120 120),Z6794,(R u65 Z25 65)⟩,⟨(R u109 Z660 109),Z3765,Z7653,(R u109 Z660 109)⟩,⟨(R u92 Z1387 92),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩⟩,⟨⟨Z178,(R u126 Z3201 126),Z7007,Z178⟩,⟨(R Z933 u84 84),(R (R Z4106 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u86 Z1550 86),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u107 Z2238 107),Z5774,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z343,Z3412,Z7232,Z343⟩,⟨(R u86 Z1141 86),Z4512,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u92 Z1656 92),(R Z5207 u84 84),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6178,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z460,Z3579,(R Z7383 u16 16),Z460⟩,⟨(R (R Z1224 u22 22) u56 56),Z4774,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1886,(R Z5358 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u124 Z2973 124) 126),Z6826,(R u1 Z43 1)⟩,⟨(R Z749 u16 16),Z3825,Z7772,(R Z749 u16 16)⟩,⟨(R u92 Z1445 92),Z4990,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2084,(R (R Z5649 u56 56) u120 120),Z2084,Z2084⟩⟩,⟨⟨(R u65 Z221 65),Z3252,Z7086,(R u65 Z221 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1582,(R Z5120 u78 78),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5842,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z363,Z3462,Z7281,Z363⟩,⟨Z1157,Z4568,Z1157,Z1157⟩,⟨Z1749,Z5248,Z1749,Z1749⟩,⟨(R u49 Z2495 49),(R Z6242 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z509,Z3619,Z7432,Z509⟩,⟨Z1279,(R (R Z4834 u56 56) u120 120),Z1279,Z1279⟩,⟨Z1959,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1959,Z1959⟩,⟨(R u124 Z2668 124),Z6522,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 (R u107 Z3031 107) 124),Z6871,(R u1 Z91 1)⟩,⟨Z810,Z3884,Z810,Z810⟩,⟨Z1487,Z5022,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5683 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3320,Z7143,(R Z272 u22 22)⟩,⟨Z1057,(R Z4264 u84 84),Z1057,Z1057⟩,⟨Z1601,(R Z5142 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2314 109),Z5986,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z387,Z3506,(R Z7313 u16 16),Z387⟩,⟨Z1176,(R (R Z4636 u56 56) u120 120),Z1176,Z1176⟩,⟨Z1784,(R (R Z5273 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6282 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3675,Z7503,(R u107 Z554 107)⟩,⟨Z1314,Z4867,Z1314,Z1314⟩,⟨Z1986,(R (R Z5528 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2725 113),Z6602,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨Z146,Z3105,Z6937,Z146⟩,⟨(R u49 (R u1 Z849 1) 49),Z4020,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,(R Z5064 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2214 43),(R (R Z5728 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z310,Z3372,Z7188,Z310⟩,⟨(R u86 Z1125 86),Z4440,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1617,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1617,Z1617⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z403,Z3550,(R Z7341 u16 16),Z403⟩,⟨Z1192,(R (R Z4747 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1862,(R Z5332 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6338,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3719,Z7542,(R u92 Z603 92)⟩,⟨Z1342,(R Z4913 u78 78),Z1342,Z1342⟩,⟨Z2018,Z5572,Z2018,Z2018⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40235 ok40235)
