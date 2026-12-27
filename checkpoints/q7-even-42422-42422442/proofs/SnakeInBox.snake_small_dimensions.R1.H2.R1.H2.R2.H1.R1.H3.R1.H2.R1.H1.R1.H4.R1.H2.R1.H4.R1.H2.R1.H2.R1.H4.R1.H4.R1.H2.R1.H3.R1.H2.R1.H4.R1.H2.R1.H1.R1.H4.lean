import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s11354 : Store4 := (node (node (node (node (node (lf 90119) (lf 7822338331541218279556) (lf 3293449) (lf 116009886015530)) (node (lf 44531361882121) (lf 1744981) (lf 3219847) (lf 765699907515662356)) (node (lf 1400995) (lf 942183) (lf 927820696397660176) (lf 1400995)) (node (lf 1450152) (lf 15906668748) (lf 116553870213164) (lf 1450152))) (node (node (lf 2483134469) (lf 128106595131529) (lf 3522847) (lf 1062965521945559082)) (node (lf 14295441557) (lf 2023635) (lf 107212987432990) (lf 1044936279357980728)) (node (lf 31338833158153) (lf 7852564549) (lf 900803493190172696) (lf 31338833158153)) (node (lf 2007189) (lf 7852679219) (lf 8322023470) (lf 2007189))) (node (node (lf 13355835527) (lf 100949364644900102929432590) (lf 3195205) (lf 8707745983091911983112)) (node (lf 10330573028832560988168) (lf 15101272217) (lf 136352529055808) (lf 8560081977201117233194)) (node (lf 8560118009301034107016) (lf 15638257831) (lf 86869740470302) (lf 8560118009301034107016)) (node (lf 16711622839) (lf 8121032761) (lf 113258019799098) (lf 16711622839))) (node (node (lf 1006739467) (lf 5436416017) (lf 3473751) (lf 828752495148040204)) (node (lf 86441664369572064459407374) (lf 15101305037) (lf 79169132527632) (lf 86441664369572064459407374)) (node (lf 61026184060967) (lf 16846266603) (lf 92367298592808) (lf 61026184060967)) (node (lf 35738356146207) (lf 16779165886) (lf 1117009263874179136) (lf 35738356146207)))) (node (node (node (lf 1106053) (lf 5302198343) (lf 3457297) (lf 950352989393338382)) (node (lf 10035389090457605734408) (lf 9003002018649834406084) (lf 3383707) (lf 1062939682751217700)) (node (lf 1368103) (lf 1925351) (lf 711652308303462424) (lf 1368103)) (node (lf 11289920813158002606098) (lf 16040911055) (lf 109959484866604) (lf 11289920813158002606098))) (node (node (lf 10000343173) (lf 5302231115) (lf 3309861) (lf 1062965523690389572)) (node (lf 3691192343) (lf 1777753) (lf 13086703662) (lf 6494019616045590200356)) (node (lf 97318121824421) (lf 16443580645) (lf 1116976278525181976) (lf 97318121824421)) (node (lf 9076626847213796245654) (lf 13724936101522781798484) (lf 136347764326446) (lf 9076626847213796245654))) (node (node (lf 40133852274697) (lf 1712209) (lf 3408201) (lf 91270202834956)) (node (lf 7969822190145161560200) (lf 614427) (lf 109964250021960) (lf 8781713125362212110384)) (node (lf 128654337392778) (lf 15503777959) (lf 918821190502973470) (lf 128654337392778)) (node (lf 16711622825) (lf 1121531563521802424) (lf 927851479636181056) (lf 16711622825))) (node (node (lf 42334217707533) (lf 114912858316945) (lf 3375457) (lf 792726996127137804)) (node (lf 855771350710796430) (lf 1810637) (lf 9150404794865009737744) (lf 855771350710796430)) (node (lf 26941189365801) (lf 16040943787) (lf 92367298756648) (lf 26941189365801)) (node (lf 12819284126) (lf 1024097) (lf 136347764326464) (lf 12819284126)))) (node (node (node (lf 1597575) (lf 57729796874309) (lf 3293461) (lf 950352990869733412)) (node (lf 114909770817673) (lf 680007) (lf 89619862355984) (lf 828755800662409258)) (node (lf 1035927981128999074) (lf 1597603) (lf 7822176175558769311768) (lf 1035927981128999074)) (node (lf 1466533) (lf 909393) (lf 1117009263874179116) (lf 1466533))) (node (node (lf 13221666949) (lf 100344827939109294114947140) (lf 3162419) (lf 792721504474628104)) (node (lf 10671546515) (lf 5973385241) (lf 123158389325882) (lf 8707691955289546227748)) (node (lf 128104984289447) (lf 15906676933) (lf 927825094444171288) (lf 128104984289447)) (node (lf 35737953558569) (lf 16712114389) (lf 109955995140154) (lf 35737953558569))) (node (node (lf 79791760605864921497911300) (lf 44535523123217) (lf 3391821) (lf 101165807632396)) (node (lf 1319067) (lf 2056403) (lf 136352529088632) (lf 1319067)) (node (lf 59926672416811) (lf 108807751456828358694338600) (lf 86869740617758) (lf 59926672416811)) (node (lf 11585104751532957909034) (lf 2056315) (lf 954875276826345536) (lf 11585104751532957909034))) (node (node (lf 43433863553039) (lf 123709085556881) (lf 3285391) (lf 1071953475719790604)) (node (lf 10805780625) (lf 12986944728738600517712) (lf 918813493921579024) (lf 10805780625)) (node (lf 3288703017) (lf 8389501005) (lf 1008898683830009896) (lf 3288703017)) (node (lf 1614019) (lf 794689) (lf 1117002667073142856) (lf 1614019)))) (node (node (node (lf 872488965) (lf 99135754527527676485877768) (lf 3359007) (lf 950360687853895722)) (node (lf 1243039678052057092) (lf 1777863) (lf 107212584779800) (lf 1098971778305130538)) (node (lf 31338833174565) (lf 7047258181) (lf 1116976278525018136) (lf 31338833174565)) (node (lf 1515669) (lf 893009) (lf 112155286831150) (lf 1515669))) (node (node (lf 2617368583) (lf 990906280989769924) (lf 3375425) (lf 6789194527430081380360)) (node (lf 1253401) (lf 15101272277) (lf 112163272884288) (lf 7010555472807673069606)) (node (lf 128104447385737) (lf 7047274535) (lf 86865713922078) (lf 128104447385737)) (node (lf 35737953443865) (lf 16577880247) (lf 136347495432250) (lf 35737953443865))) (node (node (lf 110512261177481) (lf 44535388905489) (lf 3457359) (lf 129753110380556)) (node (lf 10551960965571011592206) (lf 6241820749) (lf 7526983229984559317008) (lf 10551960965571011592206)) (node (lf 26941055082509) (lf 136904835899561) (lf 927828392979054622) (lf 26941055082509)) (node (lf 35738356244527) (lf 8389566573) (lf 1008919572671742016) (lf 35738356244527))) (node (node (lf 711647915559436422) (lf 1745107) (lf 3277173) (lf 7010510423617259749390)) (node (lf 319523) (lf 123709823844512) (lf 1116971880478670864) (lf 319523)) (node (lf 35737416572945) (lf 130307833233612) (lf 4295442476) (lf 35737416572945)) (node (lf 97926681079912863791333380) (lf 3293443) (lf 1008919574550937678) (lf 97926681079912863791333380))))) (node (node (node (node (lf 155655) (lf 8412634141899923931268) (lf 3375377) (lf 950352988990685192)) (node (lf 44533509398541) (lf 64327135043605) (lf 3375485) (lf 1044923084413141012)) (node (lf 1466531) (lf 1892581) (lf 954842294161932304) (lf 1466531)) (node (lf 1450128) (lf 1957999) (lf 123151745286188) (lf 1450128))) (node (node (lf 4630618117) (lf 128107132035209) (lf 3178789) (lf 1071972721200316458)) (node (lf 1220741) (lf 1728663) (lf 107212987924510) (lf 1062950677867495480)) (node (lf 57727112224777) (lf 7852564517) (lf 918817891968090136) (lf 57727112224777)) (node (lf 1499191) (lf 9224480056519836713138) (lf 112158508154926) (lf 1499191))) (node (node (lf 11208417415) (lf 131405532684431) (lf 3260741) (lf 792711602964119564)) (node (lf 6789122479188201341064) (lf 16711885001) (lf 10939760704) (lf 8707655929791062081578)) (node (lf 32438747504683) (lf 16040911047) (lf 7527091324072197799966) (lf 32438747504683)) (node (lf 136901614297257) (lf 136905641238713) (lf 123153624596538) (lf 136901614297257))) (node (node (lf 11476787339) (lf 6510223377) (lf 3359067) (lf 1062939679260966924)) (node (lf 105014166282383) (lf 1843421) (lf 79173159059472) (lf 105014166282383)) (node (lf 61026049777679) (lf 15906726059) (lf 900812289283194920) (lf 61026049777679)) (node (lf 34638576148511) (lf 16510730430) (lf 116556554731584) (lf 34638576148511)))) (node (node (node (lf 1138821) (lf 13893181639) (lf 3522833) (lf 950352989795991572)) (node (lf 97317584773263) (lf 8117540287063797563540) (lf 107212047859728) (lf 765703206855852070)) (node (lf 30239724216359) (lf 1892547) (lf 7526983234382605828120) (lf 30239724216359)) (node (lf 16308953267) (lf 131407344877774) (lf 1008918473160097836) (lf 16308953267))) (node (node (lf 11074084997) (lf 13893214411) (lf 3162407) (lf 87970057125896)) (node (lf 3691241495) (lf 6510288981) (lf 107214597996598) (lf 6789167521225479897124)) (node (lf 92919941079177) (lf 15638241477) (lf 83571205734424) (lf 92919941079177)) (node (lf 9076653869361651826838) (lf 13724936103172250566740) (lf 1008906378532094006) (lf 9076653869361651826838))) (node (node (lf 40134926016521) (lf 44535523156041) (lf 3424585) (lf 93469226123276)) (node (lf 3959676955) (lf 1007643) (lf 113262784905294) (lf 3959676955)) (node (lf 128654337392778) (lf 1908841) (lf 927828389891932190) (lf 128654337392778)) (node (lf 16711622809) (lf 9187586568371679461560) (lf 1008916274136809536) (lf 16711622809))) (node (node (lf 1171471) (lf 123709085573321) (lf 3440993) (lf 828755793682972684)) (node (lf 10805829785) (lf 794719) (lf 79169132642320) (lf 10805829785)) (node (lf 35737416622121) (lf 16846250155) (lf 900812292772921384) (lf 35737416622121)) (node (lf 4362543153) (lf 1024065) (lf 918844283468480584) (lf 4362543153)))) (node (node (node (lf 1597579) (lf 57729259970569) (lf 3375385) (lf 950352991003951142)) (node (lf 114910844559497) (lf 581655) (lf 107212048400400) (lf 882798996190953514)) (node (lf 1035920284480454790) (lf 8929278100447367282850) (lf 756688308603781144) (lf 1035920284480454790)) (node (lf 2007219) (lf 909361) (lf 116556554731564) (lf 2007219))) (node (node (lf 13221798021) (lf 100344827885064449117683724) (lf 3178809) (lf 882793497022201864)) (node (lf 10671546503) (lf 6510288921) (lf 136352529055802) (lf 6494019617145101828134)) (node (lf 101716705222821) (lf 16443547845) (lf 9150539907251877609496) (lf 101716705222821)) (node (lf 35737953558553) (lf 8121147447) (lf 112155286831162) (lf 35737953558553))) (node (node (lf 79791760605869319544422404) (lf 6510223439) (lf 3539277) (lf 107762877497356)) (node (lf 1319061) (lf 2056347) (lf 684626312492679184) (lf 1319061)) (node (lf 24741897609229) (lf 136904835915977) (lf 900806795214782494) (lf 24741897609229)) (node (lf 11585104751532957843482) (lf 8389615675) (lf 1008918473160097856) (lf 11585104751532957843482))) (node (node (lf 43433863667727) (lf 123709085524113) (lf 3375473) (lf 1062950674377408524)) (node (lf 15100813465) (lf 123709622460577) (lf 927820693310537744) (lf 15100813465)) (node (lf 35737416605713) (lf 8389500973) (lf 8321876012) (lf 35737416605713)) (node (lf 1630403) (lf 3162371) (lf 954875279510765644) (lf 1630403)))) (node (node (node (lf 1409359877) (lf 99135754527527676485861384) (lf 3408159) (lf 950367284923760682)) (node (lf 1243039678253408260) (lf 2023641) (lf 89620399226904) (lf 828759099197292592)) (node (lf 22542605918217) (lf 7047258149) (lf 83571205570584) (lf 22542605918217)) (node (lf 2007225) (lf 860241) (lf 113254932676654) (lf 2007225))) (node (node (lf 9597689991) (lf 1062970472298815690) (lf 3440961) (lf 8560081958509419560968)) (node (lf 31337759301653) (lf 16711885013) (lf 113262784528448) (lf 8707655927592038826022)) (node (lf 128105521225897) (lf 7986798631) (lf 918821190502809630) (lf 128105521225897)) (node (lf 11511308765289750265880) (lf 2023607) (lf 8322023482) (lf 11511308765289750265880))) (node (node (lf 7379382255801213173892) (lf 6510223437) (lf 3539279) (lf 134151156957196)) (node (lf 10551960982613777399830) (lf 8389369941) (lf 711647914283483152) (lf 10551960982613777399830)) (node (lf 59926672416805) (lf 136904835670185) (lf 1008893186271871006) (lf 59926672416805)) (node (lf 35738356244511) (lf 14020088513050675347548) (lf 1117005965339246656) (lf 35738356244511))) (node (node (lf 927828394254614662) (lf 1728707) (lf 3309941) (lf 8707655914397899292686)) (node (lf 417827) (lf 123709823778976) (lf 79173159223312) (lf 417827)) (node (lf 4362477609) (lf 15906717924) (lf 109955995140140) (lf 4362477609)) (node (lf 97926681115941660810297348) (lf 3318163) (lf 1117005965608026190) (lf 97926681115941660810297348))))) (node (node (node (node (lf 155659) (lf 8412670170696942895236) (lf 3408145) (lf 950356287525617672)) (node (lf 10035389090457605750796) (lf 102762974726248130400632900) (lf 3391869) (lf 1062937482922655764)) (node (lf 10773348921001831055364) (lf 1925349) (lf 1008885489690476560) (lf 10773348921001831055364)) (node (lf 11879645328) (lf 7449731119) (lf 136347495432236) (lf 11879645328))) (node (node (lf 4630683653) (lf 8560262142083443769480) (lf 3195173) (lf 1098994318964588586)) (node (lf 1745045) (lf 2023575) (lf 107213658472488) (lf 1099005863165591656)) (node (lf 31339370061833) (lf 6778560549) (lf 927825091357048856) (lf 31339370061833)) (node (lf 31339772796967) (lf 2007157) (lf 113258019799086) (lf 31339772796967))) (node (node (lf 1122313) (lf 1071971074416656582) (lf 3293509) (lf 87970862497804)) (node (lf 7969822190145161576596) (lf 16711884953) (lf 13087244352) (lf 8707691958588081111082)) (node (lf 11476942986) (lf 16040911015) (lf 918821190502924318) (lf 11476942986)) (node (lf 136901614297241) (lf 1121531563521933528) (lf 136347764326458) (lf 136901614297241))) (node (node (lf 11476885643) (lf 114912858317001) (lf 3391835) (lf 792724797103849484)) (node (lf 720663361889681550) (lf 14832804045) (lf 79169132544016) (lf 720663361889681550)) (node (lf 91276186993368266130636814) (lf 16846282987) (lf 918826688061112360) (lf 91276186993368266130636814)) (node (lf 34638576082975) (lf 1024121) (lf 1117015860944044096) (lf 34638576082975)))) (node (node (node (lf 1138823) (lf 8486430125394151096454) (lf 3178773) (lf 950356288330924052)) (node (lf 114910844559503) (lf 9003002018649834406036) (lf 89619861864464) (lf 792727003643379754)) (node (lf 88859811120682653817520134) (lf 1925315) (lf 711652312329994264) (lf 88859811120682653817520134)) (node (lf 1089971177395601554) (lf 909421) (lf 112158508154924) (lf 1089971177395601554))) (node (node (lf 13221568645) (lf 44535388872717) (lf 3457327) (lf 1062924286097981448)) (node (lf 10671562903) (lf 5973385289) (lf 13086752826) (lf 8707628904894762926116)) (node (lf 128104447402149) (lf 15638241445) (lf 900803496679899160) (lf 128104447402149)) (node (lf 9076653868811560468630) (lf 16712114419) (lf 100063880151094) (lf 9076653868811560468630))) (node (node (lf 40134926082057) (lf 44535523155985) (lf 3457353) (lf 96767761055756)) (node (lf 1302683) (lf 104576584825608356753915930) (lf 123156242071648) (lf 1302683)) (node (lf 26941055131685) (lf 8121032777) (lf 1008893184392560670) (lf 26941055131685)) (node (lf 136901614182553) (lf 1121531562716496056) (lf 1117002666804314176) (lf 136901614182553))) (node (node (lf 25840603766799) (lf 123709085573265) (lf 3211625) (lf 1062942977795899404)) (node (lf 10805829777) (lf 778319) (lf 79173159174160) (lf 10805829777)) (node (lf 3288719377) (lf 15772246187) (lf 918826691282436136) (lf 3288719377)) (node (lf 1441187619047669808) (lf 991329) (lf 927851482723237960) (lf 1441187619047669808)))) (node (node (node (lf 1597587) (lf 99135754527527676485877828) (lf 3424537) (lf 950356289807319082)) (node (lf 3422724115) (lf 103367511432038938879508502) (lf 107212584730648) (lf 1044928582776586282)) (node (lf 1035927981061849222) (lf 7315726437) (lf 83567179038744) (lf 1035927981061849222)) (node (lf 16443138213) (lf 893033) (lf 123153624596524) (lf 16443138213))) (node (node (lf 1006706695) (lf 100344827939109294114897932) (lf 3359035) (lf 1062937482117349384)) (node (lf 12282224791) (lf 8120901705) (lf 109962102112320) (lf 7010528451209908797478)) (node (lf 97318121808009) (lf 16443547813) (lf 1008889887736987672) (lf 97318121808009)) (node (lf 31339772715033) (lf 2040055) (lf 113254932676666) (lf 31339772715033))) (node (node (lf 92919001391241) (lf 5436465169) (lf 3359055) (lf 114359947362316)) (node (lf 1810593) (lf 1126020867216195738) (lf 684626316519211024) (lf 1810593)) (node (lf 59926403964965) (lf 136904835915945) (lf 9150503881753393463326) (lf 59926403964965)) (node (lf 1564735) (lf 2056435) (lf 1117004865827602496) (lf 1564735))) (node (node (lf 87420906365067) (lf 1728595) (lf 3457393) (lf 1062963868517138444)) (node (lf 15100813457) (lf 123709823844560) (lf 954842291477413904) (lf 15100813457)) (node (lf 4362477613) (lf 7315497005) (lf 100059853537324) (lf 4362477613)) (node (lf 1613893) (lf 3187075) (lf 1008918475039309900) (lf 1613893)))) (node (node (node (lf 2483101701) (lf 128107132035269) (lf 3440927) (lf 950373881993625642)) (node (lf 1220755) (lf 1777815) (lf 107212585271320) (lf 1062946279820984368)) (node (lf 31338833174537) (lf 7315693637) (lf 83567179153432) (lf 31338833174537)) (node (lf 1351829) (lf 860209) (lf 123151745286190) (lf 1351829))) (node (node (lf 11208302727) (lf 100948774286038799349235726) (lf 3547567) (lf 8707655911099364409352)) (node (lf 31337759285257) (lf 15101272265) (lf 123156241842240) (lf 6789194546121779052586)) (node (lf 128105521160329) (lf 6912794663) (lf 86869740453918) (lf 128105521160329)) (node (lf 12416639145) (lf 2039929) (lf 109959484866618) (lf 12416639145))) (node (node (lf 7379454317793767399558) (lf 5436448785) (lf 3375445) (lf 765702099425329164)) (node (lf 10551960982613777399822) (lf 8389369933) (lf 756683906530738192) (lf 10551960982613777399822)) (node (lf 59926672416781) (lf 1049465172316979368) (lf 1116979577328959518) (lf 59926672416781)) (node (lf 35738356211759) (lf 16779231470) (lf 113258019799104) (lf 35738356211759))) (node (node (lf 9346855575561) (lf 1990867) (lf 3449251) (lf 7010564466812788293646)) (node (lf 1351843) (lf 123709555343520) (lf 900799098633388048) (lf 1351843)) (node (lf 3288670225) (lf 130307833233612) (lf 112155286831148) (lf 3288670225)) (node (lf 97926681115943859833552900) (lf 3178761) (lf 1117009264142909524) (lf 97926681115943859833552900))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412670172895966150788) (lf 3440913) (lf 116009885581324)) (node (lf 10035389090457605750792) (lf 134704470204565) (lf 3416479) (lf 765702107344224292)) (node (lf 1026913085091496068) (lf 1876163) (lf 1116971880747565072) (lf 1026913085091496068)) (node (lf 1466419) (lf 16040943823) (lf 8322023468) (lf 1466419))) (node (node (lf 4630814725) (lf 1663051) (lf 3260709) (lf 950360688256548912)) (node (lf 2080579607) (lf 1108004269683425430) (lf 107213659013160) (lf 6494001601647080685604)) (node (lf 57728185999369) (lf 15906709733) (lf 1008889885857677336) (lf 57728185999369)) (node (lf 9076653869361651925142) (lf 13724918087124272316500) (lf 123153624596526) (lf 9076653869361651925142))) (node (node (lf 22541666230281) (lf 936862535504150670) (lf 3375433) (lf 90170691190796)) (node (lf 7969822186296669536392) (lf 761931) (lf 109962102538312) (lf 8707746001783609655338)) (node (lf 15704875170) (lf 16577781927) (lf 900806791725056030) (lf 15704875170)) (node (lf 12416524441) (lf 1121531563521933496) (lf 918844280247222336) (lf 12416524441))) (node (node (lf 13624500363) (lf 123709085573325) (lf 3318163) (lf 1062940778772611084)) (node (lf 855771900802187414) (lf 1810645) (lf 79173159075856) (lf 855771900802187414)) (node (lf 91277957943850287122169870) (lf 16040943819) (lf 1008898681950699560) (lf 91277957943850287122169870)) (node (lf 12819292319) (lf 8389599297) (lf 123153624596544) (lf 12819292319)))) (node (node (node (lf 1335431) (lf 1646665) (lf 3277077) (lf 116009886548010)) (node (lf 97317584773257) (lf 9002984002601856041108) (lf 107212047908880) (lf 801734202898137130)) (node (lf 819747502366670982) (lf 1990851) (lf 756688304577249304) (lf 819747502366670982)) (node (lf 1515699) (lf 909417) (lf 113258019799084) (lf 1515699))) (node (node (lf 11074183301) (lf 59928551661581) (lf 3522863) (lf 765699906710355976)) (node (lf 12282175639) (lf 8120901717) (lf 109964249595962) (lf 8707655926492527198244)) (node (lf 97318121824393) (lf 16443613413) (lf 918817895189413912) (lf 97318121824393)) (node (lf 1515577) (lf 16712114405) (lf 1008906380411404342) (lf 1515577))) (node (node (lf 79790579942186610048679940) (lf 5436465225) (lf 3375437) (lf 97867272699916)) (node (lf 10671579275) (lf 2056413) (lf 123158389555296) (lf 10671579275)) (node (lf 26941055131661) (lf 7047028777) (lf 1116979577060065310) (lf 26941055131661)) (node (lf 11584834533905444192282) (lf 1121530463204868280) (lf 109959484866624) (lf 11584834533905444192282))) (node (node (lf 43432789811215) (lf 123709085556937) (lf 3309929) (lf 1062946276330831884)) (node (lf 15100813471) (lf 778271) (lf 900799095143661584) (lf 15100813471)) (node (lf 35737416605737) (lf 1941613) (lf 9150539916047970631720) (lf 35737416605737)) (node (lf 565315) (lf 991297) (lf 1008916276016054344) (lf 565315)))) (node (node (node (lf 7158066364012550996100) (lf 99135164195684672269221896) (lf 3473689) (lf 950357389318963242)) (node (lf 10182981044251920580612) (lf 1777875) (lf 89620398735384) (lf 1062942981286101034)) (node (lf 1384489) (lf 7852597349) (lf 900803493190008856) (lf 1384489)) (node (lf 1515685) (lf 7315726385) (lf 136347764326444) (lf 1515685))) (node (node (lf 2617319431) (lf 130306155323589) (lf 3391803) (lf 6494019600652427411464)) (node (lf 6715326495144419672198) (lf 5973286937) (lf 109964249595968) (lf 6789194543922755797030)) (node (lf 128104984289445) (lf 15369543845) (lf 1116976278794076184) (lf 128104984289445)) (node (lf 66524279136281) (lf 16712130743) (lf 123151745286202) (lf 66524279136281))) (node (node (lf 110511187435657) (lf 5436448841) (lf 3440975) (lf 127554087092236)) (node (lf 120957017735316) (lf 6510321749) (lf 711647910256951312) (lf 120957017735316)) (node (lf 59926403964941) (lf 136904835899593) (lf 918821193724297246) (lf 59926403964941)) (node (lf 35738356244535) (lf 2056427) (lf 112158508154944) (lf 35738356244535))) (node (node (lf 87420906365063) (lf 696403) (lf 3482023) (lf 1071986461069115404)) (node (lf 303139) (lf 1013430876934635680) (lf 1008885487811166224) (lf 303139)) (node (lf 3288702993) (lf 68726792233005) (lf 100063880069164) (lf 3288702993)) (node (lf 46734412161093) (lf 3285391) (lf 1117004866096398412) (lf 46734412161093)))) (node (node (node (lf 4630585349) (lf 114912455598217) (lf 3473695) (lf 1044951123436044330)) (node (lf 1253525) (lf 1728711) (lf 107212987383838) (lf 1044932980823097394)) (node (lf 57728185999399) (lf 7315693605) (lf 83571205685272) (lf 57728185999399)) (node (lf 2007205) (lf 13577299093589848621104) (lf 136347495432238) (lf 2007205))) (node (node (lf 11208351879) (lf 100949364644900102929465358) (lf 3178821) (lf 8781442887394336833544)) (node (lf 48932092846101) (lf 16711950553) (lf 123158389325888) (lf 7010555475006696325162)) (node (lf 8560118009301034123428) (lf 16040927463) (lf 86865713938462) (lf 8560118009301034123428)) (node (lf 12416639129) (lf 66528306077753) (lf 112158508154938) (lf 12416639129))) (node (node (lf 7379454317793767399556) (lf 6510223433) (lf 3391829) (lf 792723697592205324)) (node (lf 10551960982613777367054) (lf 15101305045) (lf 756683910557270032) (lf 10551960982613777367054)) (node (lf 59926403915789) (lf 16040960235) (lf 92363272060968) (lf 59926403915789)) (node (lf 35738356211743) (lf 16779231422) (lf 1008922871206674496) (lf 35738356211743))) (node (node (lf 26939175837705) (lf 1728659) (lf 3187075) (lf 7010591488410552565774)) (node (lf 1368227) (lf 827459) (lf 918813497142902800) (lf 1368227)) (node (lf 4362477585) (lf 15906717900) (lf 113254932676652) (lf 4362477585)) (node (lf 8412670172896167502018) (lf 3211529) (lf 1117015861212676192) (lf 8412670172896167502018))))))
set_option maxRecDepth 524288 in
private def p11354 : Prog := (q (q (ReplayFast.packedGroup 6 0x1216242841a80b7002c02d4487808e021a240c16d010d11fe204824088fb012c043447b85ae071223bc35905350cfe19f86f088eb079406e42c980de0b2411f447186b60f32233c35b0abd0b0603780d8836b011c0da40c18b06030416086db018203cc2c1434987ba0f7c1c181d506920902166c3d305990d2622d842101b9091636b845506920362105c6d701b9030e105824480af03c402b80c288c708a416643f9840a0cc411d405580aa030a1fac3b507b90ee61ac8312840f0cdc1034349852608f20ffc1e3019607fa164c2c901b10b9e15c8348851f1bcc1fa41f585860b9a060c5870182119a0d3c20900de069c1fa40c181821b7c2c141a7889608620bec2bd05f104f605a83bb03ce069a060c58708ce160c07783b90b0e118c2c18539018215fc133857d060a0dc416e83b507f215f428a857b056e07d4270804908c60bcc124817d050207dc147834b06b211940f883a50c8204f41e440c18a2a029c1dc857b056e07d4270804908c6160c1798249041201bc1fa83b508961bcc10c856101810ee62c3846702fa0d6c231858305e60ed41dc440988b2107a1dcc1c907990a3e20483cc83170ee40c5828e88d70a543688218805300a402d44638b0e118c233c3e50b09119610d845f88be0a121fac41d08ae0fd2231c58308830b8c2204461805a0802228c32f06f5110615f82f483eb11040fa444d842a112411844418b0610d615f80b185c61ba200bc0b1002d1096199818c88330e14120441785c60bea20ac2c90479103e1b2838a881307240be42df85be0ae417a4401869a086a1fcc0a50b010d2616f82f8836b06d41a443f7805200b414543f585da11aa1bec35f06f90d8e159847a820304041b14189863a0fda06ec2ef01b903ee07d818883f307bc0fc41fb83de07ea0fec1ef03f908f6176823c850b09dc14240e185de038206cc2ef01b1037e17780de84830bb4120423f85da08fa082c0f702090fce24084408787120421243a388ee1022175c48705d50e362438450859b1224166435d891210d2194c46708010bde238840e85e311fc1f942cd88c60b32175c46505990a562308294821b0ce407cc0f9021907fe05580db85de036a0e2c2eb05e1033e0e280ce81ff00941fa403f81fe00fa0f8c1f103fd08160f88204851f09f41d1410781fa041a08ac0ff022905160808144822703fc089411181fe0442087c0ff021d0a2e13c828a840709e4147420183e208020c6c1f10405051e0808146829304040a4410382060632146c2bd05ed04c607f813080cf04040334289857a1b320bec58302fa07d62c283e50b0d05f628a82e3057e0be40778539014e157c37484e1008e0bd40c2817d083215ec02e834f0c7607d40d781b50aea0edc1e4832906ba0c2419f837b0c7e0e3431e41f58abe0b8c15f86e909c205f428a8047030a0bd417c80ef0a72029c20c805d0c0a15ec1a7863b056e09241468475082a105c1e1847d08ee101c2268087043601bc0fa857f0512099c1fc441985de0924135857f00de021c2018489083203640658578851b03bc14680c085cf0ed41e6428d814e14e2052c2bb05ce09e4052828c8b07160c1f485868dff0ba406b446b81b20b2411e428d87620a321a4c0a905660bac060846b0691017e0f3805e8dfb10dc20d42f785c209bc17b46fb874a0a6a224c44908a118e617780a701b5112e23e844a8863079c218444788aa111a28bc455080510f61da83c887f315f40fb8580800f001c23383f8881710f420544558912115223ac55f00ba18e4023804b0a2d10ee379843a885f11dc23a442d887a10ba051c4770859027604e80a3002d1be611582d48d9702d40f386ca886f121c21b46f785820be222cc47708b11bd602480c0882309e42084421887a1082235c46b0de711f420a447b85d6032c17884690912029c0f2847a8dc31b8420c46f187ae0f5418942e584f20b9414646ef84f20a32376c2e904d208ac11c46dd81561b72375c32706f5017e05a805e8dd303d417c46e7814e1b7202fc0ed0d95017602e800900bd1b96193835c8ac30d2c0d783cc8abf15841f5855e8dc70eb41d78312818b0b1406246e1891211a223dc41901b5033e162847a80ef02cc03b4075819e01d407246df85c61b3a242c48709091b7617781db0196036a36dc2e305f1117e22f8449890e112223dc0af018911e60378086888b10642448438887f0ed4219c3b105760f221a4c2b305e10d1e1a48347054d10c61dd83de8857064c14d436386c6051a098c341026200fa071c0e303d1104616f828c87f70b0c1ad83ca87ef07bc11781fc879f119c22243c783de0a0c0fd429b878e0a6c1e743f387e6001a1fac1ef06420a0c0fe43a788fe10c21b6c3a901320d0e1b6847a840f07c41034243888611c423c41b7812a0e8407d843f08860fd41fb8431081e11e40c483a7036e025a01fc03f0225083623f842a808307cc0208243068608321c0c43108fe10ca1bfc1f100660cdc102436d87f61042045c08b0305052e07e8033066e041a033c36d00ce052a182c37f060a0e0236cc4030daf122420c46d587ca173a369c06705a909b607a826d05f51b4623b844c80ef01dc1b346cf857e0be2123c2670456091a1b3c0cd01c90d961b3836505a91b3613782e105e9032606084190912104a061c0c9053a030a365c0cd01cd) (q (ReplayFast.packedGroup 6 0x115404981890c5604e4350819f0d4a06740c88683032a1a7a012c02f02ae115402980250127065c3234053833a191a012c02f02ae1914017815708aa191c0178157033e196c01781570ca20a0c0c8802500a60844109820f063a00bc0ab836f0c5619543278135012606dc02e81fd01720ddc17741958506009418e81b703fa0ddc1b64053805e06240ab819d033e065c322865b00a619420c4c455026700bc0ab864680a70efc0128373048500be01781f90d2500ce01283c6805f11543438337005e18bc09c8313006500be029802f0d21014e22a81970d0d00be22a8687029600bc3458129025a00ce34683970d2900be22a86870296045c017820f006e00cc340801b017a014c1fe809703221a3a04bc095044100ce22a819d0d0d00be22a8687031218bc1b7802f022e04dc09481330d2a1a2c34881f90d2606740198699077e1a0405e81910d1e02541a8403380660cdc102828103a20654340868f003602f404a8097044210320fcc36f08aa1a1c01781370d2a062418a862f0426007c0ce819f0d021a6421d83c6805f062431784550d0e052c349831d003e07e434a832d020e192c017819f045e1a0434c843b01fd07e622a8687033a062431784550d0e052c349801f063a1a0432581f902961a4c21dc19f0d320a0c0c881970d1e06dc348436f86de10ea0c4c36f0876115434381390d2a0c541898335066e1a64349864b032206740cb818888ab05540af864a86a306940dd41898d021a3c3488283004606dc0c4431380560c4a059c3510166014a21dc45508750db6141802506d9115622a815d02ae1a3222ac697029e1a7221dc64d0cb2054432543fb887607b20e1c2c3076e070c23840298052035a180c20904a209020f5c2d107e907861da83fa83a707840e940fb83da111437340eb80920f240f58086815b03ac05640c9814e06e406440058dfa1132000c0050002069407d830101f10fb61b8839e847f0fb411f427b84f603040b8817709b9114e0ab86a8839f0c0c0e7424586460912212c57307f30fac060438187de0302158c14709c20f72064c047056203242be42cd85a20f7a12cc25903ee0fe20ddc1bb070210920fdc01b062e084c14181fb059a0d42221c44309e911361e9817a88870fac28143e385c60f8a1fbc2e3057e0f8e07782f8815b02b4062c09f039603121e2c2bf076a0f12145c3f705150eae1da83e284870c8412143a18656081210ec21d03e1090e14183c704860eaa1b6c3a1012a0db2177c64505de193a04bc095012d10961d080fa88430c6c0824221834a088220cc1190209105616980e887930adc37a43a981da0d9a1a1c0cd01d10bbe04a82830742025c1a183a88283025c17781fc807b050409f803d0229088610683a704420c0407d436b81ea0b9a162c2c50791051e1b581468823098423d41f980320c54117821303f10d5e1f485a086a70fa42d642c986ae0d4c378417982f211f206ec06f0dae115406e81d507c60e0c164440187720f321fcc2ad08c90fce0bb8086868f0fc42f1429387d214aa11fc3e90bd1037e1298073070a08fc06f41b584c606d206ec4550dae01bc06f80dd05261052184c1f708010bbe17b8442859b0fcc23642c985920a4c120426581960b32061c22b04ca030a0b3c14302cd08fe20f86d708b211a411f42cd80da11d20e8c03103a10a2e14584250ddd015604f8054842f0824125821684d30d3411482cc830f093c1048073030d073e184837a830f07941c2847e82cb082420c40a38836107c21b80a3039e05940c381090351091600e810484730fe411c423b845609a411d420b841610e2042c22900de0214122840285d7108422942bd857a0d1a166c209089907fe24281fe85230dc41ba84e2851f0ae4208408984b20222126c209051d0366177822900de093416680d905220bac20d434784d60bd2163c6d30289081e01982068087043c0888043068d08d61ba817700d219ba119c233058e08d228ac685017a18d222fc0a7058110261dd83e2838f0bbc0e3433383ca15f20e9c06d01b905ee0a181d280f305ec0bf84de801700240058078859b08a403780d9081208f213dc17b02ea157a0f9c1f304f60a9a10ac45f0429071e06582cc80ab071c02a426d85c609b20e8c33303a11206170851480c7018c0a24341857e10f20c4c023031103ce079834080ef03b403b447b809212021bec30d061e0c4418583070595033e04f80ce862704d408342cb86260b2c1bcc3e907e213121b0c2c504f607cc1db80af054d036e23d80da835702d40d542cb862612fc1f584ce850f0df41bc836107b907461438204839f074416581ce87730d541dc434185c61bda089c34102520cb408380090225052618481488aff0d04088457d819618e209cc32d027200ac083457b88520ca40274579868a04422bac03d0225158601e810e865f01f401a804e85cb15a41f48566844300dc07c40a183820ec40504203868a00fa0c6c221065600b410240a1858a0284172818d04050c9e193832f078914e61ac83ca831b0edc05783cb018e00b41958221031911ee155847a8a2b099c17a448982861222270c369028d12260b486a8847f08fc16381c488df050c35f40b3865211ba00bc0b3002d0bf6170848884e70af413982fc88d70bb4104846a891309c417d447f88fe038223dc6e108f5) (ReplayFast.packedGroup 6 0x69427440078002184400380190c3e180c0008611035e067430580bd052e0a8c06380030c2a09e414f82a1033e18941e583bf0a660a0c30d8519040e0dfc1128607046e057431040198c06000430881af033a182c05e82970546031c0018615024a09e43038019025a14440cf86250506052c30d40198c2600dc00c80030c2a01fc09280bd009e0ff40018615024a00043088191012e185a001c0010c22067c00086110c4a067400086110006001e0cb86188007000c301860b00360004308827905460a5c0d780bd018e001c08b8129026e184c30f803706720c5c1df81fb0c360dfc10780b2800f000c30180bd0002184413c814b0c360a0c288811d024e184c089861e80070004308819d0c16000c30c80010c2204d413c82a1052e0c4c09c814b06060cd430f861b0c4a0f2c14183bf0ade047c2ba8612800700040cb86108003000430c82d105420f740018183030204ec30f8395034e1882000c0030c0e008400386030242000430f842108520ca403e860b017a06ec304808b0c1d000600386030242181c01080030002184c0988609006a018400e81bb017a020200ec0f707fa0ffc1e18105048a0bfc31282f10326068430b80950c15001e00180010c2604bc307808f0309000e30a860702b200ba000c11904f20544214832900020c94191831b0c36189430f818d0c0e180c010803700620144027820f017a074430540018c0e0544016861b004e10a421382f708460e9c106814f023203dc00e860f008a07bc1e7860104fa09d413f80d30c1600040c981030c4a068c07f8283045a026c04c80bb017e000c07c810d067a0cec14a86d1043200ca000c109035e0a8415181a90c2e000404a80070072038c304409184f203fc141822d0886024430e401d803a180a016c60704f200b400e8603031a087c230861f046e0e54310401d806e00c400e80818c1601f6069860e806301f403f86090c1e022c30a402d8c0e008408c861d02b600b401886030c1600dc040801c82b7187430384290652056c1cd861e82b709e40c683a10c06083c01b81cc82a30544192831f0636186c310861f060a045411b8623072218720a8c4190042181a0a7c2a10599046e30680bd0c09007608d801d017a15ec20c414d829a05640ae814f0d5905360a88663029a19b20a8c15102b619720efc5cf03ee178a0e6c08100a102de12b80b683770064197416385b206ea0b0c3bb056104561af86ea80670c8401940b7855e0c2203dc0cb04ca00160f2800480f30a8c16a4015802a056c0af86650ce2058c3214015802a1aec36481630cf500560ac866702c219da009c01300f20fbc2564013840201e424f801300f212b2009c20b03fa01e40f9801306c2125415f80150162122a00ac3b700de09540bf80dd0806021c0238049094a070c257401380f212ac00980790951004e008830b022a004c100807b03be07f410582bf00f207cc187801500e6040c0f4867d0cf20694085867f094a073405b420b86f201e4258420580d219d2100c37903fa01e41fb84b083fb01e425941f9828605a608581690d6505f6171817c80f307e403c83eb07de13420bdc1d902f5061e065818683f301e426083e5098903ae0f38431016a105206cc0cb08bd01e61be80f300f203641fb84a081b301e40f980d901d5071e12580b881b31314065849907a60b7406c8435091d036605380d881d7032c03c81f3038e01bc25c8499014e0954160841f08b20e8c14480ea838f12e415f82e1038e123a075c4b7041201241208393010d01e603c83eb01d6127205bc3b5016d071e13882f481d703cc1be40b985ba09dc0fb82ad038e113c22e823107b20a1203cc07907ee0df203cc3eb061a0c3c188830b060e0b2c25186e7083e0e8c20e86f303e602e415f84410162092424983b500de03ac05b84c90386129c03c848681d7029c03780ea83e712ec1f584ca83d70b4415341dd8cc219ac0aa86728127029c04941a7860a0d7c1bd830306621bb41c54195832a035a0a0c20903ee08a410b844704790156078805480a7012415a80a7034e0f040a0402f805e014a0c4c1e70811050603780a704c209341e440e1814e01b40c480e081270adc02481a6805f030401782bf07c6024c1f5853c8127024c0178341057e0ed41e6834b074a03040798441016207ac240826b03ba0fac28d84e30b1201240a083b10b2507ae01780f3057e02c4220824901260ed41e683eb0a36138c2c780a702fe01bc06e84030826021c075804708ce16220eec3eb0b1906ee15681f70496082410a41898db2104205bc011002a02dc0f94071809208240388251010e145c120416b87f60f22074c3b507560cfc1ef409380a6024c01782bf03120fe41f182bf0086157c0c08425018215dc0ee810b02d607a435c4041808203a2021c57903d6010a017c02f01810656018820083130704029414185b20962099c20b03d9024e0e48053870203041f58596805f0fac1f88594804b0d7c228401f88aa00bc0ab8647003e00bc0ab8653004a00bc0ab81510c9a0cdc0c8814b022e067c0ce8157062604dc094862b0ca2195c32d86450c9e19240d283bf017a02540dd4025805e055c22a8092803f00bc0ab8455012611540998025003e0c740178157033a194432280bd033e064432d864f05060bbc04a837702810096012802f02ae))) (q (q (ReplayFast.packedGroup 6 0x3cc1f7803709b61244249850709aa13b40888441052205d40ed86e70696092420f86d7085e10e41cf81ed070606e41fa807d09bd00de0038305030608d2008c55d0b8a14dc2f880110dcd00a601485b8806b138407f4033800e00cc17186cf006d00ce07a8033000e00d4079803b09e20fac27f403b800e00ec02080c10b6601ec2cc404187d600ee00385d70b7e14bc06581db01c2168a01ac033000e03cc077850b0aae152426c853b0a8a05cc01d854307ce155415f81c1068205840c18073033e008a019c007008202540198111006a03cc220804b008e0fac2784047857e01642e3852301820d6c11180730176159413d8185008e18f202cc3eb0097175c27f85eb0b7e14bc1ad809d0ad901060038037806e0f941f585d4806f17dc1f785d6806b001c077854907d6155a008c6d90021003e2e78049005e0c1405d806902ee18b4008828b080a101c2f1838d0896003a014c229038d006e07783e3053a0d9c01b82e3011a0c1407e802a80130b8c07780cd00120654319401180920222007c2b703ee08cc1ca821a800f03cc0648007001e134c00882bf07c6135c053828909de110413384f309d6061c2724011800e03dc007c007001e0fac26a400f801e001c15f844104ce0f8c14483eb09b613f42768501014e061c273400f800e0fac005c3ef0a0d001e0058007001e1104133852504920a2429082bf07c614241da80dd080601bc28e80cb00c20f5c1ea84970932044406083b900960192007c0070052002e0bf80070512003c22082bf0492099c1f18013076a0fac24d852d0a62143403780dd080605e4289851f0196076c030800b0265003e00383ef0121002e1ea83d7035e1002003c01b001e001c005844104ce004402c85dd01360302008c44104ce152c038853e8017001c00d800f001600d41f2854f00b2176a003c01b001e0a242a385cf07ca173400585c9076a110412480dd08e60afc25b84b5022203042d8834b02ee0dcc008839f01660e0c00380c68037021c02483e3053a033407780e703aa039403582bf05720aa401b82670492003c020801b02da03641f285db0b7208241c2824108b610b40b380c081b317a42ee85e30b5a0d3413b80a9076611aa043c3e3057e003c14486d50b99003e00780d90882099c1f5808707d6044c02c85c10196076c07085a4822715640388540810f05fc1da844104ce092414485530bda01bc06e8403010e0114023856b0512131c1da82e1057e0be406980d10882099c00981110392001c2de83550682032c0ed86e300fe04cc1b28183023504461da82bf078a066c1e640d9801e03641f783eb0016157402c85fa81b30a2406c400f82fe0a241f180ef001e0afc06c8049030618c206cc3ef07d617c204dc5b500f6166a01ac5e90bba00d42a84095813610fa038c16d070a01c2005c4810532091c13382df05c208ac144800b047100ee0d980a903ae05aa014c52907ca14aa00bc5e30b9e177404a85d68023036436c8110801f0b8c077828d001100361f78536801303340048011005100260668029001a0024007803b002d044612a847881fb03f4011410d84ba0dd4102405b82120e2407c400d801a016a071c3d707aa0b2a06bc2e507d60fc42b8408381c6035c04185e481af0fbc06b410982120fac1f884cc821312f41f484c2820f044408783030012041a082c10f022200340a44103828e0f7207fc14707c103e61c382ca81ef13e41f284fa81c70fc411f40d787ca179a00bc01706cd00f609f83450079032607a82fc818f0d5403f40bf8b5616740858566817b174c2ef81f70b95012e025850e80fb0f5403e4075817a01d42fa40bd86e60dc42c540bb86e60dd42eb40b38166137402684ee816701240238562811702d40f383bb0115023e0ec846e8117023c0454007875e001a04ec1db0191026e0cc819b051d02661db81c10795025e1db81c108650256156824b0281024e1768462810311140b78080809f093c027409187d614da047c18f0359022e1dd81e70355020e1f585fe810306c40f6407f8de20fd203ec3d70771010636581e7016a0eec13782f308620624169804103d501d61ba802e80e70ed41938286804f0f4c013406584c20fca02cc261056e0124037805901250186037820904a20d2202cc38f04c20824180845708b6112c2058219073a021a029c14707e901461d282c4809f01cc0b2403987d20d1a01bc2e301de0bea019c0330ba100d6128805280670fac2f9402180421b140ee81530d6100c612b81f70465007e00f869680470534011402d828a018c03280e48047008c016815f08a500b632f81550cd100ae07680cd00ee01d404e80d6804f11341b9835d09060f6a011c14d0d5e1b0c0a9866e804307740ab815f0d55007600f86590d2e054c344401b80360fbc1f285a08037167c1f585a880330fc41ab4007839214e2001c32b043900060008611000e04e40008611032e00043088007033e189400c80030c36181c011861f063218640ce81910c16185c14181b70122183a00cc6070c1e034c30580030c36008c30f83190002184413c82a1052e067c0cb81910c4a18641e5861705060efc0db80ff00d21642001c279000218441bf8007043e187419b861f0056000c30a82a105460a5c3038083020e067c0cb81910256016431283cb0c32185c0d48613077e) (ReplayFast.packedGroup 6 0x156c0ed802f02ea16bc005857100aa060c0f485a7028600d435f400b8002002400a80030b86001c0028535015a156c0ed800d005d001600a80030012000401781750b86001c002855b03b6032c373800b01f6106c20f8571036610dc22c800f0b5e070c2d385ef02f6013c1e885f90026016c1fa4005802a000c0048001005e05d42e1800503ce017c05a81830686169c031808e800b00540018009000200bc0ba85c30b5e06cc2d38143002215c40c0810b000a041c2b0857f020a122431b81230d81001635b86b3032e13840024011802a000c0048001005e170c2d785a7028606cc0668175000e072400881830d7a189c0a3869b01aa0b1a008c007039200540018009000200bc2e185af0b4e050c0d984cf099a03b434881010d46004403a401587d60002007c1c9075e11da006c0810db9002e0ed816f037203ea004c3f100010016080806300190006000800f0006001400480af002a17942f380c5018203c400540158002002405781bf000a003c1f485e90b76154405085e305560b5c04f80c5002a03c40e284fb08d21b5c13285a080130014000800f0006005c2f285e70b5615340e583b50011005e0028001047e072c04f80a507d216b42dd85510bc602ac06581e301b60056131825f09f6015c2e74009814a03042db85df05b607fc1e983730011001600080ad0009002602883da800b003c001823f0bc9000600080030012005c2f385270b6e00542ce854d000a030200bc01705260acc00080090182006400380a503020fa42b485510b42178c0b880a70196050c0f280df01b6177412f825b04c6173c2eb84fb0732030c0d381610d85006600381c103ce02d4045805f027a0d0c0c2819100c6008c0e7803e802b022c0c4820301d500260008003000e00242d5801b0a9a03042db81e303d2167405f801500320eaa00dc003001216dc00080030012159c2f385ab000e03041b98171003a061400f82c30b3a02fc0a1804300361aea00fc1850ace03040b885e706e6149c2e5804d069e017431e863b039e1b9200ec567018205c42d580770302167405f810f0d76050c00dc10102d100660a185790d6900261498007014a0004004801707d215a42d685e30aa202a416b81b50196078c27d80db04be096c12985cf0bae177417480c3034e08ea004c0070002002200ac4e100a5002606080a500060d4c06b801700720b5c1f481b509f601dc07685a10302002408781f8801b00543534001800206f4001801b000e007400685df0bce0b6c2ce801f0a9a03042db80cb03ca1bec013400d8002006c003801d003e0a4c01c82d70386005c0068018803f001c00d8001037a10ac09e401d87620aec04c401b8002003c001801d0bca12f425f85270b6e0d541ad835900fe1bc42e5801b002616742a680f9014e061c2ec401d8002000c11f835506b60d6404b801700720b5c00d8019052600361f48551001a173a00dc10901c610c2009c3ad0315003612f83628003003400780030bca179c2d581c9087e177c16d800105360e94009854d005e16dc06581e3004e1672009c003001a003c2f281c900020a6c0cf802f097a072414d83af097e006c01e84e103060094076801c80030034001800f0bca12fc25e835901d207a4001800d001e17941ac84bd097e0d5403f86f106b6072421f85e70b6e1674066802f022a13841b981430002004c05e81f10d8d0036006801787d216ea006c007039210fc00683530072007c0fa80170525007e1ad829306a6005e05483e90aa2173c0f180cb04be036a006c293000e000c00b81a1033e0ebc1d683a5019a00bc0e4843f076a00e408483e9098a00640a18029079a07d400d829d09c200f402d8183004a03b41d486ff0042003400f4029898a0d2c1aa835b07721bc403f85cf070e0da42ee800102c6004c2eb401f8176145200dc1c9076a0f3414e807f07ea014c0e782cf004600ac0c14017819a00bc0e4843f00060a6c21e81e1007204241aa8359052e0fa426285cf0de201fc00c84e1022a050c00985d703e202ec0fb86c680270ba437c840e80230ba406680ed003e00ac033814700f1003e1de8006801b011403586ff002d002e2a6859d0b6e01ec27b400989c200b41528102800f000c04140058196001419940038066000c017826d01ea09cc21a836b000e0024005800d0bc217342a785db005217a2006c00b000e002407a8417049209b4139843506d603cc1f5800d0bfa17ec2f885c50aba0b64114837503ee1b9c17582308017001c07a8417049202c4154826d04e60dac1f780bb07ca178c0ef85cf0bba0b64134400984da004c058829d01ea00b400d4003805e0b8c019800906ee002c00780030d9e0f9427c400389d60f4c07984d3091a123c003830505c603bc06884d701960f9427c8111012a11040018443049209dc00884ef03ee18a405c822705aa0f541eb83b900ba02cc32040118696123424782dd057a0d6c16484f304f60fd4049838308e60fb2007c0370065002e1f5800985c603cc003800f05ce05f4367800909f602ec29585e30b9e17a403480490062112405b400985c6003c367800b05c6003c367817d05ce03cc003806902e60fbc2fe85370be201240fb80090021003e003830505c603cc07780d3007613ec2dd852b0aa201a412e810d02ee032c179800f057a02142ee403b81de)) (q (ReplayFast.packedGroup 1 0x170c0178007076a05d40028535039602b42ad81db0196002c06780af01e214142d3814303a601b4051400b8012005400180010b86001c0028535015a) (ReplayFast.packedGroup 0 0x2400a80030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11354 : (runProg 5 (evenMask 217) (s11354,get4 s11354 0) p11354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s11354 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1779,Z3357,Z5903⟩,⟨Z366,Z2155,Z3868,(R Z7175 u16 16)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2496 49),(R Z4887 u126 126),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z5467 u86 86) u96 96),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z41 1),Z1879,Z3467,Z6434⟩,⟨(R u90 Z501 90),(R u107 Z2233 107),(R Z4216 u96 96),(R Z7357 u16 16)⟩,⟨Z1003,(R u49 Z2530 49),(R Z5012 u96 96),Z1003⟩,⟨(R u94 (R u90 Z1352 90) 94),(R u49 Z2902 49),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u94 (R u90 Z1352 90) 94)⟩⟩,⟨⟨(R u65 Z127 65),Z2021,Z3633,Z6865⟩,⟨(R Z590 u16 16),(R u107 Z2275 107),(R Z4580 u96 96),Z7573⟩,⟨Z1041,(R u113 Z2605 113),(R (R Z5233 u87 87) u126 126),Z1041⟩,⟨(R u90 Z1443 90),(R u64 Z3070 64),(R (R Z5736 u93 93) u126 126),(R u90 Z1443 90)⟩⟩,⟨⟨(R u1 Z195 1),(R u56 Z2068 56),Z3721,(R Z6936 u70 70)⟩,⟨Z750,(R u109 Z2357 109),(R (R Z4803 u86 86) u96 96),Z750⟩,⟨Z1155,(R u113 Z2712 113),(R (R Z5325 u86 86) u126 126),Z1155⟩,⟨Z1580,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z5776 u96 96),Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u43 Z1789 43),Z3395,Z6118⟩,⟨(R Z379 u16 16),Z2202,Z3881,(R Z7303 u16 16)⟩,⟨Z936,(R u113 Z2511 113),(R Z4927 u96 96),Z936⟩,⟨(R Z1278 u26 26),(R u127 Z2830 127),(R (R Z5479 u86 86) u126 126),(R Z1278 u26 26)⟩⟩,⟨⟨(R u65 Z63 65),(R u45 Z1892 45),Z3495,Z6638⟩,⟨(R u43 Z522 43),Z2242,(R (R Z4380 u87 87) u93 93),Z7411⟩,⟨Z1016,(R u113 Z2550 113),(R Z5018 u96 96),Z1016⟩,⟨Z1410,(R Z2971 u26 26),(R (R Z5584 u87 87) u126 126),Z1410⟩⟩,⟨⟨Z159,Z2049,Z3653,(R (R Z6918 u16 16) u70 70)⟩,⟨Z617,(R u45 Z2310 45),(R Z4616 u126 126),Z7682⟩,⟨(R (R Z1091 u86 86) u87 87),(R u113 Z2617 113),(R Z5269 u96 96),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u90 Z1454 90),(R Z3101 u128 128),(R Z5754 u96 96),(R u90 Z1454 90)⟩⟩,⟨⟨Z263,Z2079,Z3758,(R Z6959 u70 70)⟩,⟨(R Z776 u111 111),(R u109 (R u78 Z2364 78) 109),Z4846,(R Z776 u111 111)⟩,⟨Z1202,(R u113 Z2720 113),(R (R Z5380 u96 96) u126 126),Z1202⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R u64 (R u56 Z3278 56) 64),(R (R Z5786 u96 96) u126 126),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1849,Z3418,Z6298⟩,⟨Z397,(R u43 Z2216 43),(R Z4042 u126 126),(R Z7322 u16 16)⟩,⟨(R Z984 u87 87),(R u113 Z2520 113),Z4946,(R Z984 u87 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u64 (R u56 Z2848 56) 64),(R Z5496 u86 86),(R u94 (R u90 Z1338 90) 94)⟩⟩,⟨⟨(R u65 Z70 65),Z1964,Z3553,(R Z6767 u16 16)⟩,⟨(R u107 Z551 107),(R u43 Z2246 43),(R Z4536 u93 93),Z7449⟩,⟨Z1022,(R u113 Z2554 113),(R Z5040 u126 126),Z1022⟩,⟨Z1418,(R u90 Z2988 90),(R (R Z5708 u93 93) u96 96),Z1418⟩⟩,⟨⟨Z164,Z2056,Z3672,(R (R Z6922 u16 16) u70 70)⟩,⟨(R u94 (R u78 Z700 78) 94),(R u109 Z2323 109),(R Z4724 u126 126),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1099,Z2652,(R (R Z5275 u96 96) u126 126),Z1099⟩,⟨(R Z1488 u30 30),Z3105,(R Z5762 u96 96),(R Z1488 u30 30)⟩⟩,⟨⟨Z310,Z2090,Z3823,(R Z6979 u70 70)⟩,⟨(R u78 Z814 78),(R Z2457 u16 16),(R Z4860 u96 96),(R u78 Z814 78)⟩,⟨(R u56 Z1214 56),(R u56 Z2748 56),(R Z5410 u126 126),(R u56 Z1214 56)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u64 (R u56 Z3284 56) 64),(R Z5814 u126 126),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1862,Z3460,Z6410⟩,⟨(R (R Z484 u14 14) u26 26),(R u107 Z2228 107),(R Z4084 u96 96),(R Z7330 u16 16)⟩,⟨Z991,(R u49 Z2525 49),(R Z4963 u86 86),Z991⟩,⟨(R u94 (R u90 Z1345 90) 94),(R u64 (R u56 Z2854 56) 64),(R (R Z5543 u87 87) u96 96),(R u94 (R u90 Z1345 90) 94)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1991 u70 70),Z3614,Z6819⟩,⟨Z565,(R u107 Z2269 107),(R Z4560 u96 96),Z7504⟩,⟨Z1031,(R u49 Z2579 49),(R (R Z5212 u86 86) u96 96),Z1031⟩,⟨Z1430,(R u107 Z3041 107),(R (R Z5714 u93 93) u96 96),Z1430⟩⟩,⟨⟨Z186,Z2062,Z3684,(R (R Z6928 u16 16) u70 70)⟩,⟨(R Z746 u16 16),(R u45 Z2334 45),Z4776,(R Z746 u16 16)⟩,⟨Z1107,Z2669,(R Z5296 u126 126),Z1107⟩,⟨Z1574,(R u64 Z3169 64),(R Z5769 u96 96),Z1574⟩⟩,⟨⟨(R Z347 u87 87),(R u109 (R u107 Z2129 107) 109),Z3847,Z7087⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2484 u111 111) u128 128),(R Z4865 u96 96),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1218,(R (R Z2781 u120 120) u126 126),(R (R (R Z5454 u86 86) u93 93) u96 96),Z1218⟩,⟨Z1754,Z3325,(R Z5845 u126 126),Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1780,Z3392,Z5978⟩,⟨Z369,Z2175,Z3873,(R Z7183 u16 16)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2506 113),(R Z4892 u126 126),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),Z2787,(R (R Z5468 u86 86) u96 96),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z42 1),Z1882,Z3488,Z6438⟩,⟨(R u90 (R u78 Z502 78) 90),(R u107 Z2234 107),(R Z4248 u126 126),(R Z7358 u16 16)⟩,⟨Z1005,(R u49 Z2531 49),(R Z5013 u96 96),Z1005⟩,⟨Z1360,Z2942,(R (R Z5564 u87 87) u126 126),Z1360⟩⟩,⟨⟨(R u65 Z128 65),Z2041,Z3637,(R Z6889 u70 70)⟩,⟨Z612,(R u107 Z2276 107),(R (R Z4582 u96 96) u126 126),Z7574⟩,⟨Z1044,(R u113 Z2613 113),Z5250,Z1044⟩,⟨Z1448,Z3093,(R (R Z5745 u93 93) u126 126),Z1448⟩⟩,⟨⟨(R u65 Z232 65),(R u56 Z2069 56),Z3733,(R Z6942 u70 70)⟩,⟨Z758,(R u109 (R u78 Z2359 78) 109),(R (R Z4811 u86 86) u126 126),Z758⟩,⟨Z1167,(R u113 Z2714 113),(R Z5373 u96 96),Z1167⟩,⟨Z1584,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z5777 u96 96) u126 126),Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u107 Z1815 107),Z3399,Z6182⟩,⟨Z387,Z2203,(R Z4008 u93 93),(R Z7307 u16 16)⟩,⟨Z941,(R u113 Z2513 113),Z4929,Z941⟩,⟨(R u90 Z1284 90),(R (R Z2836 u87 87) u120 120),(R Z5483 u86 86),(R u90 Z1284 90)⟩⟩,⟨⟨(R u65 Z64 65),(R u109 Z1918 109),Z3498,(R (R Z6715 u16 16) u70 70)⟩,⟨(R u43 Z531 43),(R u43 Z2243 43),(R Z4472 u93 93),Z7413⟩,⟨Z1018,(R u113 Z2551 113),(R (R Z5019 u96 96) u126 126),Z1018⟩,⟨Z1411,(R Z2972 u26 26),(R Z5667 u96 96),Z1411⟩⟩,⟨⟨Z160,Z2050,Z3654,(R (R Z6919 u16 16) u70 70)⟩,⟨(R u45 Z634 45),(R u45 Z2311 45),(R Z4668 u126 126),(R u45 Z634 45)⟩,⟨(R (R Z1093 u86 86) u93 93),Z2628,(R Z5270 u96 96),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u90 Z1455 90),Z3102,(R Z5756 u96 96),(R u90 Z1455 90)⟩⟩,⟨⟨Z300,Z2080,Z3760,(R Z6961 u70 70)⟩,⟨(R u78 Z804 78),(R u45 (R u43 Z2383 43) 45),(R (R Z4849 u93 93) u96 96),(R u78 Z804 78)⟩,⟨Z1206,(R u113 Z2725 113),(R Z5388 u126 126),Z1206⟩,⟨(R u64 Z1643 64),(R u64 (R u56 Z3279 56) 64),(R Z5794 u126 126),(R u64 Z1643 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1853,Z3432,Z6350⟩,⟨Z398,(R u43 Z2223 43),(R Z4044 u126 126),(R Z7325 u16 16)⟩,⟨(R Z985 u87 87),(R u113 Z2521 113),(R Z4950 u126 126),(R Z985 u87 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u64 (R u56 Z2849 56) 64),(R (R Z5497 u86 86) u126 126),(R u94 (R u90 Z1340 90) 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1966,Z3581,(R Z6772 u16 16)⟩,⟨(R u107 Z556 107),(R u43 Z2249 43),(R Z4544 u93 93),Z7489⟩,⟨Z1026,(R u113 Z2556 113),Z5044,Z1026⟩,⟨Z1419,(R u43 Z3009 43),(R (R Z5709 u93 93) u96 96),Z1419⟩⟩,⟨⟨Z165,(R u56 Z2057 56),Z3679,(R (R Z6925 u16 16) u70 70)⟩,⟨(R u94 (R u78 Z709 78) 94),(R u109 Z2327 109),(R Z4741 u96 96),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1101,Z2662,(R Z5283 u126 126),Z1101⟩,⟨(R Z1490 u30 30),(R u45 Z3115 45),(R Z5763 u96 96),(R Z1490 u30 30)⟩⟩,⟨⟨Z320,Z2093,Z3826,(R Z6997 u70 70)⟩,⟨(R u78 Z816 78),Z2479,(R Z4861 u96 96),(R u78 Z816 78)⟩,⟨Z1215,(R u56 Z2749 56),(R (R (R Z5429 u86 86) u87 87) u126 126),Z1215⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3317,(R Z5826 u126 126),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1863,Z3462,Z6422⟩,⟨(R (R Z485 u14 14) u26 26),(R u107 Z2229 107),(R Z4114 u126 126),(R Z7333 u16 16)⟩,⟨Z992,(R u49 Z2526 49),(R (R Z4964 u86 86) u126 126),Z992⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u64 (R u56 Z2857 56) 64),(R (R Z5544 u87 87) u96 96),(R u94 (R u90 Z1346 90) 94)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1993 u70 70),Z3616,Z6824⟩,⟨Z568,(R u107 Z2271 107),(R Z4564 u96 96),Z7508⟩,⟨Z1033,(R u49 Z2590 49),(R Z5214 u86 86),Z1033⟩,⟨(R Z1437 u26 26),(R u127 (R u107 Z3044 107) 127),(R (R (R Z5715 u93 93) u96 96) u126 126),(R Z1437 u26 26)⟩⟩,⟨⟨Z189,(R u56 Z2063 56),Z3688,(R (R Z6930 u16 16) u70 70)⟩,⟨(R Z747 u16 16),(R u45 Z2335 45),(R Z4782 u126 126),(R Z747 u16 16)⟩,⟨Z1108,Z2674,(R Z5305 u126 126),Z1108⟩,⟨Z1575,(R Z3183 u30 30),(R Z5771 u96 96),Z1575⟩⟩,⟨⟨(R Z352 u87 87),(R u109 (R u107 Z2139 107) 109),Z3848,Z7114⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z2485 u111 111) u128 128),(R (R Z4866 u96 96) u126 126),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u56 Z1219 56),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z5464 u86 86) u96 96),(R u56 Z1219 56)⟩,⟨Z1755,Z3326,(R Z5850 u126 126),Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1781,Z3393,Z5982⟩,⟨(R Z377 u16 16),Z2176,Z3874,(R Z7184 u16 16)⟩,⟨(R Z907 u26 26),(R u113 Z2507 113),(R Z4896 u126 126),(R Z907 u26 26)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R u56 Z2797 56),(R (R Z5470 u86 86) u96 96),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z44 1),Z1888,Z3489,Z6442⟩,⟨(R u90 (R u78 Z504 78) 90),(R u107 Z2240 107),(R Z4272 u93 93),(R Z7390 u16 16)⟩,⟨Z1006,(R u49 Z2532 49),(R Z5014 u96 96),Z1006⟩,⟨Z1362,Z2946,(R (R Z5570 u87 87) u126 126),Z1362⟩⟩,⟨⟨Z141,(R Z2043 u111 111),Z3639,(R (R Z6901 u16 16) u70 70)⟩,⟨Z614,(R u107 Z2278 107),(R (R Z4584 u96 96) u126 126),Z7593⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R u113 Z2614 113),(R Z5260 u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1449,(R Z3099 u128 128),(R (R Z5750 u93 93) u126 126),Z1449⟩⟩,⟨⟨(R u65 Z237 65),Z2076,Z3735,(R Z6947 u70 70)⟩,⟨(R Z772 u111 111),(R u109 Z2360 109),(R (R Z4816 u87 87) u96 96),(R Z772 u111 111)⟩,⟨Z1169,(R u113 Z2718 113),(R Z5374 u96 96),Z1169⟩,⟨Z1586,(R u64 (R u56 Z3275 56) 64),(R Z5780 u96 96),Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1833,Z3412,Z6186⟩,⟨Z389,Z2204,(R Z4010 u96 96),(R Z7320 u16 16)⟩,⟨Z960,(R u113 Z2516 113),(R Z4935 u126 126),Z960⟩,⟨(R Z1306 u93 93),(R u64 (R u56 Z2842 56) 64),(R (R Z5486 u86 86) u126 126),(R Z1306 u93 93)⟩⟩,⟨⟨(R u65 Z65 65),Z1956,Z3540,(R Z6727 u70 70)⟩,⟨(R u107 Z545 107),(R u43 Z2244 43),(R (R Z4516 u93 93) u96 96),Z7419⟩,⟨Z1019,(R u113 Z2552 113),(R Z5027 u126 126),Z1019⟩,⟨Z1412,(R u90 Z2976 90),(R (R Z5670 u96 96) u126 126),Z1412⟩⟩,⟨⟨Z161,Z2053,Z3656,(R (R Z6920 u16 16) u70 70)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u45 Z2312 45),(R Z4702 u126 126),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1096,(R u56 Z2645 56),(R Z5272 u96 96),Z1096⟩,⟨Z1459,(R Z3103 u128 128),(R Z5758 u96 96),Z1459⟩⟩,⟨⟨Z308,Z2084,Z3794,(R Z6967 u70 70)⟩,⟨(R u78 Z805 78),(R u45 (R u43 Z2393 43) 45),(R (R Z4857 u93 93) u126 126),(R u78 Z805 78)⟩,⟨(R u56 Z1211 56),(R u113 Z2726 113),(R Z5395 u126 126),(R u56 Z1211 56)⟩,⟨(R (R Z1646 u16 16) u30 30),(R u64 (R u56 Z3281 56) 64),(R Z5800 u126 126),(R (R Z1646 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1858,Z3434,Z6402⟩,⟨(R u1 Z414 1),(R u43 Z2225 43),(R Z4080 u93 93),(R Z7327 u16 16)⟩,⟨(R Z988 u87 87),(R u49 Z2523 49),(R (R Z4956 u86 86) u96 96),(R Z988 u87 87)⟩,⟨(R u90 Z1342 90),(R u64 (R u56 Z2851 56) 64),(R (R Z5501 u86 86) u126 126),(R u90 Z1342 90)⟩⟩,⟨⟨(R u1 Z89 1),Z1969,Z3589,(R Z6775 u16 16)⟩,⟨(R u107 Z557 107),(R u43 Z2250 43),(R Z4554 u96 96),Z7493⟩,⟨Z1027,(R u113 Z2557 113),(R Z5049 u126 126),Z1027⟩,⟨Z1421,(R u127 (R u107 Z3031 107) 127),(R (R Z5710 u93 93) u96 96),Z1421⟩⟩,⟨⟨Z184,(R u56 Z2059 56),Z3680,(R (R Z6926 u16 16) u70 70)⟩,⟨(R u94 (R u78 Z713 78) 94),(R (R u109 Z2328 109) u111 111),(R Z4749 u126 126),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1102,Z2663,Z5289,Z1102⟩,⟨Z1572,(R u127 (R u109 Z3143 109) 127),(R Z5765 u96 96),Z1572⟩⟩,⟨⟨Z328,Z2102,Z3829,(R Z7023 u70 70)⟩,⟨(R u78 Z818 78),(R (R Z2482 u111 111) u128 128),(R Z4862 u96 96),(R u78 Z818 78)⟩,⟨(R u56 Z1216 56),(R u56 Z2750 56),(R (R Z5444 u86 86) u96 96),(R u56 Z1216 56)⟩,⟨Z1731,Z3318,(R Z5830 u126 126),Z1731⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1875,Z3463,Z6426⟩,⟨(R u90 (R u78 Z491 78) 90),(R u107 Z2230 107),(R Z4116 u126 126),(R Z7339 u16 16)⟩,⟨Z997,(R u49 Z2528 49),(R (R Z5002 u93 93) u96 96),Z997⟩,⟨(R u94 (R u90 Z1350 90) 94),(R u64 (R u56 Z2858 56) 64),(R (R Z5546 u87 87) u96 96),(R u94 (R u90 Z1350 90) 94)⟩⟩,⟨⟨(R u65 Z117 65),Z2018,Z3620,Z6825⟩,⟨Z579,(R u107 Z2273 107),(R Z4570 u96 96),Z7568⟩,⟨Z1035,(R u49 Z2591 49),(R (R Z5220 u86 86) u126 126),Z1035⟩,⟨(R u90 Z1441 90),Z3052,(R (R Z5723 u93 93) u126 126),(R u90 Z1441 90)⟩⟩,⟨⟨Z192,(R u56 Z2065 56),Z3707,(R Z6933 u70 70)⟩,⟨(R Z748 u16 16),(R u45 Z2337 45),(R Z4789 u96 96),(R Z748 u16 16)⟩,⟨Z1111,(R Z2677 u120 120),(R Z5310 u126 126),Z1111⟩,⟨Z1577,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z5772 u96 96) u126 126),Z1577⟩⟩,⟨⟨Z354,(R u109 (R u107 Z2140 107) 109),Z3861,Z7120⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2486 u111 111) u128 128),(R Z4874 u126 126),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z1220 56),(R (R Z2783 u86 86) u120 120),(R (R Z5465 u86 86) u96 96),(R u56 Z1220 56)⟩,⟨Z1756,Z3351,(R Z5860 u126 126),Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1782,Z3394,(R Z6050 u70 70)⟩,⟨(R Z378 u16 16),Z2201,Z3875,(R Z7294 u16 16)⟩,⟨(R Z932 u86 86),(R u113 Z2509 113),(R Z4901 u126 126),(R Z932 u86 86)⟩,⟨Z1254,(R u127 Z2827 127),(R (R (R Z5471 u86 86) u96 96) u126 126),Z1254⟩⟩,⟨⟨(R u1 Z45 1),Z1890,Z3493,Z6454⟩,⟨(R u43 Z519 43),(R (R u107 Z2241 107) u111 111),(R Z4308 u126 126),Z7399⟩,⟨Z1009,(R u113 Z2549 113),(R Z5016 u96 96),Z1009⟩,⟨Z1409,(R Z2970 u26 26),(R (R Z5579 u87 87) u126 126),Z1409⟩⟩,⟨⟨Z158,(R Z2044 u111 111),Z3652,(R (R Z6917 u16 16) u70 70)⟩,⟨Z615,(R u45 Z2299 45),(R Z4614 u126 126),Z7614⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R u113 Z2616 113),(R Z5268 u96 96),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u90 Z1453 90),(R Z3100 u128 128),(R Z5753 u96 96),(R u90 Z1453 90)⟩⟩,⟨⟨(R u65 Z239 65),Z2077,Z3756,(R Z6955 u70 70)⟩,⟨(R Z773 u111 111),(R u109 (R u78 Z2362 78) 109),(R (R Z4824 u87 87) u126 126),(R Z773 u111 111)⟩,⟨Z1172,(R u113 Z2719 113),(R Z5377 u96 96),Z1172⟩,⟨(R u127 Z1617 127),(R u64 Z3277 64),(R (R Z5781 u96 96) u126 126),(R u127 Z1617 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1837,Z3417,(R Z6242 u16 16)⟩,⟨Z396,Z2205,(R Z4012 u96 96),(R Z7321 u16 16)⟩,⟨(R Z983 u87 87),(R u113 Z2518 113),(R Z4942 u96 96),(R Z983 u87 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R u64 (R u56 Z2845 56) 64),(R (R Z5492 u86 86) u126 126),(R u94 (R u90 Z1334 90) 94)⟩⟩,⟨⟨(R u65 Z69 65),Z1962,Z3543,(R Z6766 u16 16)⟩,⟨(R u107 Z548 107),(R u43 Z2245 43),(R Z4520 u93 93),Z7430⟩,⟨Z1021,(R u113 Z2553 113),(R Z5034 u126 126),Z1021⟩,⟨Z1413,(R u90 Z2987 90),(R Z5700 u126 126),Z1413⟩⟩,⟨⟨Z162,(R u56 Z2055 56),Z3671,(R (R Z6921 u16 16) u70 70)⟩,⟨(R u109 Z659 109),(R u109 Z2316 109),(R Z4704 u126 126),(R u109 Z659 109)⟩,⟨Z1098,(R u56 Z2647 56),(R Z5274 u96 96),Z1098⟩,⟨(R Z1487 u30 30),(R Z3104 u128 128),(R (R Z5759 u96 96) u126 126),(R Z1487 u30 30)⟩⟩,⟨⟨Z309,Z2086,Z3799,(R Z6978 u70 70)⟩,⟨(R u78 Z807 78),(R u45 (R u43 Z2395 43) 45),(R Z4859 u96 96),(R u78 Z807 78)⟩,⟨Z1212,Z2734,Z5405,Z1212⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u64 (R u56 Z3282 56) 64),(R Z5809 u126 126),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1859,Z3436,Z6406⟩,⟨(R Z483 u26 26),(R u107 Z2226 107),(R Z4082 u96 96),(R Z7328 u16 16)⟩,⟨Z989,(R u49 Z2524 49),(R Z4957 u86 86),Z989⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u56 Z2853 56),(R (R Z5506 u86 86) u126 126),(R u94 (R u90 Z1344 90) 94)⟩⟩,⟨⟨(R u1 Z91 1),Z1981,Z3591,Z6806⟩,⟨Z559,(R u43 Z2251 43),(R Z4556 u96 96),Z7502⟩,⟨Z1028,(R u113 Z2558 113),(R Z5054 u126 126),Z1028⟩,⟨Z1423,(R u107 Z3035 107),(R (R Z5712 u93 93) u96 96),Z1423⟩⟩,⟨⟨Z185,(R u56 Z2061 56),Z3683,(R (R Z6927 u16 16) u70 70)⟩,⟨(R u78 (R Z719 u70 70) 78),(R u45 Z2330 45),(R Z4774 u96 96),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1105,Z2668,(R Z5290 u126 126),Z1105⟩,⟨Z1573,(R u127 (R u109 Z3145 109) 127),(R (R Z5766 u96 96) u126 126),Z1573⟩⟩,⟨⟨Z331,(R u45 (R u43 Z2103 43) 45),Z3830,(R Z7031 u70 70)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2483 u111 111),(R Z4863 u96 96),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z1217 56),Z2754,(R (R Z5452 u86 86) u126 126),(R u56 Z1217 56)⟩,⟨Z1742,Z3324,(R Z5835 u126 126),Z1742⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1876,Z3464,Z6430⟩,⟨(R u90 (R u78 Z497 78) 90),(R u107 Z2232 107),(R Z4212 u93 93),(R Z7348 u16 16)⟩,⟨Z998,(R u49 Z2529 49),(R (R Z5010 u93 93) u126 126),Z998⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u56 Z2863 56),(R (R Z5548 u87 87) u96 96),(R u94 (R u90 Z1351 90) 94)⟩⟩,⟨⟨(R u65 Z126 65),Z2020,Z3632,Z6826⟩,⟨Z581,(R u107 Z2274 107),(R Z4572 u96 96),Z7570⟩,⟨Z1037,(R u113 Z2602 113),(R (R Z5225 u87 87) u96 96),Z1037⟩,⟨(R u90 Z1442 90),Z3067,(R (R Z5730 u93 93) u126 126),(R u90 Z1442 90)⟩⟩,⟨⟨Z193,(R u56 Z2066 56),Z3708,(R Z6934 u70 70)⟩,⟨(R Z749 u16 16),(R u109 Z2356 109),(R Z4797 u126 126),(R Z749 u16 16)⟩,⟨Z1114,(R u113 Z2708 113),(R (R Z5317 u86 86) u96 96),Z1114⟩,⟨Z1578,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z5774 u96 96),Z1578⟩⟩,⟨⟨Z365,(R u109 (R u107 Z2141 107) 109),Z3866,Z7129⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2493 49),(R Z4881 u126 126),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z1221 56),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z5466 u86 86) u96 96),(R u56 Z1221 56)⟩,⟨Z1778,Z3352,(R Z5866 u126 126),Z1778⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11354 ok11354)
