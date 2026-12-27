import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 104465953177656) (lf 57349)) (node (lf 125355601207458) (lf 136352529055790) (lf 125355601207458) (lf 125355601207458)) (node (lf 57729259970569) (lf 113260301500446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1008918473160097856) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 3326259) (lf 8707655929791062081578) (lf 79791760605869320014209028)) (node (lf 90068884532267569981440010) (lf 954875284275494988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644899552838074382) (lf 7822338313941447966760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052578913616040) (lf 15839518828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878470707) (lf 1116971880478621712) (lf 63225878470707) (lf 63225878470707)) (node (lf 679955) (lf 524334) (lf 679955) (lf 679955)) (node (lf 13577312605488510795824) (lf 8560081958509419560968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893331) (lf 107212584632344) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 131951596797976) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187708924056) (lf 116561923440716) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16577781943) (lf 8560226076996030562318) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3293453) (lf 129755526299716) (lf 1597587)) (node (lf 1035927981061849222) (lf 13825761358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 1144001175226892318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 7822347338732888768584) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 8781505959779352690736) (lf 7379454313395251101828)) (node (lf 11068532859376786292748) (lf 684626311150501904) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 475180) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 950357389721616432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429028706310520840) (lf 3482023) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107957927) (lf 9372026932528314974224) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 139646432919598) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057660081) (lf 107761535320076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560971784) (lf 878294296917508126) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 954846689523925016) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 139653010145376) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360888) (lf 96768029491236) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 17181868148) (lf 10000375941)) (node (lf 57728185999369) (lf 100066497396790) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 9372026940224896368670) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9127485448) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3539277) (lf 1153049061915164752) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 7822176171160722800656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843385361) (lf 109955995090988) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 76974940848136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737953443865) (lf 7527028270378879615000) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 112162400469046) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 7010528436916257636364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 1144021518340046878) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 9371873814539030609944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 109955995140154) (lf 1843297) (lf 1843297)) (node (lf 2056437) (lf 114360350015526) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 101716705222793) (lf 109964249595968) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306155323589) (lf 139649252048936) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 14966636582) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25839664226315) (lf 3490135) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737416605713) (lf 1143993478645399568) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 1080976068271767596) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 127552476479496) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1243039678253408260) (lf 10939924496) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11584834533905444192282) (lf 83566776401944) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288969) (lf 13422362688) (lf 6510288969) (lf 6510288969)) (node (lf 8121147507) (lf 90169483231246) (lf 8121147507) (lf 8121147507))) (node (node (lf 999903581552459918) (lf 13086703660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302181895) (lf 900806791724892190) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 1144027563506122810) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 97868346441776) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 129754720993336) (lf 1138821)) (node (lf 1368103) (lf 1335354) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 136350046027806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 1008919572671742016) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3277113) (lf 1153022671085568042) (lf 92919001325703)) (node (lf 128654337392778) (lf 1144026468625399884) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967695) (lf 9371900844932887904296) (lf 131405666967695) (lf 131405666967695)) (node (lf 109412288176133265261412394) (lf 2097363) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 927820697673220230) (lf 3195245) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11289920815357025861650) (lf 1080943082922835984) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 14227767342) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 7674728314962298044424) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 13087473688) (lf 10671546515) (lf 10671546515)) (node (lf 34638307647519) (lf 83567179153432) (lf 34638307647519) (lf 34638307647519)) (node (lf 761883) (lf 139651667968076) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 91269397528596) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 129756331606096) (lf 1409359877)) (node (lf 22542605918217) (lf 15033172003) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 954849988058808350) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 9150539933640156676168) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3342661) (lf 1153052358302613552) (lf 1138699)) (node (lf 34637904994319) (lf 7526956208386795044880) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523123217) (lf 13825065004) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016382146554406048989228) (lf 950373882396278832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505339063) (lf 711652307900809240) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 131948912050222) (lf 729159) (lf 729159)) (node (lf 141303419117745) (lf 130851279847436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828746454143238280) (lf 10940039198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 7527172385566955733016) (lf 1597507) (lf 1597507)) (node (lf 1126021966727823514) (lf 100059853570102) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445854496202495295672) (lf 107763145932836) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 6494019616045590200356) (lf 13221666949)) (node (lf 101716705222823) (lf 1008913531129298998) (lf 101716705222823) (lf 101716705222823)) (node (lf 59929625468997) (lf 11274666024) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642341) (lf 1044951121422778380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740152582149) (lf 3457359) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416622125) (lf 819734300642869264) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858317001) (lf 131948912001068) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 7010402333927667777544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 83565971079192) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728663) (lf 131953610063926) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 6789194529629104635916) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220749) (lf 878301994170105896) (lf 1220749) (lf 1220749)) (node (lf 125908377215173) (lf 9150666008041444212760) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 131948912050234) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2105581) (lf 17181229094) (lf 2105581) (lf 2105581)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7010555472807673069606) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 131954482479168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 936861435992506508) (lf 92363272175656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835899593) (lf 14966718512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446953) (lf 109960827043856) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 1080977167783411756) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 6125057697579801018376) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295441557) (lf 107212047908880) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 954846689523777560) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 15033172032) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 97866064740366) (lf 8523800691) (lf 8523800691))) (node (node (lf 319523) (lf 136350381572140) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 1116979577059901470) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 1144037459110920250) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 114361021104176) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 107764890763326) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 548928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 9150404802561591132190) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1117009263874179136) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3375425) (lf 8707800044979138199594) (lf 92918464454789)) (node (lf 59926672416811) (lf 1117009268907638868) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 376876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 1062965521542905892) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3162479) (lf 1187857) (lf 1187857)) (node (lf 133052920774802) (lf 9150485859658302554128) (lf 133052920774802) (lf 133052920774802)) (node (lf 64327135043605) (lf 17046683694) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 78074720927756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 918823944382414872) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833759) (lf 954846689523875864) (lf 140200551833759) (lf 140200551833759)) (node (lf 679963) (lf 136353267253326) (lf 679963) (lf 679963)) (node (lf 13872496543862660726840) (lf 107762072190996) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 129757942218856) (lf 4630618117)) (node (lf 31338833174537) (lf 16107462768) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181295691) (lf 8855337962174994251806) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 9372026965513663807564) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3424585) (lf 8781587032269226901566) (lf 9597722763)) (node (lf 25841409253391) (lf 711647908914774032) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 16643981356) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 1071979318672736304) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 7600770210677578252312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778263) (lf 954876376337989678) (lf 778263) (lf 778263)) (node (lf 9445818464107209818288) (lf 6493992581253686394892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878684850667656) (lf 107212987383838) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 8855337958876459368472) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1144014369366425654) (lf 794719) (lf 794719)) (node (lf 2056435) (lf 130852890460196) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 8781415881189735350308) (lf 1543577607)) (node (lf 128105521160359) (lf 112163272884282) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827885064449117683724) (lf 11274764328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 1071979316391034894) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189333009) (lf 927820693310373904) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573321) (lf 927851479636181036) (lf 123709085573321) (lf 123709085573321)) (node (lf 110621361578709332567834702) (lf 91268592222216) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013723795) (lf 13086605347) (lf 12013723795) (lf 12013723795)) (node (lf 136901614182553) (lf 900803493190008856) (lf 136901614182553) (lf 136901614182553)) (node (lf 1630359) (lf 13422362682) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1153022669072302092) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399830) (lf 1144021519011135528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 756691602709479454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958062288) (lf 1117002666804314170) (lf 123709958062288) (lf 123709958062288)) (node (lf 14093884496544902529118) (lf 104465013653546) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 7231979452087373643814) (lf 40133852274697)) (node (lf 1400875) (lf 927851487487967304) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1144006672785031208) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 14966784056) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030800529) (lf 123154966773776) (lf 132503030800529) (lf 132503030800529)) (node (lf 8855446076609906966728) (lf 1080987063388209196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 6494001586253917896712) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 100065759117336) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885013) (lf 112163608428616) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 134149948997646) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368227) (lf 1335342) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 86865311285278) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 927851479636181056) (lf 1892547) (lf 1892547)) (node (lf 141304358969585) (lf 134152230699056) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 130854635290686) (lf 1204363)) (node (lf 819747502366670982) (lf 13690830883) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119310502109321) (lf 918821190502924318) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 1144046255204073536) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 3506497) (lf 1153051258388316202) (lf 110512261177481)) (node (lf 26941055082509) (lf 1144037463741677664) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 113254932529196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1004407181648838694) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3375473) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 7822347307946563190800) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974708232082422267924) (lf 112155286781998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347177) (lf 93467883945996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17047216286) (lf 1143997876692008984) (lf 17047216286) (lf 17047216286)) (node (lf 104576584825608356753915930) (lf 136353669906516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238713) (lf 130851816718356) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 130857722298476) (lf 9463472261)) (node (lf 31338833158153) (lf 17046683683) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 9150503881753393463326) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 9150666041026793046100) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3375437) (lf 8707800059272789360708) (lf 10403045515)) (node (lf 61026049810447) (lf 8855148803294062952464) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 927841584031383596) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 1071979319612260414) (lf 15906676941) (lf 15906676941))) (node (node (lf 114910844559501) (lf 3506553) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953558553) (lf 92369177608216) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1144046255204073518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 8781388846397831544844) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 954870333990141982) (lf 3959676955) (lf 3959676955)) (node (lf 42336097181701) (lf 8855355973274968883224) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 9150512902146787754038) (lf 1843423) (lf 1843423)) (node (lf 17249034485) (lf 96768163708966) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8560081973902582349860) (lf 9597689991)) (node (lf 128104984289445) (lf 136352529055802) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 113260972589096) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751456828358694338600) (lf 14161313828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758505101) (lf 3539285) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688721) (lf 9664053264) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 1144024264971190316) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 101164197019656) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074117) (lf 79167790276624) (lf 46730922074117) (lf 46730922074117)) (node (lf 1116994424628641944) (lf 1116976278525018136) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288981) (lf 15033172026) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 8781713105571002810380) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014032031887) (lf 548908) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 86864505962526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 1117004865827602490) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 129753781469226) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 8781695105466144456742) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 1117002671837872200) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465414) (lf 1080956277062369320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063144) (lf 14966882372) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431691) (lf 3162467) (lf 113809185431691) (lf 113809185431691)) (node (lf 16107577488) (lf 9371765723749927010320) (lf 16107577488) (lf 16107577488)) (node (lf 8855446076609906933904) (lf 1144046255204073516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 7231889363602151653384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563207) (lf 83565836787736) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956079) (lf 112160387203096) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272217) (lf 131954818023496) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 7010555459613533536270) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274378863047984037892) (lf 112163272884270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 10603675678) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1117002666804314176) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 129754318340146) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 107764488110136) (lf 155655)) (node (lf 1026913085091496068) (lf 139651063988270) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 116558836432926) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1080976068271767616) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3359031) (lf 1153018273038991402) (lf 84122371432583)) (node (lf 11476942986) (lf 1008918479804039244) (lf 11476942986) (lf 11476942986)) (node (lf 131405666967755) (lf 8265060171711282511912) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976939) (lf 16376291444) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610002451) (lf 900799095143661584) (lf 63225610002451) (lf 63225610002451)) (node (lf 1745107) (lf 13422362670) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 1153018270757289992) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671562903) (lf 10200834072) (lf 10671562903) (lf 10671562903)) (node (lf 34638576082975) (lf 136349643374616) (lf 34638576082975) (lf 34638576082975)) (node (lf 761939) (lf 123158993305676) (lf 761939) (lf 761939)) (node (lf 9372063017957968363702) (lf 1153035863346249742) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 1384489) (lf 13826023502) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 900806791725056030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 9150512912042392404040) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7674728336952530599984) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 83572547584016) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523155985) (lf 524332) (lf 44535523155985) (lf 44535523155985)) (node (lf 59930162339885) (lf 950360688256548912) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605750796) (lf 3506545) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107957911) (lf 711652306961285144) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070630109332) (lf 109955995140142) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419314385) (lf 114358605185036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462613) (lf 89620801224734) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028272) (lf 1080947480969347096) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 136355548954736) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812229816) (lf 97867541135396) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 97318121824421) (lf 107214598045750) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 9372062969021915398174) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 14161084424) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 1153052360450097232) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8855193839290336739344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 112155286781996) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574799) (lf 1152998479547695112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845489248256136) (lf 3359103) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524816023593) (lf 7600815246673852039192) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 113261912113206) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 8707628891700623392780) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 107213658374184) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 8855392002071987912728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 112155286831162) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056429) (lf 127554489745446) (lf 2056429) (lf 2056429)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8781713118765142343716) (lf 13355835527)) (node (lf 128105521225897) (lf 112163272884288) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912724033677) (lf 819747495050919976) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 14161362986) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43431850270731) (lf 3539287) (lf 43431850270731) (lf 43431850270731)) (node (lf 62126769446957) (lf 100065222246416) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 1117004865827602476) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 129751499767816) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876947) (lf 13087408144) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 83567179055128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967257) (lf 13690830912) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552427150) (lf 112161125400620) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98531217785703672605851654) (lf 918821190502809630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 1080980466318344250) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 101166881374256) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 130854232637496) (lf 1204357)) (node (lf 30239724216359) (lf 1597498) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 139648580960286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 1080977167783411776) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3359035) (lf 8707718980185845383210) (lf 110511187370119)) (node (lf 128654337392778) (lf 1008919579315667022) (lf 128654337392778) (lf 128654337392778)) (node (lf 113813078204559) (lf 8855446054063609479208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 2097247) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764490) (lf 3244397) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100067571941522) (lf 1116971880478670864) (lf 100067571941522) (lf 100067571941522)) (node (lf 1744981) (lf 15033172014) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8781532959386884407304) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 900803493190123544) (lf 69823216672815) (lf 69823216672815)) (node (lf 778267) (lf 116562057658446) (lf 778267) (lf 778267)) (node (lf 13872496543863466164312) (lf 93468420816916) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 130855843250256) (lf 2483101701)) (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1080950779504230430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 9371900862525073948744) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3293511) (lf 1153035865762168882) (lf 1006739467)) (node (lf 61027123601455) (lf 7600743184681767469072) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192783) (lf 14227767340) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429720636300764741676) (lf 1044951123838697520) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316511015053) (lf 3342709) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107859607) (lf 711652308303462424) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 139646432968750) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 134149814779916) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972861642219094152) (lf 13087522846) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 7600959361861928157208) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 1008906378532044854) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 114360215797796) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 6789167521225479897124) (lf 13221798021)) (node (lf 97318121824393) (lf 1116999922186387510) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 92362869424168) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738633) (lf 1062965519932293132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42332338626565) (lf 3490127) (lf 42332338626565) (lf 42332338626565)) (node (lf 26941189365777) (lf 79168729874448) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573325) (lf 136347495383084) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324271) (lf 8781289765007005958152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 101717107875993) (lf 10200907800) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827015) (lf 136351656640566) (lf 1827015) (lf 1827015)) (node (lf 1675403390463279188) (lf 7010555458514021908492) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10335977612) (lf 92369915953192) (lf 10335977612) (lf 10335977612)) (node (lf 117111478853765) (lf 9372026936926361485336) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 136347495432250) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2007277) (lf 96768432144426) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1122313) (lf 3326247) (lf 8560081975002093977638) (lf 1122313)) (node (lf 8560118005452542083208) (lf 136352529055808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062963875027697804) (lf 918826688061063208) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835899561) (lf 14161428530) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 112159850332176) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 1117005965339246636) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374734) (lf 6493992579054663139336) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108257235077) (lf 900827137522073616) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244527) (lf 1080947480969199640) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901657) (lf 16107044928) (lf 8120901657) (lf 8120901657)) (node (lf 7986896951) (lf 104463134605326) (lf 7986896951) (lf 7986896951))) (node (node (lf 352291) (lf 136352529055788) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 1144001175226777630) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 1144046255204073530) (lf 1876131) (lf 1876131)) (node (lf 17249067257) (lf 127555160834096) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 114361960628286) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1597504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 9371765731446508404766) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1080987063388209216) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3408193) (lf 8781587021274110623786) (lf 110511187370117)) (node (lf 24741897609229) (lf 1144030866671910996) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 100059182383148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 950356289538883622) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 3211631) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9371846788543219826704) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 100059853537326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 81373255860236) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1253401) (lf 1253401)) (node (lf 12819284126) (lf 1008889885857628184) (lf 12819284126) (lf 12819284126)) (node (lf 1007691) (lf 139651802185806) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 114359142055956) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 130857453863016) (lf 2483200005)) (node (lf 57727112241161) (lf 16107724912) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 9150485867354883948574) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 9150539936938691559502) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3457353) (lf 1153035866567475262) (lf 10403029131)) (node (lf 61026049810471) (lf 86871082516496) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 17046683692) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 140751649767472) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559503) (lf 3424633) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653868811560468630) (lf 8855148807692109463576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 1080980466318344238) (lf 974919) (lf 974919)) (node (lf 9445818464106941382832) (lf 6789140486433576091660) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878684850651272) (lf 107212987432990) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 9150485864056349065240) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 1144014369366474806) (lf 778319) (lf 778319)) (node (lf 2056427) (lf 134151425392676) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 1153014974101405732) (lf 2617319431)) (node (lf 128104447402121) (lf 116561319460922) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 11274813480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 14161182740) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731940491) (lf 3375445) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 1080943082922672144) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 1008916274136809516) (lf 132505178595529) (lf 132505178595529)) (node (lf 110621361578709332567834670) (lf 93467615510536) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 107214597963811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040758936) (lf 918817891967926296) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023575) (lf 13690830906) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 8707718963693170966540) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 13086605356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 7379454321087469649950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668568) (lf 1144024264971190330) (lf 140752589668568) (lf 140752589668568)) (node (lf 14093884496544902398014) (lf 107763548586026) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 8560172046994641551398) (lf 40134926016521)) (node (lf 32438747504683) (lf 954873085252239432) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 900812289283194920) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789159081) (lf 14161526846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879645328) (lf 131951059927056) (lf 11879645328) (lf 11879645328)) (node (lf 8265082710607389065360) (lf 1117015860944044076) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 1116999919636250640) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 10201022488) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368537) (lf 113263120072776) (lf 14564368537) (lf 14564368537)) (node (lf 17114800375) (lf 17181032462) (lf 17114800375) (lf 17114800375))) (node (node (lf 1400995) (lf 1597486) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 86865713938462) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 954873077803057216) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 17181311024) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 17181425726) (lf 1335435)) (node (lf 1035927981128999074) (lf 13691543628) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595131529) (lf 927828389891883038) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1144050653250650176) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 3522881) (lf 1153052357899960362) (lf 110512261243017)) (node (lf 59926672416805) (lf 1117024662070427760) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 123151745138732) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 950356289807319082) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175837705) (lf 3408241) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 8855391997673941401616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 113254932627502) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 96766418878476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 1080971123154092056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650796011678) (lf 900803493190172696) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827019) (lf 139652204838996) (lf 1827019) (lf 1827019)) (node (lf 141303956185273) (lf 17181081620) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 134156257230956) (lf 10000343173)) (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 9150512888952648220702) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 9372026969911710318676) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3391821) (lf 1153035866970128452) (lf 11476787339)) (node (lf 61027123585063) (lf 9150296708473952649232) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418129) (lf 1008906378532012076) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152652) (lf 1062965523690389572) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114910844559497) (lf 3539321) (lf 114910844559497) (lf 114910844559497)) (node (lf 66524816023607) (lf 756688304174596120) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 12214288438) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 1153011673955860492) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 9150503878454858579992) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827023) (lf 9371873831031705026614) (lf 1827023) (lf 1827023)) (node (lf 17249034477) (lf 101166210285606) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 8707655926492527198244) (lf 11208302727)) (node (lf 101716168319113) (lf 139648916504634) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 116559507521576) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 11006631972) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758472325) (lf 3359063) (lf 13758472325) (lf 13758472325)) (node (lf 35737416605737) (lf 79168729890832) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595473) (lf 927853678659469356) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 104462731952136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243006692703223812) (lf 79169333854224) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1116994424628641944) (lf 1143997876691894296) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 5973385289) (lf 16107044922) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 1153051256375050252) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014031999119) (lf 100066497314860) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 10603560990) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1144026463994478650) (lf 942183) (lf 942183)) (node (lf 141304358985919) (lf 130853293113386) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 6789194546121779052586) (lf 79791760605864921497911300)) (node (lf 90068884532267570048622626) (lf 1144024269602144328) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100948774286038799349235726) (lf 1144006672785080360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 14161674320) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953274978448) (lf 900799095143612432) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609772716176) (lf 1144050653250650156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 7674611221371986198536) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 89620398571544) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 113259898847256) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885001) (lf 136352864600136) (lf 16711885001) (lf 16711885001)) (node (lf 16577880247) (lf 8560081961807954444302) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348921001831055364) (lf 116561319460910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 10603724830) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 1144024264971190336) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 130853829984306) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 12215148598) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 123155906297886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 1117004865827602496) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3424567) (lf 8707691958588081111082) (lf 92918464454791)) (node (lf 15704875170) (lf 1080976073842098252) (lf 15704875170) (lf 15704875170)) (node (lf 114912858300559) (lf 9371864816135868874792) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 16376389748) (lf 7315742763) (lf 7315742763))) (node (node (lf 711647915559436422) (lf 3342697) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11289668611578869858322) (lf 918813493921579024) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 13690830894) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 7231979435594699227144) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893319) (lf 10939990040) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705583) (lf 139648178307096) (lf 69823216705583) (lf 69823216705583)) (node (lf 761931) (lf 131955086458956) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1153049057485979662) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3162383) (lf 17181474884) (lf 1089541)) (node (lf 26940786663461) (lf 14228414548) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 918821190502973470) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 9371873840927309676616) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 8781695110963702595632) (lf 7379454317793767399558)) (node (lf 26941189316623) (lf 684626312492679184) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 13422362668) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749317144652) (lf 950363986791481392) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10035389090457605750792) (lf 3195253) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015777091751) (lf 711652307095502872) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 113254932676654) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314353) (lf 127552744914956) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094446217) (lf 107212987269150) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047669808) (lf 1116976278525181976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 139654083887216) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 101166076067876) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 101716168335525) (lf 900827140072210486) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 11274649640) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 9127583752) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3408207) (lf 1153051262549065832) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 79167924568080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298487368) (lf 113254932627500) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574767) (lf 78074452492296) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845489248239752) (lf 3383707) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 66524816023577) (lf 8855193843688383250456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 116560447045686) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 8781415867995595816972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269909) (lf 11274616867) (lf 1269909) (lf 1269909)) (node (lf 117111747322053) (lf 9150539907251877609496) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 113254932676666) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985325) (lf 129753513033766) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 1153051257985663012) (lf 11208417415)) (node (lf 128104984289417) (lf 116561319460928) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 819747495453573160) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 14966669354) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25839664226311) (lf 3391835) (lf 25839664226311) (lf 25839664226311)) (node (lf 62125695672337) (lf 9664151568) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 1144026463994478636) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 134149546344456) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408787) (lf 878301992559493136) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 900803493190025240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288921) (lf 13825065024) (lf 6510288921) (lf 6510288921)) (node (lf 8121147495) (lf 93468018163726) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140077751713934) (lf 112163272884268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 927828389891768350) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 1117009263874179130) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 104465416306736) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 134152767569976) (lf 1335429)) (node (lf 30239724199943) (lf 524323) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 819741997492781086) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1117005965339246656) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3391803) (lf 7674728333653995716650) (lf 110512261111943)) (node (lf 26941055131685) (lf 1008922877850550356) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 9371954888128416448552) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 2097375) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764486) (lf 3309933) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133053122240674) (lf 1143993478645547024) (lf 133053122240674) (lf 133053122240674)) (node (lf 48933972254741) (lf 16107044910) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 1153029265873731592) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546503) (lf 107212584779800) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 918817891968040984) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 123159127523406) (lf 680011) (lf 680011)) (node (lf 13872496543863466164280) (lf 96766955749396) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 134154378182736) (lf 4630585349)) (node (lf 26940786663433) (lf 15033172035) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1116979577060065310) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 9372062992111659581512) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3375433) (lf 1153051259327840312) (lf 2885787659)) (node (lf 61026184060943) (lf 9150269686876188377104) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 15033172012) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148748914294828) (lf 1062965522348212272) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 7379409281792660979736) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 918844280247222318) (lf 729111) (lf 729111)) (node (lf 9445818464107210014896) (lf 17181016076) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878684850667668) (lf 819744752982736926) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 7822320290746845429784) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 1080963973643714614) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 127554355527716) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 3522841) (lf 7010528450110397169700) (lf 1105927)) (node (lf 128104984289447) (lf 1144021519950659638) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 1008898681950552104) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 1004399483456716814) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3539279) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 900799095143497744) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 139646432919596) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291535) (lf 81372987424776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136901614297257) (lf 819738698689380376) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023647) (lf 139650191573046) (lf 2023647) (lf 2023647)) (node (lf 1675405039932047444) (lf 8707655913298387664908) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9372062965723380514840) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 139646432968762) (lf 141302345441489) (lf 141302345441489)) (node (lf 140754267570412) (lf 97867943788586) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 7674674288259443916838) (lf 40133852209157)) (node (lf 8560118009301034123400) (lf 139651063988288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062962225558880396) (lf 1008898681950650408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108474212521) (lf 14966734898) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 62126769446929) (lf 113259361976336) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 1144027563506122796) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788341966) (lf 8560027915313891016712) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14295408773) (lf 918841536031588368) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 1116976278525034520) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 16643981376) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 127552879132686) (lf 8523800679) (lf 8523800679))) (node (node (lf 417827) (lf 139648916504620) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 10603577374) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 1144050653250650170) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 129754184122416) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 127556100358206) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 13423108168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 86865714036766) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1144037459110920256) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 3440961) (lf 1153035865225297962) (lf 92919001391241)) (node (lf 59926403964965) (lf 1080987068958376032) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 3892690988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1004399485067329574) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3285391) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 8855355968876922372112) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 4295442478) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 90169349013516) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759301653) (lf 927848735823216664) (lf 31337759301653) (lf 31337759301653)) (node (lf 17047216310) (lf 1080947480969297944) (lf 17047216310) (lf 17047216310)) (node (lf 614427) (lf 123159530176596) (lf 614427) (lf 614427)) (node (lf 141303956299961) (lf 127553281785876) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 134155988795496) (lf 4630683653)) (node (lf 26940786647049) (lf 16644333688) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 9371846796239801221150) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 9371900865823608832078) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3490121) (lf 8781713133058793504830) (lf 11476770955)) (node (lf 34637770743823) (lf 711647910256951312) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388905489) (lf 100059450884140) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 1062965522885083192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 9150296712871999160344) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 1144030862041055278) (lf 581655) (lf 581655)) (node (lf 9445818463007429755056) (lf 7010501415318493364236) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 900827138461597726) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9371846792941266337816) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 9150485880549023481910) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 17181212708) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 6789194542823244169252) (lf 4764803079)) (node (lf 101716705222821) (lf 123158389325882) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827939109294114897932) (lf 109962437656616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 14966489108) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13758472331) (lf 3391829) (lf 13758472331) (lf 13758472331)) (node (lf 35737416622097) (lf 1116971880478507024) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858284177) (lf 1080973869248479276) (lf 114912858284177) (lf 114912858284177)) (node (lf 110620845065368920025317422) (lf 96766150443016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 927825091356885016) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798002143725928598) (lf 13825065018) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 8707745985290935238668) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 360483) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 8855193846986918133790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668560) (lf 927853678659469370) (lf 140752589668560) (lf 140752589668560)) (node (lf 14093884496544365527102) (lf 114360618450986) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 8781532975879558823974) (lf 40134926082057)) (node (lf 25841543503883) (lf 1008916280780783688) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028331806735) (lf 927833887450071080) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835670185) (lf 14966833214) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16107577512) (lf 136349106503696) (lf 16107577512) (lf 16107577512)) (node (lf 8855378520966094717072) (lf 1144037459110920236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946257) (lf 8781397851398063046664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 1144021517400522768) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956087) (lf 10201071640) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 116561655005256) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 8560036925811680657422) (lf 16712130791) (lf 16712130791))) (node (node (lf 1466531) (lf 107214597963822) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1116979577059917854) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1008916274136809536) (lf 1990891) (lf 1990891)) (node (lf 141304358904033) (lf 107764085456946) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597579) (lf 3326217) (lf 114362363281476) (lf 1597579)) (node (lf 1035920284480454790) (lf 13690830915) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668971721) (lf 1080950779504181278) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 7822338331533634011208) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 8707691961886615994416) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 1144046259834699888) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 136347495284780) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 828755795495026730) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 3441009) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 9371900831738748370960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 116553870164014) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 101164465455116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573028832560988180) (lf 1116999920173121560) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 918817891968090136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 131956428636256) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 91270471270436) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 17181802604) (lf 11074084997)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 9150539910550412492830) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 9372062998708729348180) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3457357) (lf 1153049061109858372) (lf 13624270987)) (node (lf 61027123585039) (lf 92368640737296) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192777) (lf 1116992771199516716) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 140751447679056) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 3187075) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 66524279136297) (lf 756688304577249304) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 12214337590) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 6494019602851450667020) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1080971123556745246) (lf 1269907) (lf 1269907)) (node (lf 46734143692805) (lf 8855364980474223640600) (lf 46734143692805) (lf 46734143692805)) (node (lf 2089183) (lf 9371954895824997842998) (lf 2089183) (lf 2089183)) (node (lf 2105595) (lf 104464745218086) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 128105521160357) (lf 139651063988282) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 123156577386536) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205353373736) (lf 14966620196) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 79169132544016) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 954875276826345516) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 107761266884616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981044251920580612) (lf 107212047745040) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858360472) (lf 10200924184) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901717) (lf 16643981370) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004498644) (lf 1153052355886694412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 999886538786652302) (lf 107214597963820) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302198343) (lf 819741997224263710) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 954876376337989690) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 134151828045866) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 7010555475006696325162) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 927853686511222860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 7527172394363048755240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 14966980688) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431687) (lf 3309923) (lf 113809185431687) (lf 113809185431687)) (node (lf 131953274978448) (lf 954842291477364752) (lf 131953274978448) (lf 131953274978448)) (node (lf 696403) (lf 12214255662) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 8781415865796572561416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691175943) (lf 83567380365336) (lf 3691175943) (lf 3691175943)) (node (lf 34638576148527) (lf 116558433779736) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564270233) (lf 139651399532616) (lf 14564270233) (lf 14564270233)) (node (lf 17114783975) (lf 1153018271159943182) (lf 17114783975) (lf 17114783975))) (node (node (lf 10773348923200854310916) (lf 123158389325870) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 109961766567966) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 927853678659469376) (lf 1990819) (lf 1990819)) (node (lf 141303956250849) (lf 134152364916786) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 127555697705016) (lf 1106053)) (node (lf 125355399856260) (lf 13087719478) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135164195684672269221896) (lf 131951999451166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 1144026463994478656) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3178809) (lf 8781478934883053535274) (lf 110510650499207)) (node (lf 128654337392778) (lf 1117004870861127756) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858267791) (lf 9371873823335123632168) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 2097235) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 3457387) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920813158002606098) (lf 927820693310537744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 13825065006) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 8781505937789120135176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 10201096216) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705567) (lf 819738699360550936) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007709) (lf 136353133035596) (lf 1007709) (lf 1007709)) (node (lf 66528440295481) (lf 90169885884436) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 872488965) (lf 3244303) (lf 127557308317776) (lf 872488965)) (node (lf 31338833174565) (lf 14228676692) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 927828389891932190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 8265096218100487585864) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 1153049059767681072) (lf 7379454317793767399556)) (node (lf 61026184060967) (lf 7379382255796850196496) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 13690830892) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144620) (lf 1004407182319927344) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605734408) (lf 3277173) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015777091735) (lf 86871619387416) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 123151745286190) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132506789224625) (lf 129751768203276) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 107212987285534) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926222979120) (lf 1143997876692058136) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056347) (lf 139654620758136) (lf 2056347) (lf 2056347)) (node (lf 9445854497302006923448) (lf 104464611000356) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 92919941079177) (lf 918841538581725238) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1116985074618040360) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 950356287794053132) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42332338626571) (lf 3440975) (lf 1153052362060709992) (lf 42332338626571)) (node (lf 1450033) (lf 9664036880) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 123151745237036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856700463) (lf 6272532570977943535624) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 9371702677753190219800) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 123157516910646) (lf 2023635) (lf 2023635)) (node (lf 1675405039932162148) (lf 1153014972490792972) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1269901) (lf 11275624488) (lf 1269901) (lf 1269901)) (node (lf 125907840344261) (lf 8855446045267516456984) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 123151745286202) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105589) (lf 134151559610406) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 6789194543922755797030) (lf 13356032135)) (node (lf 128105521160329) (lf 123158389325888) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062963875027697860) (lf 8264961092519480180776) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803301) (lf 14161412144) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43431850270727) (lf 3490139) (lf 43431850270727) (lf 43431850270727)) (node (lf 35737416572945) (lf 9664200720) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579089) (lf 1008919572671741996) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788374758) (lf 17180983304) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268876933) (lf 107212047859728) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 927825091356901400) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 14227767360) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 96766553096206) (lf 8121147447) (lf 8121147447))) (node (node (lf 303139) (lf 123158389325868) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1080950779504066590) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 1144030862041055290) (lf 1990885) (lf 1990885)) (node (lf 9445881518900173848766) (lf 107763951239216) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 17181376568) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1335360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 819741997895434270) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1144027563506122816) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3350935) (lf 8560226092389193351210) (lf 84122371432581)) (node (lf 26941055131661) (lf 1080980471888609364) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532684431) (lf 9372026945722454507560) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 950356289404665892) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 3342701) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089971177395601554) (lf 7822320286348798918672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 16643981358) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 8781695088973470040072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282224791) (lf 900827138058944536) (lf 12282224791) (lf 12282224791)) (node (lf 69823216607263) (lf 927825091356999704) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007699) (lf 131955220676686) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466033208) (lf 97866467393556) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 17181573200) (lf 2483134469)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 1144001175226941470) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 9150512914241415659596) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3408201) (lf 7674728344649111994430) (lf 2885804043)) (node (lf 34637770743847) (lf 9371630615761105649680) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434513) (lf 16107044908) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 1071972721602969648) (lf 16175177963) (lf 16175177963))) (node (node (lf 97316511015049) (lf 3375481) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651925142) (lf 7526983234382605828120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679959) (lf 1080976068271767598) (lf 679959) (lf 679959)) (node (lf 8892402629997261095088) (lf 6272631652368769122316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822186296669536392) (lf 878301993499017246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 8265042148516679974936) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1116992771199549494) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 129753378816036) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 8707628904894762926116) (lf 1006706695)) (node (lf 101716168335497) (lf 13086752826) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 100066832859176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 1004407180038225934) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 918813493921415184) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858316945) (lf 918844280247222316) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 90169080578056) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 83566776385560) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023623) (lf 524346) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 8707691942095406694412) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960965571011592206) (lf 1008913530189774888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 92369580261406) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564909264) (lf 918844280247222330) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2089087) (lf 101166478721066) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3244331) (lf 8560118003799113007142) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 918844288233209928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1062963875027648652) (lf 1080956277062320168) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905372803273) (lf 14161477688) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603750411) (lf 3440993) (lf 25840603750411) (lf 25840603750411)) (node (lf 91882494582086001678942224) (lf 116557896908816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 1144030862041055276) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144045712696983758) (lf 8781388844198808289288) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954846693886673028) (lf 1008913528579162128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 1143997876691910680) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 17046683712) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 129751902421006) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 139651063988268) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 819741997224280094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 918844280247222336) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 130853695766576) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 129755123646526) (lf 1597575)) (node (lf 100616656707719) (lf 13423370312) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 900806791725006878) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1117024657037197376) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3473729) (lf 8781713122063677227050) (lf 110511187435657)) (node (lf 59926403964941) (lf 1117015865977405536) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 112155286683692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 950360687585460262) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3342703) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 9150503874056812068880) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 109955995090990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 91268860657676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 954870333587488792) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650796011678) (lf 1116976278525132824) (lf 139650796011678) (lf 139650796011678)) (node (lf 1007643) (lf 131955623329876) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 129752305074196) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3358995) (lf 17181769832) (lf 4630814725)) (node (lf 57727649128485) (lf 16644595832) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 8855355976573503766558) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 9372062995410194464846) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3539273) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 61027123585067) (lf 7379409277394614468624) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 918834384642424876) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 1062965523287736382) (lf 16175177933) (lf 16175177933))) (node (node (lf 114908697043081) (lf 3473785) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 9371657641756916432920) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 1080987063388209198) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 8707601870102859120652) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595979) (lf 918841536971112478) (lf 2080595979) (lf 2080595979)) (node (lf 46734412161093) (lf 7822338305145354944536) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 9150503894947532996662) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 93469628776486) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 7010555471708161441828) (lf 2617368583)) (node (lf 97318121808009) (lf 131954482479162) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 112161460944936) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 11006533668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 3473749) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446959) (lf 1143993478645383184) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 1117002666804314156) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 97865662087176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 878288798419763216) (lf 46730922074131) (lf 46730922074131)) (node (lf 136351858475160) (lf 1080947480969183256) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777753) (lf 14227767354) (lf 1777753) (lf 1777753)) (node (lf 16712114389) (lf 1153029266142167052) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572064459407374) (lf 1335340) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 9150341752166807830558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564909264) (lf 1080976068271767610) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884494345342271550) (lf 127554758180906) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 79790579942186610048679940) (lf 3522863) (lf 8781587019075087368230) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 1080973874818842696) (lf 58827831877675) (lf 58827831877675)) (node (lf 61028197523471) (lf 954855485616947240) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579048063176) (lf 14161576004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 131953274978448) (lf 139647641436176) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609906966672) (lf 1117024657037197356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 7010528434717234380808) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 878288798956634136) (lf 2080563219) (lf 2080563219)) (node (lf 35738356146207) (lf 109961363914776) (lf 35738356146207) (lf 35738356146207)) (node (lf 16711950553) (lf 123158724870216) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 8781397854696597929998) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351717) (lf 109964249595950) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 100066161770526) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 1080973869248479296) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 114361155321906) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 127556503011396) (lf 1335443)) (node (lf 8486322021408760414342) (lf 13691805772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 1116979577060016158) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 9150503904843137646664) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 8707718983484380266544) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1144050657881211000) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 12214255660) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 828755796300333098) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035244958226898321416) (lf 3457393) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015777091763) (lf 9150666003643397701648) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109380) (lf 131948912001070) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347121) (lf 104463000387596) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 927825091357048856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 136354475212896) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360920) (lf 93469494558756) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 17181818990) (lf 13221568645)) (node (lf 57727649128457) (lf 17047249022) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 9150666011339979096094) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 9372063014101892137072) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3490125) (lf 8781695128555888640080) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 756683906530738192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750363153) (lf 1144014369366392876) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 140751650029648) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136281) (lf 7379454317788934766616) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 109963377180726) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 6789167508031340363788) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 1116999920575774750) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 9150512885654113337368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 9372062982216054931510) (lf 1826975) (lf 1826975)) (node (lf 16846332141) (lf 107763280150566) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 8707718976887310499876) (lf 10134610055)) (node (lf 128104447385737) (lf 109962102112320) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 131952670539816) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 14161330214) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 954842291477266448) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 1008918473160097836) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 114358336749576) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039678052057092) (lf 107212047761424) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576115755) (lf 819738698689396760) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 17046683706) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 81373390077966) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 10939220012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912860231) (lf 86865311268894) (lf 6912860231) (lf 6912860231)) (node (lf 942147) (lf 1117005965339246650) (lf 942147) (lf 942147)) (node (lf 140204578824383) (lf 17181261866) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79791760605869320014209030) (lf 3309875) (lf 7674638261661448142890) (lf 79791760605869320014209030)) (node (lf 90068884532266470469812234) (lf 954875282128011340) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 7822320299542938452008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579047833768) (lf 15839420524) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 1080943082922786832) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 475182) (lf 942163) (lf 942163)) (node (lf 13577312605488510992464) (lf 1153014972222357512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 107212584615960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148511) (lf 123155503644696) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711884953) (lf 113263388508236) (lf 16711884953) (lf 16711884953)) (node (lf 17114783927) (lf 1153022669206519822) (lf 17114783927) (lf 17114783927))) (node (node (lf 92370051022980) (lf 131954482479150) (lf 92370051022980) (lf 92370051022980)) (node (lf 57730333745221) (lf 112160789856286) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 954875276826345536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564758855909600) (lf 17181327410) (lf 1157564758855909600) (lf 1157564758855909600)))))))
set_option maxRecDepth 524288 in
private def p33766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171a8fbc375235346a48d95185a30a250a8e3c5b103721714475894502e60e0c8e351c9a392213a8ddc5070f6a1d02292c5030a49215e42b91bb074547d62818522a3e70f1428f51f181b2133c2198468a3df05ec8cf51ed9132463c0e951eb85ea3f8a8f4c18f21a5479e281851ea3cb23d447951e38d161c1c44451e1829e0c2a8efd0ed033947760b9919e814f0fa42aa40a5814a001c05347b78cce1eda8edc3390749476635e8702a3af14b42e351d58c860cd43d351d380e2101a8e8c2d70749473e3f887730b7a1d3c3aa87af0fc2473636b86db0bfd472e2bf81aca38b16d48e251c9928a23aa8cdc5b52335471e42781d0a38b171c47589452337213c4a1919aa32b15fc8ca4bd7831a2f5a8e1c1c301ee07728e0d0d5237f0e848dec8f3237723d444c51b98af619bc3d351b791d646d64a28942a36716d43b783750fa546c647590d4a35f16d43b7838d0fa546b62b285c6a3571f4c8d4c943128a469e44883a0a34b059c0b18022a31b16e48c651a38b72174a8d0c3e50851467e2db836d037207428cec40b11ab2354457c941115d466e0e885370fa546362bb918ca333060c0d651978c661f823dbc7730b7a197c2ff87b70dae1f828cac1870359464e0758124a3231d3c3aa85fea31f23d442b518d8ff2174a8c5c8f311ea24e28c4c3a1230f213c8c2c945112144c62dc9130a30715bc2905181878a14828bfc3450ad6067a320c0b50dd918fe320863f0aa945be3bf87e2a21f07c4320910e925707c4495832d0aaa19048b7492b83e2086c1aa8775125545f62fc85ed00b608728bdc939109723d442551798c2e19e2079c0af01e545de30d840d0cf9222630b86ba851307cc144427b83ce0d7c14a827a851302d414448878e4a0bd2348c6910509219638d86170c6e093433c45d983ce221c444893d122a219442f8211041e176400081faa29b07d48a651758c6e09348a951738eee45c62bd86750f4945be033821c914f23a4453516da296216a0fec1e703f945ae22f85a8a2d30e1c5fd516787d2008a8b2c3ab0a220f028b1c56f0aa9443e033821e925719042aa480f8092443a3d4c80f12551e863d085410f51458630e9148900320040024805900a00128afc7c301652496492893f12010f661d7846507b145761d586110a220f0a864c1ef2191456e22e85a890f724f443d484d833e204e409884c92531d2c0af887d901a24a2437c87d125a21ba102c1ef0c3a08128acc1ef0409455e1d783d8a2ab019c2aa4927914a202648a89269007052439b81ed113e2294401880910f620f449383070e920cfc0ae41ff83de010c0ff515380c208728a8c627040307bc100514f8bc2219c49f88faa29b053c89d490f901e243a8a5c93d10c921e61d88063091e18ec1f7427b8d0a09ea346c68d0d1e16a239cc865127a21e2103c1ef0c4e1ce4103800b061d45260f78206a26707bc8995147875e012c31483d4907f0ebc025862907ad14962b88524901b203441f514583de1874100486d927a21b28a1c43708d5450600983e902de15f4214513f921a20864748820a27b15bc29148a3925a228a89dc739062144e60f781fe840707bc025862904052176496885ca26f183c01981fca26b1a6c0608288a2670c2c186800b0bce081a898c56d0ba144be0f580570562084a896c82d2257251442751298c421f32086c53910a624d446e410b821600440864b87867a0d1c5c34f0780e235ea77ec0530c5e084a623cc470ca2335a77bc53d0a763b2e0df80c10b513b2629e853b017202f42d4428b8d220a2a763cec91d8e3b2c15a8efc9d8f0af415b8ec69d933bdc76482b91e0d449e3b1879118630e945eac933126a22525e9cbd517a630cc3278c30a24b24dc891c921116544862dc857509d6174288fcb2d1666193459a511d97fa30243268c06987f005c003862507ad2f5e07d911297ab30fc5eb864d17a930fe3288653187d1a06391867f8d02178c33f511b8e520bea88cc2ed05aa2daa776c5b90a0615b42aa4225845e089477651178b7215dc3fe85d2a22b004c003816f0395444e0dd81dca1f316ec87c440d882e10342aa51118d320a1a3c1c6930dc91cee2aa85a90e7617fc3db87828857070c0114425885614fc212510f875e147431283d8a21b07bc31482068d271a5434985a8a21710e42d48693093106be2be81aea21306f40df8022a20f15f40d8465d9282235232dc65d0bb2196a882c1c30185440e217844ea20310ec24c50ff9f5209547f348cb9e2a095478d48119022232a87dc5750b72134487d87dd0b9d43f62ba84d107ca43dc87d8429087218cc33986e68a6314dc29887d2a1f716e426890f987ca125a87bc3e50b72134424950f58b7213742e750f38866119a878c73f06211bb634b828a8dd71bb42f686eaa1df16dc2b58173068a07540cf90ed909e251442250eb869e15fc0d850e98b6e06e43d681d321cf1f4c42b88f5129906ce3c085fe835306cc2a181a8a1cb02fc14446878c5a1a1c36a50e3831207040f246b98c3219da358c6b10d7217fa870c09b084d437e51b8a350bfd43762b5833f0f1d436e1b990cea1b305a486bc1ab035a02541aa50d58b6215642d585c6a1a706ec0ef50d1970635b419c8d4aa19f05ec0e850cd8b62130c2b285ca816702cc05b85a8a19717e42f290c9808e081a0fcc1e703f1) (ReplayFast.packedGroup 6 0x12978c76324971eb40dc924aa5df18bc10ac1e90429170e2d885c2a5db05ec0e8c5b703a14bae2b285c58b6217128f9c56f23e54ba60dd818303bd1f5e2da87d6a1bb1d9c86e50db8b6e436a3bec5bd0ef9480e2dc9202a52715fc94952e78ff6484a94dc57d25354b961a79194a3c307d48f051838a06460a908c5bd2421457601a915ca2e70d348b9515383e2454a320c1f30c812f5e2df8bd6a22716fc889513b83ea44ea888c1f3222144062dd9100a1e307d487843d1875e0f421ebc3af07ad1d062838740a1cb07cc87241538a12054a10fc1f1043d08860f88220850707cc14145d58b7217522e8c5b90ba108760f8821c843707c410d421983e20862293c5030a4d14862818520887f0ecc21f43d3875e0f4a1eac3af07a9124e2dd84928baf16e42eb43ef87620fba142c1f305090a1e0f98286892b16ec24a44918b76124224cc5bb09311fa62de87e88fc316f43f047e58b7a1f92188c1f506210c3e0fa830e861707d4185430d83ea0c32875c18721d5078e2df81e283bb16fc0ee41df8b7e077a0f0c5bf03c11f8e2de87e28fcf16f43f3520b8aea482a92dc7af24b546ee3bc91baa2eb07c48ba513583e644d287ac57521e9438e2df90e2a5c7035c06992e1804646940c081aa80e712d403952df807e11a296ec059007e0272333c7a30f42497c3b88666a5b705540e541e58b7e079296cc5710eae1e8a869c5bf21a54b5e1f38554a5ab16fc5eb80d30252008c0c49112a5a703640e552d1839e165423d52cf87ca135421452cd885e1132965c01302dd4b263d9926307a94b1e219846aa58b15ec3fb92c38cde1e7a960d2250f1d47a62de839123d149760ba831ca32f140c3ad925c8efb1df48cb47538eb61d4c8e652bf81ae05b40e552bd8d5e488a95dc0d300454ae62dd83e50aa94ade4468850a38716fc8e152b5876a108a905c5b909ba1742175c2eb0e0522fe47a88be91ab16e490548af87ba440c20388af117522ce46a840481f7248429988b3081103de07b80fb0045171e2d885c6a56713b404b81ab0aa210a2958c56b068e01d432992af833e45ec3c852ad8996119a955c5b702e6074248fc5bd112a225c49a89211266247c3c887030ebe1af43f052a9894a4a12953c15523e94a96296884ea54746141cf52a191220e8a3d9c7b30f6217fa458c93511614a7e9008198a53b1acc94e4847908e24d444a83a0a53b1abc2ff529b8306025c0d5523d8b6a1eb491e45d38b721fec2e952998f2224bc4a1c9450b6a250c3e944138eee15fc7f48e67082643aa94bc7ad0b6a0e043b787d2a38b471494ac52d0a56439a949c777069e1e9a909c5b924254a462de86df0fc21f943bf8392867b0cf4947c7670f2101ce3298073076e102a8b7c5bf072245ba946c5bf0dbe03fc3f0854f092d22b646188ac8a2b13f428a451f8b7e15e42e943c98a3e47cc1e486baa51703c4654523b8b6e48ea427c5b7074a224444a8945126a213c49981d10a6e1e42944c34307494a1e327865319a94a161ee8408a507230c41652818e0a24cc49a891c8a4715c4291527f8eae32aa92ac7eb0ee61e8a921c37b0ec60d0c2db81730ad64954921480b800a23a440551ad8b6e46b2376c1f30dd949f60b9819ca19f16dc1c690cea4f706a493cc1ab030e0d5293bc551035549a68918848913b1e443619269126d20d644e88349deb0d045a54eef9e1e3bbc1158ef491872514461527385d20b9c569428b8b6a1d8c93941a183e60a2a0ccc1a10a5a066293ac7fb0b9d49ce36287030fae46d448c52718ee61fac8e7879f23761eda937c19d24db47fc44a45238a06148a8f9c50323e546062819180a4d723dc44d83a6a4d31c0c933c921123d49962a185530f45498e35b87cca4c316a43e692070d6e10fa92fc7750cbe1e7a92ec3c90a3d496e2de87eb0ee61f8a291c7570a4549663fb8730a4af22441d24877913a21da92ac945112224bc42283a50f2208fc0cf525391360e92928c4d321f1493e4a58875924221d28c4c5b7231149361b681730742461c8cf51ed8b6e0b5407491ed0745492e1c390e78b6a439a917d22f0f1d46ae2da91aaa49319342045247886616a2209c4130aa949163a985fea487213c4a181d10b2e1f4a873d0e703a149060b481870ae606b291fc64d0e0548f63b1836f235548ee0e89239a30e0e9291bc489021548d68c283a2a467025c8835231a212072a917c65d126148b606c8144a457023c0418022a45316fc0dd81dd17ae03dc09891a5035544f6281913c911b2504446522780720372441c945110548968da892e91b7251446d8538a4471de43be85fea35f165c8d752218e861e3a2e7c5b909d215d42e7489b913a226a90fc2d5074948761aa900ea437252c464c9211191486606c92178d6e139c235521580e2067a909c4ef0ba948463f785d2a41f159c906c64d0f21170e2b084bd0b85125e26d8496a417138c2e746678cce481c2ff520980e2066a903c6af0f661f328ebc561097e1712479c8911132251447a884f11e6475c0e8520586f616d436282d7074622444a2884f1286074429b87d6a35b46b40b988f703a2216644e8858a40713942e84885926a2212900c8ef23ff24d442351fd8eea1dc42ff519b87421eb40dc8891128a466a8fdc165004546268c481d0a3f3224444c894511ea213c47981d10b12)) (q (ReplayFast.packedGroup 6 0x4fc6332866d0bfd237e46f88a7077d4dfe075937f08f94fbe33a87a6a7db03ac0e7537583724dd29f5c6710f411b8637186e10bfd4fa631083d4a7bf1f843f186bd06ce4f7c23f53e7838604040ee53e58c9a159c3b185b5085e0f743618479118e23249e6894b0b1e1f429f1c3ef0aa94bee0bd92faa7c303ac9935349918e25249a453cd91ca22c441b8791081205c419a93cca7bf233442c81d2a7bb201c49c53db8ede20dc4a453d98f5e15cc8fa87530fc2154c95e81ab035a099c130872ca7af24e49ead1e50b8d4f4e7468554a7a31adc35983d4a79f23943c753cd80d606c29e5c18703614f261f284908d631ac43d987cca78f06140d553c5812e06a295ec6b325794ea627393a8a78715042a981aaa7831adc2738734a77f01141e953bd8aa606b29ddc5a508d54ee607581d2a76f0f7486c53b58afe19c41a887a6a76716ac2ac84b1076e4c3a9d8c0fd00454ebe02483d6a75b03648f8843327570f5c310846a8ccf1fdc33353a981b211aa9d3c78920110cf6329833ca1e7133487953a58fe24e8e3b987a6a743037c4a2539f86a24e7604a81a8a737060c8e18bd723494e663f587af272f1dcc3f0539588fe045c38153938cd617fa8ecc0df022e476424c53918c52455a98bc3b5262d450e35b84df01aa450a9c7c55303614e3646488f0a717060c0d85389893e43629c3c3b5084d4e161bf938383724bb2970c18525c14e06361847f08fa14d49bfc595039d48a60c19228a6fb1a2c35d537b8722077a9bcc8c912961f5a8cec3b70b5e467428a537781d623ea917d22f0a2d4dd61c392aaa6e701141ea53719176197422a851526df031496d536d8b6a05d43b78807129a1f4299fd33f12954dae23c921b0fa14da68ff892ca6cf040c8895365816203729b1c3dd01d64d7c4965361831e444a9afc8b108114d764588406a6b71d0c2895359831e1dfc1c8832ea6af1dfc1c887e8a6ab19d433583d4a5f706e497d535381da3df29a8c7e30fc20d9c35e81d508fa029e464885480bf017c053534f8d8a1f529a6c5370f1d4d2e3218426a69311e49a3c5930fa14d162cb87d2a68702cc06e51afa25646d4867d1af219d4d062b685d6a67f232423e533d8ec61f4299dd32922f64a3a99cc03b013d4cae06a932aa66f02ec376492d90a6231c49653358a6a101a999c03901ba004404f53318f5a4cbe3b187d2a54f1d0c953448d8d26123421f528f867e4a3a996c3e509254cae21b8468a65305d419f819ea64f0f7423d53258caa237448053238b2611ea0c8c03f07a5062e0c8818aa64315dc3fe85d6a63f44ac47585c68d6b0bc406c8145010a024435a51fb8f8616a235ac43301b247c4884846b0282072c35a80f923f60f5a98ec0d924614c6604c9318a63746dc2e353198af619d496753178a2a197447685c6a62b486c23c5313876e145422688bd11ad4c165eb812d01a6035c982531188fe486c3ea530f8a2a1974986c8ed0b8922ce2d783b7116614522ccc59912994c2e23c86ff261320444915307826e48c2924c3dd24914c1688993038312008a980c62507a94bfe2198490a5fb15dc2e852fb8f5a0dfc87352f9885e11ea97bc59508f54bd60c481529017202c46f52f387c6237a948c7ef25214ad642888530cba20dc28a83db25694b461fc88daa28323948a091f9076a1d0c29352b380964432948c77f251b1ebc3f15273a316172a8fcc64d0f25475e89591c791d6172a8a0c8b111ca193420285330f2144de36f910b8f5e1f82874c7530fc1436621784789dfb230c23c4b8780920f524a2c43309252506362838b0fad24fe36184789043186c1e840d19042034249ec7770f4920164028816926b0f942104933807600fc290418b8316008a45cc44d08f2230c45c4413830e104a496c5b325a10f2628183c8924315cc86c4917a51a4a4248ac5b123f123ce2d888f29223001c8a049098afa4aca039c55b00e5241e2b291c68f6f1fc43db49058b76442a47ec043221923ee1c390e891f30b6c93944978b76125a47ac5b123ad1a460f98690845b0d0c5c34225845a0892474c2331df9079e0f3913683a716dc0e9420f83d2083a2e5c5b10b950c1e0f68306861307b4184430583da0c12109c1e9042508460f4821084fb07ac13e427f83d609fa140c1eb05010efe1d583be87830eac1e043c387560f0a28cc4fd0a3111ee2d9847a8a2f13f428b451389fa144a2e4c5b10b911f4e2da87d283af16dc0eb41cf8b6e073a0eac5b703a91f562da87d48fa316d43e847d98b6a1f62240c5b3090111fe2d9847e88f316cc23c447d8b6611f20fdc1e703f5166647a8598900f23d4403483391ea20ca45ac8f511692066496881891bb24fc46e4805927e2012450c93f114120ee49f883a91cf24fc484468992421a2245ec921117920c64908830906f24d441b48e5926a24ca455c941115522ee4a088ba90e32504438414d928a0532445c945111521ce4a28872911f223c48b48e3911e2412454c88f11510f8e47483e2905323a4414481b91d2206a0bfc91502fd20f648a883c8bc324f42f04801927a2002470c93d1221209649e88248d13241c34445e191f2178246fc8fd0bc1237647d85e08b33239c2cc48ab91ca166229cc8df0a71210e4718538906f237429c480791c214e21f1c8ab07c505fe421817e829b20dc0a64005900e) (ReplayFast.packedGroup 6 0x4e4e3319392aa6b15e49084c99aa6a32640748ad0aa6b03c40758ac4a35b161c2cb91ac87b3011431083d8aa6733ac3678cfa91d30e0c5f541e983d223a2a98c13505e554be1d291850fad54b60f982870bee008aa94d5291cb954ae05a8282aa5339a41468e64aa4f18740219158aa4b49ac86a552386f60db45cc552188ea2ef2a8fc05b027d547631b821aaa3718dc192821aaa33273c4e6922aaa2f06e4955423f8ace08fa12fc61d04be00f48ac4e718bda1aea730c71b05f9089e72e8e61044e39c2a8ac71922f139367268c2eaa271cdc0a48306a55f05cc95752fb8c7a086a75cc06104312b7669280eb15b93ac61bd838d1a253a9e01d80a09ca3016c10c4e4f80b618dc10e42bb809e01ea155c76f25f50aa61548e4f05560aea727ce4f1d4d0aa67288eb905523ac2a88c6130e6e1d1aa85c37b06ea0dbc60655018b56471274cc38d0702305274ac0532a1539361bf8dcc85770af415d8e4d2a023a52727c2ad054e393ca808e98aa1f014c10a550d80b6008a638c37b18e1542e31882128e271c4c37555098b92172c2c2852908f550162ac940498fb111463e55078cae5416471886aaa07016408351538c7a454aa80c5bb0b7e02ec030810ea9ff15e48d154fd870606e4a7b47398afe1e9a0fcc385071e2f7a017c02f03f10bbe02b862f054a0bbc39c8212a9f701ec454881ca9f315e490154f781d612b48eb81d2a9eb1b3c3ea54f387ba129423d54f18d8e12ac23e4a7f950229fc01154ef8ae21d5c8f354ed876e12cc85c46dd8dba0fac248510582024412a75c41b0c3600fc1eb54e98ac212942e254e78ac2172a9a7c7ad269d539629485350b8a47240e854e389561b0c94387d10a5614cc2e2938d08f14a1e4a5894d1192479423c85290b89440e361893f0ede4de2821c573011e05ac0d54ef182d215cc29091f50c4a4afc0e592d301a60f5404b92e1035519ae33587a49dd705a42904ee9a4ce23c211fc4b1220508de62f864d18a908ae1158237045e08fc774422b9dd608f41158ef09dd7410c7754fc39dc23f0c1148fac988f31149438c4719ed538601d80a2a9bf04ac09c8492a9bb158c25b9434a9b71c1c8bc54d9952e193453a54d79516535453b84b714dd535625e84b115092a2e54a8a75094e2a2aa69c83511ed506e2ac941aa253132c2eb475b8eb644a48f354d1a07a0a5c7ef54cf84e63f7a8c5d18b0f21533668582731ab1532e34b8284a9930a547cb50438466410aa63c2572271531631190c8a987188c10054c18ada468aa5fc5630b8d52f6359875b0f9952ee23e94b98b0a1712a5bc155230152d63399426a96716b42e254b18b5a12dc2e254af8206040401154ad9206195aa55c1f103de09a2a54c0470a4d529e604876717ed5296023804b0a41528e2f885f70dd15286048826900860512a17c17b0ece158c1c6942f2817502c2e350e98ea643a4398549f89be1adc39a50dd91ca47fc86e52738ac612f4939920ca88b5114476549d90aa232442985b7293949a62b5864d00e2067c934840aa93b03ac1ee88370b1a11eaa4bc56b03394ff62b593fca1431b1485050dd8ad6525c86e549b8b2611e2a4cc8e5241d525e953819ca92b252c464893ea92715440c684930876008a8c0c56f230151de3218790808301040228520a62b1b3c1ee842f262a1f6207bd47701ed43a63d792bd21d110ae23d88c90a7103de07b947703c607840c6842aa923010ca1f548f81620422a46c0992459522e1728feca45b138491654898aca171a96ac1410286035c96a54878132050a986c22104d1440e1db85ab220622ec98654858f5a5072a41c143027a118c27693bea903150c2a88426a5db5004976547f85364132a3ecbff093e3002a3dc5f50eb9516e04c945aa8f3472497552bb81ae4aea97ac1c125e951de0c490d2a8eb206c4815473893e51c6217847ca8df1b0c3eb5303831a4c0a49fc4b3085e0f7449f546d89b217525d6c55d0ace2eb269ac6c71a694f769ee8790a8d71af43f054699b4a19346be546791ca1e42a32c4e50ba9518e0358422a8c306f421f85a8a8bf19345c0545d885e230c23e545b8ce613b421252cb800e4b2aa2cc04728af189c8a454558c9a0a2aa29c009003205ba8efc17323be4aaaa28c04922ad513e3eb92250f2151362c385c6a8971f5c8db85c4883b16bc28b4411883a10442aa54498b56145aa23c4b32339511645d8452a8870b6438054418ede5076a0e85c4a87f188c8a4543d8ec61d9c57c543b82ea0672a1cc14f02dd50de1db8514a86b1e3c8c5d18b0b8936f63b187671b7950ce2b588e523fe1e4429b819ca863135c2ea542f8b12161c873542d89c61752a15c575234550a620090249d8b3c44762811b1ecd509e1f284d30851509626185c8a8470dcc0bd9421922a0e82a0fc09b0696061c88343cb879605b48c150f38d6e43caa0ec94311d5506e8e49404a8331adc23354178af619bc21054158012027a989c55b2625504e36287d6a8230b643628702a81f0e3c648540d8f5a0e143e9540ba35e23aaa04c3b30b51501e8f290d4a7f70e3c9fd54058b561712a01c6df092150068e490d4a7ff0b640748124a7fb01c4326933aa69f0e149a753fb81d207529fcc37f037223ac89592eca7ef030414353f58706074a867c949219d47160dc83870f5a47129f9c0432291))) (q (q (ReplayFast.packedGroup 6 0x193c11b562ba01258a67cb81971dc5589e0b993ecac4b1dfc3f356238a7a16a2b10c61f0c42149a713c55d0ace389a943c42f093e1b3c94387d6ac3f1dec2ff53b1893e52ca07cc0f9276152b6a568d58ac1744f4b0550cf90a6433ab0ec7631b61586e25a83dd2bc152b61c18d0a84df09bc0a294910e690eb61d694acac3316b42e356178706545ab0ac4b109722ba2b02c38726612abe5578b992c0a2dba910c3352441584e9cd929aac2303fc889560fa83e49e2b06c05b0141582e8a38526ac1312e4a5956078e86562e2b9958aac0b06e4b01c0e903a509b62b5819f0f2201ac321826cac0309cc1b243c98ade0f22affc5ad291157f61c39484a4034804a4455fb8b2e074aafcc1692b6e24ce49981aaabef499c44b55f5868a2ddaa85c2d705c62d226d8c1732495308632693cc85df0dcc1b68db084ff542c1778c20836f03a425d82d706ee57ac1d2852d0a6e05ec0bc8891112a225c895887311ca20c40e98791241e048c09281b70c9e191406680cb00fa20548a5886d2a1e0b1415f86bf04fd57ce36395ed26121c02af8c2d70ec657be36283792a5d57b63639470a1fb15d487e84d107ca56940038009020957ae07483772bd348e40ea55e78ebe51aaaf2c37b128614b489352a583720db495295d8abc723e41708c44abc310bc07581cf2bbf029c23d5281a5021e42aeec2e905c63112ae9d12b236a574aaedc37b2312165c8d555d983720db491d55d786220cca776c78107d63bb2aeac16502da008a4a1c76306f60e9491d88910b2e250aae9c37b2ba34cbc2cb92aaab9f0dbc951957ca1db0db40b9951721da45faae6d12b236a074c2cb932eab9715ac1a28790a55f15ac95755c98372571e1b69578ab8b12ec06686a108aa1c1445fc8bf12454a363f7928cab0f10bc1ee9586ab871d9c3b18db2ab830a1c2f29148ab7f0ec42828554a8c300642849460ab7b1a8438055bb8bd617cc33b94aaab7316f428187af016539c68bc86171ce156de77585732602562a970c54325c1435e2a085530efe435aadac53b0a9206aaad9c5e50bda19f2ad8c18102a556be29d854903594ef62a093bca4f315f404b9279278956b6a6182010c4e1f32ad5c1bf0876030aad4c1f503e20cc293bc53f24ed569e1f48068aacf0dec1b78bf8aab3025cab3955885df0db417755a58852108c30d9156ab1f15ccac755a380b200e405055a18afa06ac0d6809b06a9567e2be8eeb02d210540d5559d8ba613d42e84efd89fa16bc455489d8d8601fc38185291dfa2462040d47126121c0a03fc7631139000603f800101011e363c6852b0f25566e259864d233956668da957cab2f1d8cacac6c30fae486ca3850439dd6562c8219300ab27061c04a834b036126b64d689af004556460c2808b0355563e77581692b1618940e5804107a956363e3958aa60f15e42e8808f01064c1aac5c16923e956262d483b3087e4984a3dc5e528f54cb626a932cab0f1d8c3d686c326d55616171839eab0715d426885d0ab0314fc2e854a18d861284380548789da521a8a7c737229e084aa23c2e1073d4cee2da91b511b6163c997510d89b2174429f8543092616940ee4c138b5e50da59fc64f0c9a2cfa177c36906de304a134c673013213b4a2d826929424432117c22f05dd4ca62ad9446a41b1584906528f8ad64cea8cec55b233922ce2ad88b2a3f315848fc51ed86ee47b274cc3751d313ac61c78eb092831dbc4a045018ad64a3a1f1c56b26510536280814c875b0eb41f1556d8b7a55b21b1c62506c5536e31994daa20b10ec88254c7807a531a5d6c56b175902ee05d8282a6f7063c9bd473d8e7a17d42f786e90e7e1fa2987c5590b564c3aabfc56d0a41465e2b79196aafb1eb41b7932eaaf71b0ca4d87d4aaf3215c0e955778b8612f447892670e09458e2819162aaeb12941ee8478aae7140c246c5a9017a1232ab8c05d081e0fba45cc42f117155be21794f2aadb14141d8857f0ee61552a71c7ad29c527d61b5836913e93c061d783b10be217a42b78f00aad715942af8a8caad3289c50f8a2f2766285aab3c5f10bd219f41158678aacb0ebc1d980d909ce11a2ab1c57123cd4ab61d783b3255955862b691e6a9b30ecc2fb83b10be21364a6c555f875e0ec42f885e90aea13ac780c4210846026433c4eef9e023bbc119823d208d55762709546aab70ebc1d980d908d953762f485fb0bee17c486f54d98dce12428acc4e108d141863738498a08b095c8ac4f0f8d8e1b0c5014f019e1e41e411490609de716b4a6e4235a9b22a52115c4ed2a8d08961158f01044a411411a8ef2aab30ebc1d8857d084d555ea409106aaab0e1caa9c7d32aa314dc0e850e18afa0ebc1d8867321c1553e2de8505076254fe3bf953ea7730e1c9dc4a7d899a5062538c49b282e506453e849f096229c253eca7d094a29baa0cc3af07665062775c5731dd555363d785bd2a970ecc2829549837616a2a22c5ad093e10bca229404aa8f0ebc1d880970afa108aaa2c4db20b141ae7a48f4f05223cfa82cc3b30762500a780c22b1e024164114906aa82f0ebc1d89416aa4f0964a9355438372506aaa0c57f0a0a0ec43bb953f830e1552a0dd41b03a154f61669080aa77298c1db8a64aa732a2453d83b7152554de1a29496926b1fc49cb451d89a624d21b1c51d07ad0d861b1859706c1) (ReplayFast.packedGroup 6 0x2e144c28989232e1d8c47d92f10556037c0b8843916e1032e0e79681088204441f8856d019656723adcb8516f61d8c9bb40cb896a159c1f8856d161e2e843d787ef26821d6c5d682ed0c9a57dc3f787af0f0a0cec5b8877f01962d725d6cb0f17012e8625a8b8105da19345c2837b05162d72587c7fb09ae4d02065c7e101d21b8c24486771f09031e2d7855d09fa128c21785b707ba0edc9f088c5118e22ec32e8837089e50dc0bb81790196031cb3348ab8ec616dc0dc83870f5a23ec99780df128e43dc21688aa90430e1c5874439a1ee4ae43bd843888f357b45d081cf104211e45514b918b6e06e41f64479839e44849738bad0f5e1fbc90894c10baa15042ab849b0fc21af45bb92a70c9a2dec21783dd08f2231c4588b9108094a9e5de8bc3085e0f742d783b708f222e4462869d0cba4d6c3e64bada242073c9538bad176a2eac3b1837b09421b0c3eb894b1192436429a92f117152eb60e792a709662dec5b9958717092086410968497230edc5be4821839e4a9c26c946d0fde59d489081cd10420db45d6946b0732404a410c44117162e4432684b310414a0635082e3250151ae25995f4975b0db40e792a728da1fbc8908bad176a55f44a7889b2b0a2d425d6d46d0fde4484b3a8bad0c9a4c2eb248b84a54f4b9c5c04ba1abda073c2208aa522424b9c5cd8ba30c9a12cc9538b9f2cea13644108ba0a54f44845cd92e7174612cc326842f07ba5a545d387af0fde4844953854128d64c2ab4ad12117365a4e2599587171148e60dc836d2472074ab48c57509a2175ab47c4bb01d656529e7c7632afa492c4a4852d279d5a361bd82d501d20e94b45d5cd11211a6e34d843ead130bb41d3568785aa048ab42c1cf15455a0e472934c90430edc41053e1896a10bc9f05681839e2dd2b3ec64d0a0159ee2b691f49ddb14cc86c443988723bb42ff51678762459ab1ec4b5024d586e1bb82c9074957ce1fc8836a8870ddc6884f7f867e34f26e9c82d02492bee25d82d92be5247e2d7864d286e22cc32e85331262483a020c56d008258f23c6c92f241d073e0e7878d068a05ccb3e8173039e0d14934878d1efe1bc42b584411ba61fbc3d7944315f612ec17683a71aa2193448f4afb95f62b2c32684b305c657de48f83a6a8871ebc3f785b9234651b4a608e890a821f849468367294646240da85a90d2610fc00880090036514c06992309ba7374c666864d09661a8417187052bee0e9a7bfcf7f068a05ccb3d52698ec6576a7bfd2e71ab51e362cc81cf839e353a37fc76322424b9c6e085d11b9213649078dc5125e230c49f41cf839e0cfc0dc81731a7a59bc3f787af0efe1f84680966d0d7a1bfc573951710aa499c3c68d6b254e12eca21478da4ea59e46b0961b1ac91bfeb34946d1ad6595c6b241cfacde1ebc3f78173039a1e1437f81cf0f1a2b9c25d92690aea175c2688d65085e03ac9a8877f06ae042c7bf5269897605cc6b092691acd1e366b5927515ce06e40b996812c3635820e7c6ff0fde4d040e796810f1a13446b2478d8fde4d0424d817315ce1e346b056819ad659e46b241cf8fde4d0424d856d0dfe06e40e78ae68dff1ebc3f7856b224259a4a3691a30baa150424d87e10d7a35ac9538d65085e1bfc3268d60a54f1a846515269876e49a20e7c1730ad603acaf081cf0a66214c47291ff0f1e4a9ca4b517b912a0e923c9c79322f645fab3fc37b06ee3482b3ed1212cf72b94b2e8cfea55f12ec06686a108a52126896812290434074410902681f74abc07d8848acf31fd4a1856778efe1f822e7c7f50b9d59c6b388d4e8f1b49a43c683b50e8655823c6c56b00e219340cf917b0f1959d626c9130ace744acb38d66d2a2d59be0b98d4f25e235bab36cd4f2cd70e0c68056698fea484ab33c005107a056ab32c76706761e3ab31c6170ced5986174864f2549597e0bd91889dfb10bc77e4dab86da36aa69bc2d705c6326a626d65f1a6e0ba4626565f859e0b5c645493b989a0b24622406980d2008a156c37b0ec624bc49d912b236a226c3eb932f074a0ab4afd51a786f657448d3565d85aa57aaae8d12b236a5742b2dc8c3090157b6af68d58acb319342598702abdb35a45bf8599868a49321f6c7ad0b3255f207ec4a101e257b2034c18b042e021407e83ed00d1595e25080f103ae029caf653f78dda4fdc0df85a8923b026421446ff8dfe4c2c48e853328cd385670a8dc706f637a270ac36d070e38526d5c3731b55458e0c59162acab17a42f8867688770ecc21d91a4aca700742d48741087a4fc2830c5f1076217dc1d99060aca3194c6bb564f8b26113aae2c0590209476617295c4961f0edc259864d0aba16dc0dc87ad265e251c4a4894b129a3bf44589267231e10b4202840b07b614d48ec81d695bf2c3ca2a8ade95fb2c3c57e864d2c9101fe327807eac9b012c9c8564b80e23b9ab24c7630f5a0e1c94c50cf91ca433c6d556478d421c12b22c41f0cfd54f613986a12a79590e0a78310ac8335646d0961d16fd58fe2f585f90d75086610c821b00ca18fab1ec56d23ea4c04abf563b8d420b940668f4ca2c70fa48b15639a26a16a222ac56f23cd1146228858508a958de32690c0ac6b193c63f5225a44a483a11bc6f1046d58ce6ac81b91a1652b4b0056318c524322b17c4850b5102361f4808d084d58b6075847a846f)) (q (ReplayFast.packedGroup 6 0x13bc03f823708724f9432696491aa910e606584770af217440db84eb09b201fc2d784fd1ae610bc5c88d50846f16bc27e8d8f085e2e446ad407f819611dc87b85790ba206dc27784d909d601fc2ae84fd0b6e36946be864d161e35346c981710ece42ca0dbc07f0aba032c23b94ff036e1d6c3fd823721fa10e417689311a7d1d6e0db90f7019611dc2bc8af70ba61d6c6d241b780fe43dc2d784fd08ee49d4ac181b7046e3e14576842f17222b927c2c37b0ec60bb4b47894302f6350a11bcaf32d1a34320dbcda51b262bdc6a680eb05da0dcc0bd95e880ff43dc2ae80cb08ee15e42e8849b030e01fc27584d92b2613bc0db8237161e1d8c1bd96490f2224bc8da87d70d863552587c5790ba213ac2ae849b1afa28ec51f8f84836f15746bc8da51b1e317c1db876307ba194c20291250f2101fe87b855d019611dc58781b715ee01fc87ecae90c9a5924572407f8af2174424d941f2b062af457682e900fd06de58790f7036e1d6c21c95f11a051d6e87b8d7d0eb6357a0dbc2ed08ee032ca0f9583036e1d8c1bd968f2bca193c62c41b785da032c0c98d9301d648e40db8d10961f43ec57980cb08ee43dc87d81870a1615e422090fd1af236941db8b0f18be0d2c0d6900302ce0f4a87ed41f2b06317c6d28d8f05ce0dec075968b251143ee06584770ff653fa87bc4772a6a032a859c3dd27b93e1648f8155260e06aa764c0e91a052e8692988d888ef11dc6b48d0b1ab2235e0dc91ec917b0d2c62e4513896a1d8c2d783b70a26234c46b88bd225646d4ae6912302261f4c20385970a6a074245ec8d311ae46d445e964f0fa52c3e17386532bc924c60bd8942916b1e0496b48ab86860cec633447795e222ac06584410f0a35a445a857d012e2e845e1927902aa059c62e8d9512460d0c27e855d0b5e36344988d4706aa1d9c1b9817b246648bc2a9874316de367465684771ab124c60658785088222d45d09279012e2f0c2be8167124636346b48c5d06861dfc65682db12622c3c6ac49319b2a16bc2ae81550882224c44b865d24ce145c3a18b6f126236725b7c7af0fda2dbc3f087070f992f0e0b492789743032c45a80970afa35a42208785283e28ac6a3833b06e605ec2248ba102ce248c6c68bc31b3a35640dc96571a1511de0dc84a10b6e56141718891112e44ac46d926703ae11dcade4bc38ce62dba5d0d41f1a8e05ec1b98a2f1456025c2be95910a5e32b46ac92e31b3a06e40e595850b4a224489581d701be4cb46c680f11a1511262be8169079656442244b6f8f5e2e82498c64f0942591a224ceeb075e112245acd690f5e032c45a815502d2389c6bb8d95076e16bc28a865d12622dbc62e83430ca61e442998f8511652dbe06588b502d236542d78e2702aa35dc1db85150cba24c446988c309fa1104ab4816707a6058c6b487af0b6e02545b78d470ece0cec0bd8791241e236c6ce83f90fda3c325b7c0951aee28ac22095931a162dbc0348d8d085e0f7424e80f108f52dbe0698ec91dee56ac09f813d05e213c245acd69019622d43c28441039a032c5b78e271ad21ebc6bb90d7195a35646ca83b7178611e462e865305b62c3c44a88e511621e4429984051f0b12cc24e8d9d1b1a3e0e3f689169787351c5d687671b3a1934259928096df435c5b74bad8f5e1fb45b44ba189da1fb42129451101e1acc3e64b6f8f5e15cc821958d030e2da61c987e296cf0cd419d9233030e351a587c36d073d2abe069810e915722ac6b4492387ca1354ad2491baafa4614ac248b5866a0d0c9ce8c5c915736846568d590f5a55f44a3888d2c6506be0c3809b069606ba297d2790ce6242223cc34b273911268848ef087db061cafc40cbabda073c23c968107da032c5b9844906762dc41b681b90a5e1fbc3d7877f0fc21af44558b770aea175c2688b7b01d62eb2455cbb116d615d407485d703a6126c2688855177a2324a3844498a5e11245c082ed24725764074817b16bd11263bf9119251a48e406f80e901d62d9487d8b668197073cb4080cb07da2dcc224833b16e2112419d84b5115644641b681b90fde1ebc3bf87e10d7a2e04b2c89191236248c895865d116a467c0e9853501d23e145b448ab8fde1ebc08881cd2cf22dc43bf8b5d02161f8416a80e91f061c5c7be4449889248e40748b5c88930b545ae43ed81965a040e783ed08922dca382d24f058514be93a8b76889311243828343155e1d8c97888fb0a5e03a40758b7d0b5e2d944558b66955f0db45e58bb5168e0bb425d8111039a11045578b6f10aa03a4464883101fa04945e0806b21f91c1638291192b9d1c165e582ed247203a45b74449a4ea2ed43b18b0f11f510e6176864d2bc90fb61f681cf16e50fb625a856701965a040e785b7037210e45d08b852afa4bc44a38949129614bc29a865d1162499c7c28bc305da19343828405088611241f64f858ace16bc1db85130f1210125d0c4b50ace1d6c5e58bc30ec655f497895cf076e23ec4a48535022e4d723adc2ed0b9f19349524439ad0212d40e7875b0ff60db40e684d7073242ca065d681039e032c21c8ba116ee2dec2e780eb17022dcc5d6c1b906da074c42a88c901fa2d725d0c43901965a040e78b77170a2dec93a876306f65a3c5c044398196073c21c87ef268213445bb4b0f81d22d9221cc0cb039e2dcc2b6850316ee) (q (ReplayFast.packedGroup 6 0x402c87c86f72a41519e1b683a5286b542c5c04aaf80be2aba6f1c3431671347642c894f1a39348647591b51a3b55f45c24d1b85e2521a4cac0df0766260499680f11329085e10b95a69a33193c174870296372ebc1a2924d1c760d140b98563163659fc69089152c36333258dc34502e6158c3c28269286a5224aff90d50b1234641bb8b1b23be375ca5b8de29a33158ca1a85cb21aa57fc68f84ab1a32347468d9451878a47c2a1ac34511ee226c67f961b28863322134c7af0fda403c1ab835d0efe0bc413483250fc52ebe6bb8b77175e57d4a1a817310a644ac8ff889111d6067caff85cb00d6126c6b880d9028a0b1c1d3544386ee4742a1ac173233e3542a19c7ed0f5e498a5d7c5630ad62eba9eed12311e14f1e19a8790a7730f7424e8406867b3584629833d1a794ede25393ab87ba03c458ec6c716394e1e07e8d00a6ef01fc701535d8ad60cfc3b393dc923b153c2a0867312394d6e219810e928b133c4a2534d8c9a194c63c5341812a0bc40a253078962358296fc5a525be442297cc69d20d60a5c14e907aa5af1b1c16152a791d644acb38433d8ace0cf2944c02b03f54a0606c8140a4f35134997526da75611a2929c37302f648ea927c4e5226148e61cc901a909321240e94ecb9d960a0a498c931074144fe067913f0d5148be16a8124a33b0f342934dab9b56458e1c9901aa24b10cc267846aa23312f48a050fd82aa50ca561c2ed074523e647c95e32bba2b0a87dc1b9277143de17083a28f270d1403a86530f25436e93683a6a16703acae4485785da03acae341d190ae07427c2c49d276d3b261bb80f105ae55e271dc56306f61d8c0b995d3235a31ce4758c7321cd38d61e28eea837b3bc42b981691dd606fc0de83cf004648ac9e34e2b8a8a16a2710c3c50ade459c043842299130f148c0932b1911379e4798d429bbb132cac092fe9a870b5c1d14d3598aa2ba4afa85732b2534ce16b82d515e534c626585d099130f2c8b195d4913b0e8444a889d122931feb32892f127244ac8f290db18e716242e34b918ac650d25b8c4fd0ece05ec8594b1d8e064c2423f4b1b86ee0b5c91d4aab8fea50b2553caa7095e13045d54aa7954e129c5554b198a5a4d32498c93123112c3e0aa927c95fb0ddc67f4adf8a6e519a560caf123da342a51ec4ed0e6928e61ed93869263225444ec52d2d052046408889890430deca21475b86ee2d8237fc33b1a8911de19d834516e110e61a182e707490bee24f92f88197158c19d942280ff032c23b857929fe5634040807f1acd020603f80cb08ee15e42e8849b29fe43eca9a86ff2b1a020426c8d971b3635d49f28d8a810301fc04080cb08ee11042bc85d105f654d4a7f86ff2b1a43ec21c46ff819611dc2bc94ff2b1a032c23b9583224211042bc85d100fe020417d953521f6365c6cd8f8515dd0bee19a833b1a8a3bac0b482fb09d5144e1b683731a7513ae77595b702d200fc0d442fb882a06a2040d0fb00fe032c23b85790ba2126c2208187010257e4a9a82fb046e366c6cb8d752b260dec3268aef05da0a2c68442fb819611dca9a84410af2061c04095f921f601fc17d95930873365c6ba85670c9a13ac57e8b1c85f7032c23b9535088215e40c380812bf243ec03f85d1093653fc3c286811b2e10e417d84d90a261d6c64482e90dfd1d6e2b3964927ca377237fd2a51bcd144e21c8e2118fe38ac21782e9113913ae17692a52bca379a17dc43905f613ac58e8ac106f60ba456f44eb85da3faa21cc64d2c690206065818721f601fc23b85790ba2126c8909583283e567c11b808108722b0458c80c7163510e687d847701964484ac1941f0af217440c3959f00fe08dc040837b0ec65a34698968f1a65020606584772a6a01fc2bc85d10936322458e8e351c760b9c32780eb1a6a020211bc34318b501fe03f90f7019611dc2bc85d1046e43ec21c8d6b1ade34f46b0838d2206353c6b284d910422b9a21cc4772b06448421c423780fe032c23b85790ba2061c11b8335035a06c40aa806b0a2613ac27786fe8a27032c23b81870af208dc19a81b100d606b40aa807f21f6144c37fcd612b3635aa11bc07f0aba032c23b85790ba208dc3ad84eb2b2613bc37f89311ad51d6e11b80cb030e01fc2ae84770af2174424d94ff0ff6144c3ad8155035a0d2c6b58d4f1263592448fc64f0c9a31ca3adc55d1ad6247c6b0451388ee560c21cc0cb08ee53fc03f82370ec61fec6b58ae71aca34041c7968e846f01fc87b8d6e818f10bc174864f113901fe87b80cb08ee15e42e8849b00fe0d0c19d8237018e10e469f851309b213bc6a193e51a91144e03f833b21ee0d0c11b84391a7e032c23b85790ba2031ca7f84410ff62b8c27a8d49104234ea21cc0cb08ee15e42e890f700fe0d0c19d8237018e126c21c84d92b2613bc62c8c5f27ca315221cc0cb08ee01fc19a8579030e06c403581ad02aa174487b8343067608dc063837b093653fc3fd84392b362ba417692a115d20dec76495cc88730dec2ae8d7915e646743c48512818f0cd424d8579032631846a68d7d147228f4ac9818715ee06b40d8815500d6566c8ce8da50f0e135c0638d92846f11dc065912124ea560c0db876306f608dca0f8ae31a925a3c6a1423798b22af4b478c5e836f3184a0f8d4c80ff157406584770af2174424d81b709b2) (ReplayFast.packedGroup 6 0x1fb41f8840307f63b9c812808f075e18943a983d6834f061c48e92e70ace403c0d3902f09ce0e8444c91e50b9601fc64141a79d12100c1fd8ee7204a069cab8855487d30fc41f4491d86da0ddc6254853955e0e823b2c06907e21e14429867f0eca021c03486530ace1e1481b87ff0b8253e403f8343123a5794b2482e91bad24761a18ddb2cc238c2429d2e70eca0d0c03486530ace214c48e8b41254a57946f44b41a5ce0d0c16d8cf52c92331a48ec3430ca6159c48e8b3f909e34741d24adfa7aa226248ec5670ca60d0c16d891c955f462456f889493971d8c48987910b0e4f5a48ecca12c9232ca489c7632531214e3b288208f27011c89c43e98fda1ebc1f44765868601a432983f10f0a1d943c99661254a0b3c686479380d2194c1f887850eca19fc42982e90f25214e034865307e21e1433f8d1f059e1e4e17a8fea8ecb1ebc3f6903707d31df433e86b30c321f32043c069010e0fa43c98765168e1d8c1f892e7168a2cfc3c2867f0b8201fc5a0920309ca14fc8138b3b094e23ec9d08b428ecb1e1403483f1010e4b9c33f83430ec91e4e3c9808725ce0fa4034834502e631843b195d325e224bc9078c6e8f270d1403483f10f0a021c973867f0ecb194c1ae90068d4f0d140b985670b6e1d8cae9837b21ce24bc42292ab0b1e1e448bf95f310a5021e1f4806907e21e1404387ff0cfe40dc3268653191e322c71d8b44810f021c3c283e90d4e0d740e695230da70e6480046a787d201a43c2835d0d4e318471d8c5c8d4f403c0b986f10ace194c92192b10f26401c3b287250e1a1c647f1900b20120b6c16786830c161b4c35388e712250fa6043878506ba01a480787ed07d11bde26793ac87d30fc43c2867f010e0d74803864d0ca6317a043c343068a2ce2034c08700d24484a7c85c100fe35c2156c2ad07d114be3f6921c836f158c0db43e989da1fb4a2d867305e205141ec8734855b13b428185bd0afa025c68d891d296a4d0402f95b9021d06de4488899236a479493c41a3867634fa034c08700d2025c0db807f16ce068c6ac8d831b4248b416395ce83470ab41b681b9036e01fc3c2808700d2025c0e681a307d2360c6a3922d058e494a1f4d41f1b3a598462e42ad9ab206de04380690a5e0ab41f4833506760d0c91981b702e24bc21f4c2ad06da1e142be8097039a0fa41cb901b200239d473987ff06aa08ac2768d1b0ce64d04178891d00be52ac97143e9855a0fa4a0f836d03721bdc2d591c511e6344463086ff859e0e9237bcd9b18b6342416795ce855b0ab419a833b2466061c69d42ef86f60bba156cd350f0a15f404b81cd09da0ab41cb967f200239d473983551a3652d49a0891d155d0ab62b1857d012e07340c3941f24660e64b3f8e751ce63b6c4958fbd1abe33fc6288763055a08cc3c8452f810e14bc19a833b24664f140b8818702d21bfc69d86f721a914be0e68785010e272c1b681a307d214bca0f836d03722dbc2d590d511e623ac895938519fa510c6a44b6f9a8a365c68482d724a514be297836d037216ac47983a08def1bdc475452f98b659846cb43e98ac61e145e184492b16507c3a18c7f1409068e3d785bd0afa025c3f6852f1d12403c80d816902ce058c0d1839306521f842aa83e90bd617f43ae926316dd272e0e68785010e31344e58c549a6b313462a4d1d913216249ea4c5599fe355c6ad90d5237a510a4e5c4ed0fda403c4e5941f123a2eb24e5c52f0346058c0b380970fda3b9c74487af0b7a15f41aa892b0efe3f243f0855507d207bc4e582291f690fa61f484ed04561ebc2de857d012e459c97191092286123409f4c4d941211225d4c7af01b21fb490c86b709ce498c2d2846f0c4a4ebc96949918d6e139c3984069810e04444c8833b068635dc50b8a151a06354462a8d3f06ee06e423c95931a6a2ea46ba87af21aa23ac89581d301be03c46b9816702c601a40698ef72b5526466a88087189a35dc1b681b9010e158c68e8d792cc2378c62a809521de224444c88f3225647942d585ad03a6172c70e80df09362642877d4431a05378e2b1836d2b161d0c44e4d1d8ac60db40dc87af010e07343f6901b201e0e4c1938b65113a0e843a188f324c616ac2d68e1c989b35446bb8ba92b161d0c9e78d7c975335f4a808d7496cb15cc0b4904325a6169490c4b1b9dd21c0a043c08722422c6c5b28ba90ff61fbc5d88bb5171606e49024ba9a2421704a32807f17512c6e0439121163626561b3836d132a59fa5d7c763258255f258dc3450ad6170403f8d7101b2139458782c70282051406f806b21dd265690885412519085e1318428810f085c5bf8217295a2ebc1a2856b039a01fc6c184e101b22c3c1638995245a050490c9143010e4d6a587c17324760e940da889525a647fc5874995858e5234626499181b204fa37bd12b233d085e5d78b1b0f0a07345b981b906da085c1cc8d1d2036074c3ff80df1a360d746f19000842f158c10b833506862d7459c826f17020b5c37b90d50b8e172c5be85ad09562de4a288b7a8def0db447b889b074509be04c84ed0fda0bc4339826e842f0db40dc85630f0a09a4a338891112a226448a88f3225623948f281710a6e2c642d585ad03a6172c3c8874301be265424d86f706ae0d7404c813f042e03640698bb71322575489e46f78936037c80790010fba))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c32684bd07d223ac47788f711e244ac458889b24ce1d6c07786f702ee06e41b681d30d6a4a2c648417799fe355416b83f481df354c50e8a191b0206e41b6919f1a0a16ac98781d329ca05e40bb83bd01de1ab4204475b8ace0fa447b889b11da197419a939d02d205542d694371aae0db435a8caa8e470fc46ad8d9703720db486a93b31a1a23ac6c2912b0dee074c0788d8e8e331c6403f8723010e173c01780690f0a07343a2875b29f21ffc70a900f20360d2c1cb475b8c9a159c6a996491b111d1603f8d9d29f23612391c5cf005e01a4a9a87191b3a19346ac8d3725491c662e7802f00d2159c38c927307d214dc47588ef225623948cf91f90e86562c62a47198b9e00bc3918d85146628c438c81bd21aa365a391c02f00d212c4a73871991ee226c6ad836d07411c36618920e8da701241b146c1abfe01fa2e7c5cf005e1b041a28b7317022e14a91957d129e226c35a8b4a8d83173c01780690ace1b045c0864d26162e6436995e48d83469c9268d5e8d6b0b8c1d145cf805e021c03485670222173c1a28b8116e6193435a807f16fe16045bc46b586da06e44c18987044612f4a7388eb11de44ac458919f03a614d40bc8177081210145ae802d01de1ab640280768b9f01a436082c70e1a01fc38c87230d5a173c35a472380fe159c0b995d9161e354a38cc99529591c36386853702e649cc5c0470d8ace5764386864d15fa2cfa386cd1f19920ddc48a961a8d8301a42b386c100fe1c3435686b503720db4326950b109d1c36360807f00d2159c3868ff30fde360ca568b0e8e1f0a7c7f6470d80fe1c3417182d7249a3252386cd9d0fde51946c246c180d21b042b3943528be4a943ad8b3e8e0f22648f294e68da72e541718b4e8d8301a42b3878502e61b041ab8fe328420db41b98dad05c632d2360c7af0efe1b4c1b3836d06ee1fa468f86bd0c9a12f4a7386c116351b4e0b9856728411b061b68377192a0b8c68f46b5978e16045dc46ad97262e342c0c7ef28c914be47983a287eb1b1c38143e9897a172a017c087005e0cd41f4939d02aa025417892e700d21e14107816901020fd4048837b039202541789341027a126c06f94e72b9a23aa1fac5bd0f5e1fb474481c9038a245c09e85a9017a56221f4d2e7010e0bc4017834507d201a42b38b7f16e62e143b191c51a4223ec2d685cb01be2de424d928087d31fb47f98b5d05922d2a127c4e721d2498a107c4e701b24d02048cd892766366a042c62907ad00be043802f012a4b9c0348567039a02140488e15049e36f41cb8edb1b42083c201901309ce0202107d649219e1e42048c085010e00bc97381cd0fda403c1a58daa810b021c0178069039a02141f4839705de025476d820f08060242107c567041d0fa60178087010a093e1a581cd10421b4a042c087012a01a41f887850b6e07343d787ed1d0e403c773834b175a15043af90d7010a40940248363045f4f443e640858ace0ff420083f529ce4f34477402f805e02143c281cd05de0e5c1ab90008287477c93e8589240100be04292e72c82050c04281cd10421b4c034864b010a021c0e68399005e02468df94e6805f0bc47f286f104460fc408883fb080612c48088edb0122093c12d93d11f7a3e9c80b829b0d5a08bc4858f6b10ba04a40178f1e854f129435e8b40828702149739641010a021c03483f1039a050c80790070e46401425284b10da60db41bd8a5b14ba378435a8dda82870c4c042808705e207340a190371fd60a9c1cc9014854f0db41bd87c9199a40c4148829b053a3f5c7d68f25016a010cae04143810a021c0e6826704a2050c41092388287021c04286f1044601a42b381cd0e461c3438c8821167e272c1cc8142841f0e8468e885282873ef476d9013202e406431882a700a6083c25286830da2223c43540858f0a1fb48078357010e0bc43f6900f0f5e16f497380690ace1e140e6877f122e1f843f186db06ce0c7c1938143278240dc04283e9010302046c140859d120bc41f885810aaa0fbc43c8085290650a477343e98fda1ebca5e83a1113a24543a18173237626144c491cc82871ebc3f687e11d1216f417892e707e2099c3878707028a050c0588879021e155400a80170b0243a43e6423786da31c20d3c521260247d2043c765010e247404387650a5e01a40d389cd066a0fc43c2867f0ace0fa492094e711d623bc89591b511ca22c462881b906da467cabe81d30a6a14dc0bc817718c2317c32690370f16405420284090fba0eac308802d046e271462490330e8a1b0407786bf101514be0d38765010e01a4297891d98ba53e403f8c568a5f0fa4a738c5f123a23dc44d95dd07490fa625e8c5e834f021c3b281a7139a01a41f883e90a5d273619d8c4e8a5f4b9c4e689cf18da319c03f82ab190632340de8ba887d3069c034876507d2539c47591b5155e14bc6304aafa85e55f463143e9834e14bc034876507d114be3c2852e834f021c0c392e70eca01a40d38c6118ba2abca7388eb236a55f46284aaf87e212942588aaf243210cc62c43e9923a129425883e9168706dc1d04aaf98d62d948e285ab19010fa66438c85086648620d3c087030e4b9c3b280690f0a16f43d787ed0efe245c3f086bd0db60fa481b81a7066a1e24ad49041155e40bc2738c5918ae31745a0c3dd29ce23ac4619388955f) (ReplayFast.packedGroup 6 0x6f21e3c363013211e40d9805f07e2564c2b9822d055b00bc0b38ca30dee0ab43268d6a855b35ac6b282ad1a0109be25e826e86c700bc629822d06c6133c24d802f00be06cc9a68d6b1a02359416993aa86c706cc11680d905ea05120d9c099045a083c11684e728321adc02f83f1013200bc3c281cd03660d540d480d9028a04fc237846b040601241b1859d0b36168c2d28433086e4984087872500c20f1c62941b3845a139ca0c86b700be159c1f88099005e073419e813f08de11ac101859d0b3610cc21b8435021e001c00a806300c206cc1eb8c3f0c3650cc1e38c7718ea31ec2d584a50ec657f463443c78ca63f0a0d9c1870ae60f342aa877b03650cf606c822c855b129c36042698c9a55da10bc6ad128d017e04c822d29f200bc6b4856300be08b415684e1013215f404b8269005e1e1491680d9027e037c10b81551ace16ac27e85b71a7a353cb36817b0ece06e495a81d6842f15f404b93c524f649dc10b405f81320ab4116805f012e507c17a922c849f12ac6f8405f845a02643c281cd067a0ab42be809709ce083c90c914301b20d542ce859b086604fc127805f021d0cf61348099045a07340c382ad012e15f40d584e728321adc90c914301b216742cd8433086a11bc09f83c7021e0054488805f0cc2587a134c099045a38d404c822d005e298452f81bc845b026401785b7045a0cf4134856707da38046ff85792a6a4b9c2e884fd1c0e380c24d84d90ec637f41ee86c318424d22134c22d005e09a4890807f1bdd0cf61168099005e0cf21f6c22d00fd0ef63678d28867b15cc6b48d632a6a4b9c89091311ade35ac6b0849b09b24f946b2422d845a0ef42e0826907e2158c04c802f0b6e358c6b38d3d096216b427e93b3076e05ec3b385c502aa23ac47788db11ca0f7419e8d65012a4e7419a920f0f2235ac1fc82f109b63c249df8144845b0ef42e08269013200bc2b18d631ace12c42d693b3076e17140aa88ef08f223944588c530ca61014116840a877b00bc6b183bd0132170413483f10ac600bc25885ad0b8a23bc47286b92b860fb235cc5630b5a170413484b10b8a026401783bd11de07341f885630f0a248427581690aa60cd45d691191ad50fb627592212b150ef604c85730b8209a41f883ec84d300bc13483bc8b031b0c9bc90d884d309a401782ad1ac616b43c281cd0132160435c8719005e158c6b584b70b8a23ac8da8d6f1a7a250468047198afa025c27687191a3619cca5a934101622424488810e8e3315f41aa927b03621544ad2804908451ae60178d630b02026404b857d030e06ac0b389230b5a158c0178d6f1aca1d8c24f95fd1a9d16060178099141e112220ec5ad250d0ab60178d6084d300bc1de802f013209a404b8d6084d300bc6b18099005e0ab42c086b90e32358404c857d0b5a158c3d785bd005e16dc6b584b70b8a23ac47688ef0cba239413481551a7a05ec3b38d67083a1c8c5078a130e86190c0b381630f220c2c19a824f036215240c292e12212594a391c4fd0a2a28e446d42698ac616b425b85c511de239447688bb013200bc3c2939d2b420cd469e87670f22190ca4083b5013215f42b187670f22190c967802f04d2328a38cc02f01320ab42c086b91ac202640b480990ae600bc9ce91f5066a1d0c6b58ef30ece290422446b9a83e35822c0c2ad005e16046b0802f1ad6158c2d684b70b8a23ac4618785013215f493d802f02ce248c35c42ad813200bc0e68719055a358238cc7ed0ac61ebc04c802f0f0a1c8c18983550352093c3f086bd0dbe1c642be84ed24661544214842329b6203c3e64723805e34f43f687af005e1dfc3f081790d7a1c8c2d68563093e171468088eb01e25172391c02f1ac91c662d68d231be203c424f94710d7f4e342e2458181321e142b9816924f50a2e8dd91cc849f15049c7422d80d614cc9e381a882f31ebc7c14099851608b40bc824f0b0200bc5ba802f049e328c06c81730d7e138404c922d027e0b1c06f87191b8e52b469381b903ae09cc42a887505861af43638e0907ca4bfa38cc02f1a9e59b468081b9235a545c13986ad10a11afe2b5802f0d7d1b0616693aa8d7f35a46b08d4f07d259cc475424f805e093c5ba46b9a70e3592134cd631aca16b435092cc849f00bc6b192a70d8105e6116817904d200bc1278099245a0bc46b546ad911a0d92127c02f0d72283c3568d6b0f5e0bc43f6824e8d732ea46b546adaaca29a2137c4a51c1509a60178d6b077a2dd401787850d721ab4137833504d11ae66b185ad1a9e241c68046ada60e358a1a3c6bf25e508b6116802f068e1e141ae802f19461bc462982df23d508b6116828b805e0a2a2e7ce192c3a37221a3cb75068e314a145d66f16e908b6017828b045a1e141ad900f07eb1fb46b5422d845a2cf419f8c64851700bc14543bd80fe3802145cd6b0efe1ebc2de87ed1d121f8436b93f7194656b47ef8fb5052a0a3481e870b1fe505e601785c125ce1fbca32937681df00ac30781fa810f3a342d440818efa598c35c87cc80d30b5c145402f810e173c38c833b01de01fc0bc94f900d20fc419a939d02d2059c0178785039a1d1404087ff1c2a48e20bccd831a8205de2bc9592810354d40408d590dee06e46858ec91b1903be2e780870e3200bc0348335273a059c0b481550326088c2b383f10222)) (q (ReplayFast.packedGroup 6 0x5752867c8eb236a4d3a83cc1cb035641d602c948e889f22ec32e844e838307040ee50739d5e16a2823c7fb2861410e4a78daca04f03c41bb81d329ca577a80cc573089206f4821501586f62cfc16a92569c2b061c0b485730376466497481dd063e072c0d5816b00b23852809c4a12b2921f60a485110e6e057443e874aa0171ebc24687e0a00b0c7c185405580aa01f27e1c013003204222c0c4a10b013ef625095969eff0ed4a3b84269eef158c8c54c9ba9a6048a49dc93b059e0b6c64d4f758aba158c6ca4f3b9a8e342c499c20b18b905ae2b9816b1265113e1db8c1326de113a784c1bb0b7e0a0c34c91c30a9258e277bcfef0fba3fca779c1b902f60dfc0eb4eed8f5e1fb48b74ec9a97a49143e64e7d897212fc6b84e7b8c0618bc20186f90cad39d630381e9077e22844334e7380b2027c0048108881314b429a84089c570e548694e2785da449a70ac1290162027401195c5038256c2700c17b2a85273673d8e7d0b51243e2df954a90bb207c8db957c903f158c2e5478f918646d46d646a98ad60d143c7468384160b12152c6df0f5e24d2133d1b511861b3c4e687d083fb15dc2eb40d18afe1e8a018c60d054a099c018803d040900c6306844b006207f434186a901a224320fec60d089600c4700881f1046217448781fd0d521a0c8234e01a0ea3ddc018844b0156033a152d0791eea41cc34180ab0062112c89f405780ae0a941094dff837607826fec5111b0137c67d98f870a223ea26f7c63f27c537a623b90d09bc71dbc18e46998d320a126f0c5ad097217226edc7af0f99371e1bc941287f312fc1fc4dbd86e247426d6c47f08fa14cc9a34dab81fe44326d4c55103b9043608687d31292253441b918f0b22075a086c5970b1e04340eb4d3f8fae486c2404d378d9e0de416a952e9a6b07540e985350a6e16542cb848124361f62694c0270c06112c693c401077d348e2bb87f3234534863b987f12769347e1b681b90ac643b49558853225604748e34d1d80b6092c10e4d1b83720db40e947e786f61f9a647c18719171ddc6454c8d8726496a645c34f2b51321e8e79432990b0db463f4b6f83721eb494a85ca8fcf46d48958b6e89bf137c33786b70e55133e461912b099d0ab642a82ad119214a423f440b81d644ac4618a3906ce1f9c35e840a99070dec640c4ad18ff28e447580a685df475ca8b427f85de09fa63dc559289131de2b18e269827156c6094c758252568a639c57d2b2131c62b393cc98df16bc9b84c6d91f64982635c33f21b931a625093e498cf12bc9ca4c658fda4f62209ce690825318e04a951898b312a4a4e4c55893a4c52626c189292522be24e88ae98970f141e591810ade4cac0aa816522ce518c0cd4c3f8a661f62610c75723e52cfe1c78b3e978f06e48da912b0f5a55525e1d3851b7d2d9619a83a4967f44ac5e18b3e814f03ac2568b650b9616242c2852903a6029cb164bc381d257ea5d4c1690a45286636f8a18972746bc59e4625a9d600fc1eb86250f492dc62568a3896df074c0ea85970a612d9e25f94e696cb12b42e48a3911d50f3607883cc968f44ac8da87d50fae165caa84b4586f6224444c8915236a47945a0d44d0a612cfe8da912b071e14c49fd4b3d91d6172258dc021001e05ba587c61d21912bf6a2b919d22912abe19b83a494b71f5c299957a84df21148ff912b11de296a127c24f04de37da127c4bd049d297e8f2918f14b752242c492aa82b315940b9838d0ede502c8d6858921cd01b603681590335290600b801d076204142494a39918644ac07581d503a614d497b4a1d82e6075250cc5bb0866133471592fe938b130c4e249cd893e3bb23bdc5ad0b8e23ac895877a93973dfc5ba49c5a37a172a4cac5ab1b01261e24f8aec93070d145bc4941868a2e1248ed1ad02e6158c3b195d118e5245e074968692170e0c6d446ff86861bfa484c5ad263e06ca483c33b06e60e9247dc5052811214e0b983452bb1214616483a284d30bb4134484f85c2048a407c4c30b9520163d787ed0fc21b7c36d85bd0a0615cc3a98555002a0fba3f4c46d08de10cc27c478ba0a6419414b8f3a8efb2b9c3bdc1b31a011d9635b84df08cd1d6e41e88a48a5f06e41b685ab0a5d1d1621984cd08d51c8e17082e718891c66281916b1dd51b062b784208d7319cc21045218b76491a1e7c3cf0a411ab607593808cc3158c32683e9097a23bc87e91408b37228448044cf81d6102a23cc2e52b79102e9bf853508fd06ce0dc81b2880b10cc26493c887f301c409243ed90aa44ac46488eb297211ea1e6c7e10fc61af41b382ad03a616242ca85c5271a11f21e3c8c329e50d8e13982c2867b23ac97542ad90aa44ac46488eb297508b621984cd280506ce07493f481330264017822d036653e46b441b3879a02640d98083011e017c116802f067a0ab41b18095269a0fc4047806b0ace1bdc1378d671aca50149ee928486c70fc427386b7242e5064237843707ae17ac8d242ad813206cc041808f045a00bc9698a0f142644220d9c099045a53e40178d6906c60f340d9805f07e208b4156809886c70d8c04c939d066a0f341e381b300be08b401780d925a616941f683f90c9a1014267814508d6098c3e490c0880b19342b385b71a7a35945b88d6687f300bc6b543ed897a35aa1e6c22d013200bc77583af141e) (ReplayFast.packedGroup 6 0x1d2e362874b28853da61e284668d070b443414f5f85a61b1c1624779835600e4011850902a60c34ad087b50ef2155443c87e090a306149b3464f86d62142175c64f05d53b5eaf88c909d8f06e4abc401b802a006c0844ea782f65762746cbfd076e300a742c18322253a0e33f826304ca06a2736c05b1d4d39ae21b91a4963b03b458e4e6995ce0b646804e5598b2075a727cd331a1934560b380d7039531e61708970957f01fc70b42df91f2328c16ec2dd18f20b9455f42dd85ba0b7c5844d138b7a116c3d785a8960b2ad403f8b0497e302f408441139e36044c76a4bef8a262fc4606836b17dd2fc61b4837117e12fce454881d00f12dbe2de953e817302e40dd8106925724ac7d04b45852e4122495cfcb05263c6a493c6132511237e68a8bf306fe344a468c43709e9228e39482f8910f1b143678ce883b30764b17488186f20dbc64a46bf836e0e8a230c5ad0d7d0f46310846109e24fa41e8804929821f14b3d487f8256077243ec259228918160148605080214441e0859b8b36196233ec2550401086633e821890df1b3c076933f0fa112363d781bb0b7e48443f7853b0a82150c3f0848d222521b646191b521b214cc3e84823a57a1c2c885480d95be0e8a3ced1bd1b791e6e29984808e972d1c44846fd85ae5152033c06704391bd62bb91a28ddb1edc3da89348c670d448b845ffa1d64b941a781870afe1dcc3d787eb24aa4e5c949874f0eaa453431985ff0662094c8be46798af2174230ac78f11d5177e2b1931b2af917764488b4511e646d42959344898f0e549744465831e434a223c36f036e1ad21afd1130afe06c48e5809b01124694312810109f24caa1acc1850116441a195c175067e0672183c33923ed0c168c29296857b1d8c1a291aa85032dbc5e388ea84fb514c965810884f73a943ee8eb284a31ebc2de910b0fca151c3bf95490725086e911910a83cf573c37e885c82bb0eac46f40abac42149c8fa84650ade4dca054c7dd0dd50196308827a809b186c1eb4031888a0ff41df401384a200c40099145009a057403280ab0c6e086c1af81e722ea18dc190832b1cda3e8c7b4841122ee00cc3078ff71fea111410e801100b63b5c1fe8119077e229c451886111a243f40548fcd0dda3fea055c447015619fc1aa835d2c1e0bf2032c0650c2909ee288916504f3249c3a6406584f6079c032863704f239b20f3c63704f239aa032c79d0f3618dc0f3806484f718dc4328ff904f30c8410d415d9f1e3e24190951c809b09440188013228a01347c38f8902ba3e5c1ac886482bb45d47af8e531caa18dc13e860f043a016c0338ecd0aaa00ac3ce841122ee3e4c7c883fd023211141df88a311a202a47cc871105e902a637a8280809b09440188013228a177431b815d0152086c1af86370c3219e4392871122ea0c4c19284c7043a013402d874b005209ec3cb82791eca3f4415e8fda84f305240f690fd10b621ec182830704f2177c40047979ec23e9c15a8f9e84f73f7c13d8fb48e973b3c7698ec704f5131e31b821d00220a0a140c475098d02a60ae835f22ea18dc0a481ed05023a0c7d98f711d0a09f48bb80330c1e408c1d58411205a11147278ee5009e0ff41df889f100202a405782831fb9104639384110cfd0a060ae835f22ea18dc0a4860b04360874a8d83130656004402d90ed10fe21ec453880d10b60a043a58033050e1794ad9867907e21c948b28e8d1d1245dc812474b9cba39647679177005237c40af42818e6e052431a90fd1ec23e9c15a82808c6b221c7ef427d8a860cac032427ba1fa1a1414a885b10da09ec13e80af1ed50a067b08fa71f3e1a14140435f8f3a1e6c31b821b043a0cac0338e8927a5057631a86370c02186c30c8617204240ec0ae8fae850302bc1af828110de0c220aec511006a052410d821d0626016c8768ee310fe21ec453880d10b60f040ae807521d118d631b86350e9619e4392903c8e973a0473f86370f3a019433ec32b125518d638d82f48c2b3f143e48fc88bbb094400988871f91111e3cd8fc886b31e6c7cd432d9abe559c6a741e786423ffa009c251228a004c3cd8ff280cb443c10f80650aa9004e7c68fa100663ee431b8e691cce00c4128801306260cac19091771fc23f9c0a4861503ce3fc430c867d0cf20fc420886f11fd20cb47f68445077e227c453887b121a0c1c2ee86a4865b54547f941e78c2a0524288873721da22043d4874a80273e3401986371cd2399c10f8359002601940c98c7322ee19f47f385e70c0218641878ff110fa3f82018c2510c6a00c4196821a806309447c48fb9006202ac76880290c6a1e5c8868fc50a9e150433f867907e2180430e861b0c323e747df84231f8e14441e088a710c2079c14f8f17019f04e417e403184a218d43cb8fb91f12435c7df803500620bca055c7251f9100c63cb863521ae3efc8868fc50c860444097813502763d8c78b8fc10156111c06786f10e2200c412f829f1f39033e306867f0cf20fc430e83bf1f3a22a414f8823019d443638d917884a3098c1288fb8a1af106c86b50fd852a079a87cc01100120282877c011001202720aec14902b943b639b8306a1d3184c01981fa8c1318240fd50e78b4e079286ec3392875435e30d867c9c4315a490a44e18afa459c011808b08450f2e27083cb23020f1499581651c42))) (q (q (ReplayFast.packedGroup 6 0x2bc45728aef15b2501424d961515d64bfc56386bd05920d8a039c94d23ca252c93388750ae614fc29d821925d202f40c19113020201a406f836716ce342c6ac8d9505aa0f940398d830aba3674326941080e701a44a58831129222c40c1911301be06ec03988bd0352072c03580c5024115766ac8d0b037613342908cad05061ef4139909487cb126c25a8d8325fe32b435e836284334ba405e8183222603fc080885100d20d9c5098a0f1ad22b9c6a791a50f5a4b946b6932f129a479410c85730afa359c6b084bf2809086605e92e900d235a40c19113020221445098a0f234a4b946b685631a9e1eb41b381bb233206ac19a834b063e244c62995b10ca6008c0498d60817b08646b791e9043202f42be81832226076408088511ade283c8d283e4843302f42be818322260764080885100d208645158da1234a47a41f2c1ab2b42024c3b980230a124ae210cc0bd07ca15f40c1911303b2040442892e9037616fc2ae91a5233206ac049809b00461424ad8855504320c7cad087730f2a34446308d4d04163f222aec0bd0afa060c88980ff147625844f891e9140a10c42ae870d035605a451285ab0e0e52d4518879d28491c1e50281f10e0e0d52386ca0503e215f40d2809b2b421c1e4e387730416397c95c455d83e215f40d88fbb0136082c4e344318afa0cd419b81b10136271a05ec183222603fc0ec806901be4ba41b380bd147628ac50a896113e247a425f8a0f140a0b543bc8a350afe539c38388f7066a20d40d8806b245d0766aa68a3e817b060c889810110a2469405e843123d24ba40c19113020221448d280ff00d20d9c2ae81d91aee342c5788d691a8e367c16a876706761fb43868d9c83b34ba40c181d922251f6e8de82ea83b31f6c07f810101be06ec47381d91a1e2bd46bd82d5097e072c5b380c51935239e6a78ae71a021fb46b587c905b20a0c17c8ca32a7a09cc6b18e9b0a4107668f480ff06ce07645718ae915b21fb43b3833b1a662bcc618920c83b31f6c07f81bb0b7e1fb417c88e71cce14840ec8e7d1fd1239e1768e4e90670b543bcc33b0e0f1c1c1d2455da3d2060c889810110a246940dd85bf0f5e072c3bc853b0a82148480544318306444c0dd857f239606ac1a88c75039502f66be80691b42060c88980ff15ee12fc05e42eb85aa0e8a05ecd110306444c06f92e906ce06ec0e58d6f018a0b546598123106643da034d5350cf201a451f8a3b017a364c26584d109e902f603495350af2174c6d28679147e28ec9148af70306444c06f80bd241636246888afb0d4232ca05ec0692a6a35bc2bc85d31b4a19e451f8a3b24522bdc176918d1b4e126c6be946907ba2c7468840698cf201a405e82eb0aba132c2188d8a8abb53fc2bc958c85d702f40348579030657e45138a2509e902f6034918d1d4619e40c1911301be4ba41b392752416560cacf8d971b023ef46c54069a31a3a8c33c849b0306444c06f806924ea44849059583017a36146bf8aeb0d861e3c48c82eb18ae507c47340bd83064634034958324ea3a8c3b1911301be4ba41b3855d017a456c6c78d651b8e341a2aeca311f7a288205ec183222615e4a7f918d1d461d8c03485af1efe251c32e91212b061aac93a855d0cf206ec2df88e7283e446c084948f001202f43de92310b521f240aa8ea11d5a14542258e469eff252447289470cba1574639805906b2018c0aa83351efe1452473d535098d1aae8898017003a0422034d18d1d4619e403484cb224e44644a381550cba44fc27a8a1f221e285a034d18d1d4619e424d857925d20d9c2e984311ae6363c6b2864d00d2341a218c5790ba646347518679093654d40c1911301be4ba41b3915b1296232443a9267228a3ef4361847f08fa0f741f084311ac235c468c94f915d20bb438087030c06037c1b38d511a060e5416282c306264bbc139886711ce1aaa8a2d2e9231a3a8c2bc85d322b6252c46486790936060c88980df1af20f748a2847ea2b71d8c1b387d70d8645163678d0c9d4719e424d85790306444c06f92e906ce174c6d191452416560c6c38d91085e1b0c751847ca28b15e42e98da3146a28dc33c849b0306444c06f92e906ce35ec27a84cb1b221b0c1ee847f1d4723244a587d50f5a357227ac6790af248a42e98183222613d44288101234a4462750cea11c9e35aa750ce6905c634cc6484e939d463a8418a8e92a2831ddc198513f8996134450d8c131429449e0c191130202214433c84d72a6a44640b38163224e008c51d8a0f146227c43b18dc6a24f28fc509957d141544660c19113020236ac2bc81bb0356489c0e5510f8cf215e42208183222606ec60981550356072c098803926c94436a7486cf11d6230c8da93472ae943f628185230eae53bc3e6804922b64fa286bc5b12712579c41b47a38f3e1e8c9c98352a14719d47cc508d87e20edc25a8f23277e407283bcc9b0b91245e824912d122d41261bb9602a05b0e748c391dc9fff0de420e4ffb876e428a7fbc18322264ba40dd85bf234a02f42d487af07293fd60b9834512851a5634a843e9f8347fc8bd4833906622620c0c57f01a6035c7df8083245646940c091ca9f7f4b840d84fa781b206ec9cd81ca9f3315ec2144f9389121baa693c6071a4d3e3e84982b120ed3dc63b187d69df742342008efa9ed70de43678763289d) (ReplayFast.packedGroup 6 0x37c9748367062a35d468486cf05aa08644669042862b068c048801b02aa060c88980df25d20d9c2ac85ab280a4c3c47588f7076a230c3c786c30d9e340c18a82e704310c562be8d0d1892507c339809b19fa109ca2083db2645086641a889b074a0c5409241a38122006c0b480730306444c06f92e906ce288c5108d731b164e6c6838aed0432359416a81a2862b0cd40359106843301cc00d8a2314424e6c57681691b1616ac2ac80911ae6055424d84b91afe4c5c0d7c16302ce4cac27041a3a80a23dc44d8835245e01ac5b29106812301cc048801b144628849cd8aed1a0e4ba41b383e51ac9024610c84a5003605a40c1911301be4ba41b3809129d250142c385851b3653cc4648d09129653d2048c219094a0f742b0801b02d205540c1911301be4ba41b388eb11da230c8da865d29e611fc2c98585085a0c540d194f50d8e28fc51d8d9b012236949cd85150d6e2bdc1da846d05aa031483b41a3a5d2060c889801b02aa05a410c831501be23ac46194f30b260f74252847f11da19748da836713e227cc6888d09034646ccabd8c7b035e33f468687430afe0d3c333431581be23ac46194f30b2646d41b38d0129ea35ba10cc4a507ba006c0b481550306444c06f82191ace3404a0293b311d623b46b188c30cba11fc63d86c70e8650cc6b54219aa9a47a4252801b02d2060c88980df25d20d9c10c939b13e228145048a2513ae5014164827311d623dc439888b11360afc1b08315073d08663d7807300d2060c88980df037616fc1e387ed094a15842e58e8911d608642d443c78f5e12942b083f109f2172c4e6821911d50b162bf9270843310b41e3412191d623b4439865d058a31ec35e8743024106be68786cf1b4d04862bf87730fe21bb43cf40bd942e285424f84ad1ae23e9c574401b80e601a40c1911301be4ba41b381bb017a006c6b28d691ada06bc0d181211ac1068e2b184a5034653cc46188c911d6252c2e28587265d06be0c1911301be006c0398d6500d235a46b780bd23d256846b081af118623ac2528d6d0ac606ec2df94052966359c6b187af0e32072a0d7c4a507ba3404a79847f085a1af436383f504a1068e2b187630b261614a0e401b817a01cc03481832226037c97483670376006c0d181af25a608646c68d9f1a1635dc6c18763047f1b3c1ee842f1a7d0866974836700d201cc0dd958f0432060c88980df0ab208fc6c88d87082235ea11fc5ab0ab201cc0c1911301be4ba41b38763047e35fc6b984b1283a1eb46aa423f847e34146818411893e1184ab7423fa21a3ffc6b842199b0236646ca8d8b1a121d8c20e41af817a006c0398183222606ec0d781cb291e01640d481ab066a15cc6cc8aef1b1634243b18d36835f068c00d87cf017a01cc03492e90306444c0dd81cb291e01640d481ab066a155c0d78d8d1b3e342c6bb8f6b0ca622f41ca41af866a104497441a380e6060c88981bb024315740e5401b817a01cc0c1911325d204840d182192536568400d81d9072206bc70a8d9a843301cc0c19113037635d450a8a170ae63bc483c41a38432048411f807325d20d9c0c191130376072c2ae8d7d23d2068c8e0455da53631cca47423f817a060c6d38d7b23d25682090c1bb0396086405e80730306444c9748367047e044425f948f00b206a40d583350ae604848f484111b3234244198d4488230d9c8e0423f818a086405e807325d206ec11f8391147e28ec57b8d931b4e4b4c778855c847f031410c80bd00e6060c889841115da523c57b8af515c6129402c8767067606ac2b98aef0b5608fc7bb8b9115d619343a1943315e510460dd8183222602c406283f1017a01cc9698bd70252248443f80d703524f0cada83550822364c6d3855d9b1208fc6cd44118b7e1ebc2d4900b087e1fb42f285ed0cee4524986421980e601a40dd85bf145e28ac6d091e90396086457892d317ae4aec3d795b128c217d41864219837601a405e8d9f030647a4ad08d771a8e0cec88981cb0162342c0398d8d0b7e044416a84a908220864a47800700b256d40dd81cb0aba344c279455d8376072c6bb8d591a1616fc06e87af195a0a0c2d4827308be41fc77d8263211d086603981110306444c0dd81a900b20862208d5a11aee367c1aa8eb918ba3cecad793bd20da194c833841120dd02f60c191130afe06ac02c8073037602f410cd48f039504868e08d9a817b060c2bf81ab222606ec09481ca80e701cc05e87cf098d01ce05e8183222603fc03492e906ce086403985eb0be617e42fe8a2b12c227c4645812121bd01ce03980bd0306444c080885100d24ba41b381bb0aba28bc6ac91a50f5a4b948cc81ab1b3e0cd41a5831f117a3854ad88f750046244c04996508abb01cc10c92e9017a060c889810110a206ec2df855d233206ac18f83292b6256fc01187078072072a2aec169234a55045058a2706c628da039c219017a060c88980ff02022144034857f0afa01cc8d28a2f12c6285c5058a37097e2172039c57d0afe08640c1911301fe01a4974836700e6367c6878af51af60f963ed8b6680e715f42b98219017a01a40398d751aee35441b1c5ab0bbd01ce10c80bd0306444c07f806925d20d9c03987ad19fe2b946ac8121836e0baa039c0bd0afa15cc29f82190306444c07f806901be4ba41b3932f1296253443a91e500e6)) (q (ReplayFast.packedGroup 6 0x3b46ac83850f5a53d44a5887504a20b0a162cd8d26c2342c081827b15e247a46d08d591ad20b5400d81bb16fe0b1418a8d9f068a573a18ac7770fee19bc2bd91b9284e14741a692dc858b2dfc5788d7700e20b4465680bb05890b4699c8707013d0b16a668ed2857f5754291427ba3d23684685818f222635a407f8d8d0d9e342c7848cad299a0b247ed8fcb0e2204bc1788fd71da631748a982331f6d06be02594a8834b4dec2d39356834713049ff80e9105a20bc89588b10812075205ec17b0ede0e3472a401b80d2024400d8d68811b0f74254847e80e71dcc23d847d07b61af42aa859f1269006e0488069003628bc515939b15e2060c889816302ce05a40398d8d034a35dc046849b095e128c6ce8d83017a36848a1857d1a163634515810922ce01641ac8429066a190c3378d9f1eea3daa05ec01b00d202445178a2b034a35dc046849b27362bc40398d8d0946360c0d783b5095e36740b48d9502aa02f4449865d2866321c3a18d9f1eea146205ec069012247a400d91e100e636345178a2b27362bc404684af03463672046c09100d206946bb857d003628bc515939b15e2060c8898d0b05aa05a46ca80731b1a05549748367017a0f6c29a85290a660b146d091e91ab2351c15f827b011a16242c3858524ae037c441888b11860c7423e82b306c909ee0c18069012206946bb911325d20d9c039801b02aa05a46ca8a2f14564e6c5788d0b05aa15f405e83db0a5214cc1628da123d2351c15f8ba0811b060c0348091034a35dc88992e906ce01cc00d815502d236545178a2b27362bc468582d50afa02f41ed85290a660b146d091e91a8e0afc8f085351b1a06ec2df85150a2e0ed43a191bb05a2220c18e8f3b0136023488384230cca19b433993f10cea098c27b8d9d086a1cec13d86c71d5d0b460c18069012206946bb911325d20d9c039801b02aa05a46ca8a2f14564e6c5788d0b05aa15f405e83db0a5214cc1628da123d2351c15f9256858b2bc46858d8d01be1b3c3c787d711a624644a588c928e211f46c18585085a14541da87651b3a504438086430d3a109c83a846c857f0cd419b91070136317205ec09100d2006c5178a2b27362bc40c191131a160b540398d8d01be4ba41b380bd08fe233443b82c3012201a4128d4cd195902f603480910306444c06f80731b1a006c68586cf0d8e36846ce91e923c202f440881a2841f1b3c98841a580d201cc0488d8d003628bc515939b15e212a41ee81832226342c06f92e906ce356405e88c9129606946d086cf0f5a1f520d2c09100d2006c0b48d9502aa060c88980df00e636345178a2b07ba4e6c57884a9017a231432e8c131b06233443b889b1a160b54974836723d247846a381a31b3a1b1c58e86830c9a31746cf877306a20d7a0d1c069012247a46a3801b145e28ac9cd8af11a160b549748367058a367c090c33b073d02f6685847f08f61af436786c7085a36846ce87ed04a1024600d816925d20d9c04881a3034a04846b08d03142a35d405e939b280a1f6c5744121834a068c00d816925d20d9c0908d091a0227c49cd8ad9095a501447b889b21ee3242090c1a5041e47a40d185b1003605a40c1911301be4ba41b38121141e28945048a0509fa156421889d7059209cc1cf8891112a2264439888b23ca0afc1618361280a11cc18c8317106d0696aa6820e8243068c00d81690306444c06f92e906ce4e6c0908d6715de0b542568219119a23dca84412180364e6c10791e90346055497483670ab216ac09083f515c6069424d84ab093e2bcc57581af076a145446c889b062a0b4455e4315841e47a400d857d02d2026c3398429122210420d2c20f23d2006c9cd812115c60fd40aa92e906ce5014476865d18f61d0c0d28773062a18cc55e431591ee226c168c2cf155d06962ac801b02aa16aca0288ed0cba14541da820f23d24e6c0908ae307ea060c8898af50ece0cec7bb8643011a2af41aa8eb904160d6474b8ff6811b15f404d808c824316ac2ac801b2736083c0d181550306444c06f92e906ce12b4a0288ed11ee197428a83b5062a04841688e6918a635ac04d8d2108c1048610791e903064ba41b3911301be068c256940511ee0c5469e8559003605542d588ed0cba14541da939b23c2048423081a500b2026c7fb8eb905e63a4a090c8ed0cba31ec3a18773024218cc629412191d621cc1058f5f024235aa230c183220e0cd410791e91a7a15f400d8d6d06aa1d9c7bb8643011b023421384118a8a3fda18ac2d50431083e10781a30122006c0b481832226037c97483671b3635f46b783150ab216ac2568d110b8a0b5410c88f687eb006c5078a1327362b9a18ac01b147e28ec9cd8af6841f068c00d81690306444c06f820f062a12b46b38d010d9e0f1e30a9404862b083c507820f062a006c509939a862b2b9c107c1a301220c5424d84ab093e12b405e83c70ab216ac10783f52a8e258a107c7cf00e6060c2f981f103de17e44b08a1b146248cc04b820f066a27c437789c70d9e3bbc321866f1ed628d21fac3c7003605540c1911301be4ba41b3939b15b22bac36781af076a145446988c3236a1f543eb83e58b261e6a18ac1a30122060c88980df062a0f1ca0288eb0f1e1b3c56c89f113e6584c68143c7803605a45138a2527362bba18ac1a30122006c0b481832226) (q (ReplayFast.packedGroup 6 0x361c163967b1b32167c6d186a109763e5c81485110a1e40846378d6d277e224c1d38415066a58a40d48b828b3f36646c39275277e35ec1db908d0e5240922abc3b71db911ce0138f19052a11cc79345178c26100411e892710be218c40488e30e8e176c32c408789c2009c00580871e323c9414a8f270e36219428b8e711e2e1a2c11182651e523b04159892722da3a52043c0870aae166e7eb82952061155e0e484e10016166c2938557052a3e2c7e98dfd0a221a842228d970e4e3f522cdc61b0429155e7cb8613058e149c81084110a223b8c2ab8263002608a462d4557ac5606a45be4215808a0f5489e9156810f138400581c9038e1f2405583d9206e1c6c10a85171ce21f0c3478265010e394c73b95af1cde390c288819716f913867ee829509c1145e38d888889c340ec3e4904088e71f24796446183923e2a013c02708e60a4c2304027804e002c27094c70a2b3b8c14b8ed289c3009c005862309c21f2477344e1807a4112239cf9f052e1382013c02708e60a5c14984e19f5e1f247da4473804e3e7c230c29f1fb21f247ef430988063f5210ac2631cc1009e230821509c259340058473004e188c33e87cb0f9221f43d04027852e1e14b26802700d6408418486270cfa21f48a8962b2062157411182430c0e3f1431780530cb251d403e4309852e3e5cb269021061240ea230c4e12c9a002c2308473a8b24324300862308e511862308fcf09c259347e982150f0a01ac0058f8b0352065c28a87cb0a2e3f7228ad64d1fa63f6428a860d10fa454411182430a311186005825505e5085600584e108c20854b268fd30b3e3f5c311806b219219f43e58f8b03523f3c7ee8511032e1e245e24215801611842cf862309c2593403587cb042a408c80f90c90cfa3e440d49003032e1e242ab42158016118427094c5042a166a2cfc71b04b239c22cdc7c91f35155e5dd80cd155908561d580ad03d6188c01383090cfa40340cb887d298640d4111824308023f1c317805300fa20548a58801042a052418991331ff90c2628883088a2f144457780cd176d145603581a91fb23e2c7ee8fcf1fa6065c2258511176d118600584e10a2a01ac43e85170c0218a4239846104aa0d7493d857d0aae0a5c7c58fdd1fae3f4c288844b080238722abd03b204215747cb85111c3a0334577447390fa009c02384732272088c1218519052e40c4810855d1f8a18bc02986591202240c450881b077e033403d45199fb23f5c7e98fb71a521004317859a88c301ac0d484608a2f21f403590c90cfa45240d4804b08c3118414b8f8b1fba3f5c7e781970f122e0a230c1a908c240ecb1590211f2e14445e244e189c21f2c28ac7c729a11386270800b0a2a155c28c960b0a2e531443e856f0a362c442ae829708963f4a2aed031080240822abcb170a3315c428b4515819a145228bd60b2c62479a28ad60b219218a48f38eeb2ac615bc5dd80711c3d1386005960b08e711cc02390c90c3a188c89c825508c111ce02382971fba432430e91391fae09543c48fce88c340ec9d39030801700640058277090a188c23990c9009600f4230828f1f163f4c769811b0f963f74288960b15dd1186005801908c21f2c7954461801609dc2428473007a3b040258f210032188c8648f130a22138457782e5023a3c8c2308d9689c31d0c31190c92c1512162428f19051a3c52242c299051e3e7a239d43f0031118638e8f2c84ef002c00c82771f950c2657780cd1b0109de78d82931f42188c86481cb037e06ec7c687cb2292582c7f88007009600f47f3851115de044c0828f668017006413b9529061211840e481c700161a3435d87c922be1f0c3e580dd18da16a40558039008a3fcc1468df11d9e2bbc08b811d1ec212147d5400b80161186733828d1cb1002e0e484610c42138430f86010bce457c06e800b062214541468ff108e63f8228acfb308e63e8a270cfa9051a3f9a230cf8d051a3e1a208c511006a00e406e8011082243a411190f921de0fc40c991650eb60582208c511006a217c430883d114e05848b2819307e2027a184c2772a5200647e581c91f16398c8af87cb01ba3f7405580451fa6144457782e11acd09dea48801988120fd420884611d0239fc7ec81eb051a3ebc0e480431f2e4d0c06e9457003202c481d960b21e23dbc9c88ff92042052439b83ab0c22144401a8aef02be045c41c88411dc621ec45487a904be0c248b28749206209dc32385e088c30a6c1488f9f1cca398c02181c901ba4d0c00c94571fba182c8788fcd1f16582c7ee847327223f4a208c40907ea3f2c7f682951f42010c0e480dd1f1a006420886a308c111ce28880350861118602193f328ae179c3148ff11fce144401a843106223f82218c1490e6e24a2208c1c91f1a010c9f994570c523fc4b058dfd1fcd1026204829d052e3f2a204cfd9051e3fb21facf1b1e4e0a4478c40fb82e615ac1a2864d098201c407d8e20871b01c41a284c10c9a0e9444a88b123fe0d7e2048e2086b32f5c95d435582ea31aa1a8c37b168d0c5eadb83d2862b21644a78855119203ac3618dac858b15ec3bb834d27dd09461288d6884f70f74107425184f6253c44d82511b3a47a46d08d5906de1ad4656427b84a236748f48da11ab24d3c68542519a1609ec578825105aa35a2128d1e91b420b14367827b15e2) (ReplayFast.packedGroup 6 0x2141df86a10e8e249432d4085914a20243a3403383ee3f3c0428fd3006600ac7cf869d004a06bc12d82551da61024077846107e906be7ee860d07e244e40ff8201000e011c01e8f190bc618747c58ed308963f5c28881af113e21ec7ee81fb04663edc10f83130642544c7e641fb98ae47cc62d41f7810a00cc0158f9f066a07dc89c8201008e00f430e8f8b1da6555c7eb8241032e2ce20fbc223010a3f4c306802b1f3e1a740fb802510fa531c1218fdd1fae3b4c7db87890c5e146430284611e3107de0158f9f010a3f4c306803307e2088c34e84091f960fd402194571fba4fcc30e8fd70df61e2432d8901114211840d7c03522c9021601592b31f3d00ce0158f9f00664acc7e940338d3a00ac7cf8033010a06bc111825504b23f5c30182431f6e18bc7698401005a014c7e780251fba1e2432c88ff1206452c40d8d6125de0ce403e41af810a00ac7cf81af10fa3f5a0d7c02b1f3e1e4c0198ed300563e7c1018fd308023e2c89c91511fba14440d78d7482c3065c5bb408580563e7c34e840907ea010c89c869d08120fd40e4802b1f3e1a7420483f5008600cc7698f8b01de3f4c8a38afd010903be014822300563e7c34e840907ea010c7e594571fba182c07788a5114e22a441e8903103a05847e78197040e10047eb81a78c3a4fca0b0c223048a09747db8fd70c5e100437d865681df00a40158f9f0d3a10241fa804328ae3f743059165080245847eb403380563e7c34e803d04be3f5c301803308123f2c1fa86fb28ae3f740528223048e096c7db8fcf0c5e1e2432a88ff1202452c45080571eca04a402c8019013e562c0e48441010a3e2c8ae8fd2814b00f489c40338056531c7cf402b85360a5414f8fcb1e3200ac76981350066021e13082f2809b11041df4033852a11440194037838e16a2019c2950d3a183c14d8fcb053e3c640158ed303ee02b401b804d1faa167c0198135010e03bc052859b04761e2437c81fb10c6238c32a862b0c5e34747db40ef852a0a7c78c869d010e183c14d8fcb00563b4c01b804d1faa167c01981f7034e149c288844507862294453883d10c2058487483411acd0296a7582650836562c052404d8b3e04d40268087006600e429e81f701de037420880110bda105418b809e81df071c732844108c6116c0d385a90a2245744528803107a3f340af873f028e0c42026c1350072399429e81c7009a037422d87c10b51013673287c1016500de14a829f03923c62015c295053e3c6401580ef08c100ae14d82951f9600ac131863480571a740fb804d034e00ac14a829f1e320a6c7e5860f0b3608f42008473010e08dc11c8441006e1e1428b4239880208f4015860f077e229c4308926846f044409581391eca3f5402794fb006108a609c82f8809b0a5402684511fb90526131879906b9013614d82951f961a7414f8f19045201340e4859f032e3f3c0e3819302923f3411b82630612166c37c8238846f314c1a9835d06460c7c92d81df1fa208dc5e743098d3a0a6c14a829f1e3208a40e4859f21d2218c471885b229601340cb8fcf1f96183c13182490b363edc317805325de1954189830882931a7414d8295053e3c6411481c90b3e43a442f880910b621ec0a490ed06265444184c69d05360a5414f8f19045207242cf90e910c6238c7e5804d032e3f3c0c9878506b6098c124859b1f6e39ec11ccfdf1faa04e44514229839208a2026c295053e3c642308295053e3c64307869d008a00ac02681fa845308f411c82291fae004c7e7404d90be218441e881b040e0fc40b0850b009a0f4c2cd8463061103be0fb80ad047203bc430881b10be20f40aa806b0352065c0198473040e0a5414f8f190d3a0a6c7e58033032e08e4077885f107a218404384e10bda011459c881b101205541f883d508c63f542018fd7049a01347db967b00a62dfc25f807687ab0a5414f8f19008a183c34e93bf07aa142c30d874d0f12166a270c51102c111ce14a84518f8e3f7a103c07d0006056a0d3c5ed1f5102b67d282951f9d00968a894590c4e515c9f98223004a012c01e81a70812145443e824304aa11447ec8f9720421574818962b1f8a07ac05683ab0c5e014c03e881522962004a8781490626081c7fc4451852e3e2c7e98fd71f9e3edc2008d29032e014c1ecc8a9103a01f20d3c2231e260fd47938f211d8221f412182550c1a3c9478b8f1d080218bc029819700fa205c40e80b79142238c1df86a10cad021e7ee8295207500de00584e10c26021c321847308a202dc7ef8295039240f40558f9b07b2409401b84110a221c847738425080235d205bc45109c2021c239800b0f9207240e3859f0a1e17b402280dd016e069c29e86010b7216f43ff453d9cc60a5473f41a7808a037405b81c703921c5439485f5277e069c281853d0c031ef42d445f5a4ea4f243de89cd0bea2bac4c38af08beb17d425184b91b1917d66c184ad1afd17b681082951fa5143e3c482c7076a149c2888dfd15de359c1d3889923ca37846ca87fb006f00dc30982fd0a1e088c45388610c11167ea648f8a8a1f14448b2864d1b2d1146270847308a21f240e48f9b01560f646cc8511204911466c38af509c2021c239802700160b1c2878d9f0b5a12e42e488ed11ee22ec41a812708a20a543508fd51fbe1ca46d144518a2e1142287c1c70392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7243cc8e83082e49ea01ac61b0069014630d8149006b072406c8214805b01447f388fd1e3500060198297052200ac000802d006a014478d81a71fd5014612a887d03fe3c9201acfa11f5a098c00c82f4805b00d40008033052e0a4401580551f423c540568fad00a23e1c0cb80531f3a09348ba8f61005a3eac018c727019d00b6027802d0c1a0ff4018811917e5014e7c38197052e3c541488fa1005a1834029823100c23eac1fe83d900610186393822880a300ac02a8033052e014202dc7bd1f69015601a800100660a5c02a8f250392010ca2b9035200e01ac1da8f950352065c288852716f9015601982970d3a069c43e83f4806b00040198297052200d402a8ed51d82549c770405584be531c7f5403580563b3c01580011f5a00cc1488fa1052e3c54132813505fa00040158fad00660a447d080198e4a3ed2001c0551f423c5476782612a6100060198297052200ac000840107f600d400c800300ab01540ff9139007a3b0202ac25504b63b52001cfa11e2a3b3c0018086806b00d4028c1c91e2900d601a81c91e3500d6a6381c91d810066000840100660a4401580191f0e3b34a638f8c803300ac019801900020fec20082971e2a3eac1488fa10006228c7da4025a686116c01b401980020fcc1ff83fb080218341da8033052e0a4434e8025006a14440288f1b1daa3fa47f181370f120064220827922b9014601a8643298e3b040d48ed91c8a390476f81ff00064fcc3c48051032a149c6cc8aef00aa049c335882d0ebe236a02ac7a10ae215dc3948aef1b2a365c09394d3101d01465c1852516f900d67f894c71dc9000e09a81391dbd00060198297052200ac00080031f4207fc78d4003800200cc0018297006a07fc89c94c70402001c76085e3043a3c5c11980ee806b0ed434e803503fe11bc17984e705e900d613a82970d0a0a440f581ff006a0bcc17a80511e2e18bc15882b31e2204bc760802d04660532028c0351e3e014478882b91e5218f438b951f0439014632183b51d7204bc09983251d82109479180551e3900d615782b7056a3c5c79491531e21000e0008643076a00cc14b802b1e2a00d47ce804d1ec2014400182b90f2e3ec497d82f3064a04d409c80ad1d9e3eac2128055848231f2001c64300aa087431e800280ab0ed4003801100b6037409c8fab084a1114696400380063ec402a84451f5604e417b87291f69015630683bf0de61a1403d4051806600ac00082971e2a0364179404d82560bca01ac033052e1a1414881eb005618bc01a804d1d9e08cc05b80ef225e09d415982af029901360158033052e3c540009530806b00ac01982971e2a000e01a8210800300cc14b802b000200b401a821300060a5c148825702b9000e14b829100ca3b52000c033052e0a4401580010bb618bc00180010c5e176c01982970056056c028802b00660a44342829700020134317815b009e18b4111860d1e2a3e747d88249015a01540188fab0e2e08a202ac8a9103a01f40cb8210809b18b4317860d009a056c02a8f151ec23e747d8812b00c2523c2448fab0df21114018807b914e243435240558c5e176c028c25504863eec78b804328ae02147e3404d8c5e176c001cfa11e3601947dc804302ba0914a2b8fe3010a3fc2000c22300660a5c148802b00f6000c0008fa11e3601947dc804302ba0914a2b8fe31fe21e2430281c91f19000603d80030446183401982970002090c0d78f171ec6196402180b10256240406e88a100990006015807b0006056c111860d00660a5c342829103d63c547b08f9d0256018412480ad291e00041df88a71206195c37882f8800311c478a8f611cae396c30683ab088a1a840e48fab0cae3e1c24488ff1202240c0cb8fb111c21784450881b0002015436883c100fa048c3b4850d00a2236c416407b844602dc30683ab00660a5c14881eb005602bc897807b11fe240448188a110360f041df844103f6056c027807d1002055c103824304273c54108c1c91f0d081e78b81c91f1107ee1118033052200ac7d08fb904ee091c08882bb1da901ee111860d0cb2195c35086f9077e22a440e807b1f423c6c7dc8043048a515c7f187891fe101ee111815b009e01ec08881af1f6a228c7d541af84aa090c7dd8f170f12010ca2b8fc682b7056c76882431d9d056e12582571f3902de3068867016e21aa001c22303f603bc3068033052e0a44015815d00ca095c13081af1e2a02b422083bf0392227c45288a71f0e452c41e89030426084432c8003067e056a032cfa11e3600f412d94571fc607247f880651f1907ee111860d00660a5c342829103d600ac13a82b105660abc0a6815d03f6195c48088a1077e110422281af04ee3c6c09b8fe883f71bc437c81f704ae3c547d58fb5026a228a0fbcf671fde3f947f48ef71f2506be12b8f151ec200e409a936482bb3b3c76a8ec104aa010c76c945703923b9476680658f1201920a6c60d0756014c0ae88ff1202240c8a585e11002228440d950f09fe00c469383c100fa01ec0ba83030ed61a84221855f02ae048c41688311186053423e858b075a14e20aec0530c1a0eac32c86571cf61a84693815d113e22a43b0914b10022074a87807d00f605d4181833f02460c6c442882e81df18bc200802d0c1a39d40f486a12a0d019601a8064810b1e24306802d0482) (ReplayFast.packedGroup 6 0x2b1c80a82d517ce1fec7f94229868a1d8c64882c705f23fd48238ab11a6e2f92108c211194508963bb8671069a1e9a108c211031e444c6488379195e037c02b83f1032632443fd92e7208e1754739849b1dce01c45658ad10f5a09ea108d3611922084424d92fd1946081c02b84c1094e2b546d58cea843f1d8c1a292251ee1085613d8cea84270de437e421199221b1437887cf19460de416b80df03ee0be46d581330dd640aa103c3452be1080ea009616840346bc3c641ff82ea1d9c28092d107c507ee1a891b083d7211471041e987ba127416b86c72cb24c2486c41d5876e474a0d7cbc72541069e257815c829b46d446186c3095e296a034c2ed0676250a02bc05700d244845639275195e328c33c9583224249d4a9a94ff05da0534654415d86f605720b0cacf00fe2b52034cca300ae15e403485d319a901a602b816100d22f820b0c0570cf2126ca9a8cd9231a335c2e0802f00fe0dec5668ccf099633440aec6c3062a03ac69a40f385f23fca02bc05701e6058466b40f380ae03cc66a815d1556333c2e0807f091a2f820aec05702ba33620cbc7fb28590576651805716a2058466b815d00ae03cc66a8ca325ce2b3416a8c9082c3015c079911719a905761a295cf198103ce02b8b511946057466780f3159a0bb40b08be1034e33647fa8cd70aee174424d84cb032e33420d3c05716a205845f08173194603cc56682ed1a46335c1a295eb1921058602b816119a2069c3638c9082c3058402b815d199e132c6ee85d50ba21f742a190d2834f015c65180f3159a0bb437884af1982324417c80ed06d607da0b0cca300ae03cc56682ed16a2057466786f119b2058466b857723461744265814d19a103ce02b815d199e2d44651920328ca15dc66b83450fde03ca0aec44100ae2d4465185c1231a335c1a2807f17c21234079ced719b1015e0ae8057241615d465191212b062d5455082ed0ba2126c4bc897d16a617048c6921116b22d6c03f87630d862c8c07989491296239444288c924ce51c486c87032942346406f80ed01ce14d429483df0c921a7c8898dff031e0d9c5a6833b2cca378c8a7831a80af057490585750b824484a1595830ba246349088ca300ae33ac0b08cec80af328c24d805705da1bc40a6cc910e260be40a68fee832f05cc075837b062a0752079cdc71921015e5678ad115aa2b5c03f87630d862ac402b91b50f1e1f5c06f83671bfd015e56b876319460d14448892f1232572c35480570f5a2b2a02bc6490c8a328c56b86c31a322ac43b1842f12b6256499e936b1292252c29a83e1110a2324a3880df222637fc0c7836715920c7418d873700ae1bec1cf40578d8610bca5082d700ae219c43488dd105203cc3444195a46a1f520b0c3451dad057693a8cae82b70bf447c8f1a829b11c444386c719f102f607580bc8293316441b859127d904d62b49208824f0e44b12411981d612a41ee817326d2388207acad505b233da077d4a528ad033e2b4807126c502de5f38be90c9a2f82059d1551bdd02be2d2843d1a2a072c8d280831f7d02b621a9218810f12e4a0d408587160e0464a407d9db239447dd407b8bde1e04188832e80f315c43ab866680ef06e40bd849f2835019603883dd01da12a4092928308fd018619c805b9f82388202acc99156203b45f2405385e60892028c03b02dd013e02483d2809b05d471040378ae253bc3ab852324be1e7c30d92c502da4b2201ac4d3279100ce5a6817b164500c6216842f2432337a016c3dd1f0a120466f842d243100ae07584cf1ba500661ee884280271a2c38586ba800700ac019829700263c540008fa9000602b41488fa11cba39640e380191f5604e40184019852e3c540e481c705223e8472e8e59006a3b3c00c8f61025600c200ccf870052065c1d782971e2a0a447d08e5d1cb202bc0278119005a090411880191f5a3e747d8861b0c6e07c415c84750f6603d42d4882708be20649b983f100f100d60e38e5d1cb204d4018c05b006100b67c3806b009e04640cb8029035201dc40a882500b602bc14b8f1505223e8472e8e59016616a4018845f005a09cc07a847108ea10fc3498fb0805b2cec5c682f10d422e5200cc22304820bd43888fac8027000c0008033052e0a449598fe71e42004c80e90030086515c81181c91f22549c80f87891cf239dca638edd0352065c5c187a10e522e043508b7908b61ef401b4013852e3c840e482971e4207fc80182971e423e4424d82911fce549c80f82571dba06a4212840302c1000e0008033052e0a44015800300263c84465820280274fcc0ff862921fd000e0018e591cba3e8478a8fa9008a00640098fab08c6037402d80b28027006400980871d9d004e37c80190c06100c0098f61006a01347ce80511f6200b417c40518c5a195c47f914b056607a2026c249009900d6111804c802701ac06f80af009e046400940198c06044409a812b02723b3c7b08fab015e013c37c801380263ec415c84750d0e006407a40139d9e3d8420180131f3a092417a802d8e2a3ed2009c62f0466195ca82912e8007000c0168f151f5a004c7d44019911e20aa009cfa104c61a14009801905f900c6022916b2685004e7d0826300623eac035811102563d84057804f006a1bc43888fb1057211d407a882b111e1b5431881c9002500d60288263006a)) (q (ReplayFast.packedGroup 6 0xb45eb81bb2c2203fc0c48061006227844ef805719910186b08818901fe2f5c0dd89ed13de33e402bd2bb09b6072c09f803b189900c600c8cad2c22154c01885ad0b56338c67089e313ca337401bc7f7006d00c694b894d23ca58440c19489169500b600c802d197632fc65b8cb5098e2d342b2961911d600c465c80ff072a37fa018c7ad04ce324a016cbd70b7e00640c791c32226434cb088ca301be0d9c02b806119e2337c6638c9119e6339c3fb87ad0d9e1ddc01894f51296232401694710902334c24d83db0af619bc1628555085224ec0978eb280c3063c86983672c22470c5eb80611986338c4f189e5192e336c3d682bf29ea3374a03894c80c3063c86983672226037cb08805b9952127c02d88c3119223ac4a594b30a5610743e987ad1929016e217849f0b5a51c423d86cf0a5214cca428c9480af006467a8cfb13da27bc67c8ce519da1ddc15f87f7093e10bc677940511d6230cab7847b19b20f6c2bd84ed1d7e155202ac055196600643b18057198e32d4661818f192a58446518fff1989015e02b8367070a434c0c78c9280af006402b82511975015e3d6932f129a47942b19619194d01566598313098e2d2c6518ca106ea1eb415e401980aa006405b805b25ce32bc08580572406150c7154057a31a042c07a80571b564b9c651810d00c20dd467d410d8676483c49791b5192204346e384a719d904361098d8903d233b2085c7ef28ca1232030ccfb19ee33ac8818ce280b7015400c80b700c2006c8c68ca300ae1fbc3fd805b15422d645ad8b570452324202dcca300b62b5456b8ad306ea087c3628ac480c3015400c80b71946147c8c6806115422b548d181750ece15ac02b94c10baa150c577911309fa037c0858ad30c9a04342658ad10b660f749ae410da346150c869848d0729042ea608aef09fa175424d8057208e50b45688acf0b660f74217842a80c3147c8c6805719220dc416a806116b2042ca16810c80c305d4030410d8a3e08442468b5a8217324416a80f280b7016c07a810b02ea3884119823f108a5664664405b82162d6467b8cfb02ea0bb41ba805a82170ce419d8b5881f70dd40ba8e212676211207ac76f0ece33ea05bc055193d01a63f790f480670bb41ba814d24ad006602a8057231a0fc400c92e700d22fa45ee8be7016e00cc8c687ef010240da019cca300662faa034c099194646340348b59197a4b9c67b8373067203d467d874b192103d68c687ef047901a6973918d19ee32f402b95350af253e46518cfb0ba2338c11d84d9220633aa019c7670676483c49791b51b8e2f6200cc055003215e42e98ca32a6a463402b803315aa2ac45648ad7287a2b4c19d8200806715e42e8849b0ba6328ca9a918d0b8200cc5ee8d49197e32f40ae807f1972132c65b40338af2174c651953500ae0fc48c6803317d22fac5f380b70ace0cec1ba8e26806715e42e885d3194654d48c68057047600cc67d82ab199500ce0bd85b70b82159c3b38033040e33e42658ce907ba03ac08640338ece0cec176920f17aa241a00cd18d00aa058400c8b5916462d3401980f50ff61fbc6518b5700d22d6a07ac5c1231a2d6403f8b530ece015c2b385d509962d545a78c59270900660b0805707e246342b4807101ea2fa45ee817507c64a3c3b38813016e1fec8238e8b1d0e00645f240f582c207ac07a9047021632647b940f582c207ac8d1854100ae17548c680fb047e03d488540fb80ae463407d8ca283d7463402b87fb0fde328c07d823e82c3463402b85c115aa2ac455081611592159c19f81eb0baa1fec3f78ca315a608fc353823b0c9a08c20f5c1730b6e463456a833f0ece015c27184cb15a62b44326920f07ba24bc9ae91af1d0e1fbc56b40fb83d6352407d8cbc83d705cc8d7833903d508fe67d8cbf15ae2d6c9fe8cf8847b0d5c6f4900e84770dcc1bd8cbe81eb328c648923705f23dcc7f980e905ae2b4a040c7af0101015607a8cb30fde1ebc8b78ca30476324402a966928ca51b402b802f17c62f9c0f48be480ab03d4659929106ce1fbc3d7967722de328c11d8c9100aa59e411e82c707462244895823f1932346c650423f81ea32cc3f787af22de2f6a11ec10b047a2ac45f282d526a508f664c8f7d05aa2b1a02ad5351946324417c805516ae2b4c5f38239868a08e202ad5350fde324416b823d047e15d42eb923709a201547be423f97c22d444298cc0847b1ebc3c283f10c9a0204853423ba31a32c211cc1732cb908de1ee84a70d86526c99e423380e21934260920f126e24e4891884b06bd08c62cb8912842b0d14658420799ee01fc67041f78b52116c9a140f5840e32443e7823101ea4b9c890918d16b233dc0bb94ff0cf21b1465182f50d02311c26c82d70dd6429207ac23101ea1feca7f823281eb08c46488233030e19e48c68ca305f2126c02b89eb13d22b5467b80f506f20fc436281f717d2444c27a8ccb01be132c3d6821483ef03a40fb4233a31a2d62118cca304621fec5a58c910cf2126c02b8213195d08c664894ff04624b9c02b85d516ae126c1094231a9fe32441bc87cf15420b541088b5705f21b1485486eb04525a445a842298982084a108d4ff0ec649d45a89047285a2d545a980ed047d081e651918d1962015c64883790422081c04c92e717ce1b1410f4207868a084464882070452) (ReplayFast.packedGroup 6 0x53042a1849b2226037c0268a8712e60434548404d8ad20f742d9804d08f61634217827a809b0d1446388c923fe252cabe8975009a29320a5d5651325039e251836d037203ac06682e11091038e8d18543047500060008a16800b158c1b681b929ee00bc4b54001945e09045118561276223ac461956f01be46d489585ad085e129450980a7000a00040718a4b06d24a5c54f954d270626fa071c0e326c226fa071c1b9204e2802000c561276223ac8da957d118655bc06f88ef11da10bc252800122263a142a18171031e06ec2d6954d089e2a4c5268c6b133d00062b093b111d646d4abe88c31f0a1af447b889b11da22ec21784a50b5a0ebc2fb801d005e27043d787ed0fca409414389a506ce00047ef83a3051e114a002ca2f0482288c2208a13014e13cc2b093b111d6230cab7800512e603b450040058ac24ec447591b5094a55f400289750fda40ba002c561276223ac8da957d118655bc1d783a90bf600840768a030ac24ec447588c32ade039c07184a507ba10bcb168f850d7a23dc44d88ef0f5e1fb475e90bb0fca59dc86b83b906ce0c3c85581ed02960e84002833b068a05fa120ca2f0756288c25285611426090411fc0a70b9623dc44d864f1402257c42e90f714060db411f89a68483288c2528561014e27ac4ae89d3075a0daca7e82d50ef209044d243ad93d621744f743abaaca287a1c5c36b2c01027604e842286bf1504a51910a86b755fca2c956082c312bc2b3864d07ba0582192c3af076215d427486b8864706e40b995e0864303b423e4315872245bc0c790e6861306e4b13430387ba12941f642f7875e0ecc8ac42bb91d64ec2128c5af04a10ad60c186aa85670ecc28281c50b5109f64b88a9518fe26f213dca4704fa2a22053c0a71425097642c894f10aa23243618387187e11fa053d18d145e0acc05389aa84270dbc13a40a786da288c15982130afe0ebc28283b104ba28fc3b9956d16de05c48cf88552256232447580a721aa0ad42e494ef175a09ea15ac3af0b0a16b47758aef15024e64aae86bd2aea29ca12ec36d14460a048e284ab14e216ac12e421384260acc4bb836d14460ebc15a94ef0502265c4cf85590ee61fac3d783cd13010ace10982b304f2262215bc3af1dd50ace1098a23075e53bc159899f132e1eb41b782b5280a23ac8da94f513010ad651184ab14e2266a159c5bf2a82131a13cc1832ad909de0c786aa84bb0ebca778a8e84b315dc3fe88d4848b13b4a0b421384ba26ac1d794ef048a0dbc3d68a23231a55ac109894f11ee53d494b827504ee09645248a750af608c212cc3af29de096213bc3af29de4634ab58a2304ee12942e54277a31a27f2109c81314460ebca77824506de1eb413b82af042629cc86a88eb236a53d44fb4213875e53bc511918d2ad6243c1b787ad0f0a0ea425285cb11d623bc8da88b10faa53d43e982750a621af436686c90ed209e44a889ff0fee084c03a80711386257c1a682f10ce24fac3df872c84270f74252821284f30dbc3d683af29de4634ab584a50b9623ac8da87d30ed21f5436486cd0a6209d494b88ef11620f743c283a904f2254c3fb82b30427084c0cf84070c0e0d0499242b3875e01d44e48671285240da157d18d145d09f60ba93db252d09de40983af29de4634ab5857b046228bc1d794ef06de1eb4511827704f225348f290d50b9609ee2558a8e84f34a5c13a8d4884ef15ec1d783b10fee29c433785cb084e23ac03591b50fa614c43af819f066a46e2122c245147d0976511824506da4774895885911d6253c07a918d04ba09d454c90d5152509d63d686c30fa909768ee912b11d603d48c6956b145e096686a85cb14e22a3a12bc341249909461d794ef151909361b589a6849306e49764245875e53bc8c68a2f144e553486a88eb225647744d542438722496a086c071021909068f489dc847f47a44fa423d89c6506211dc109222508c63bb85bf031e56fa109c561255108467998f3f052a3d3a103cc9b0b89080670786c71a5507ae1b68dea819f05cc067416198ce4a1208ac1151d8105767a48f33051a3cfa0a6c27d039504361ee83b7085e4ee4456847a82171eb499791b7297d03d61d794ee816f1b0c81f405581be444a016ccb31946220402a802c80b70ce46de405580aa016c04840ad8d8621b202dc0ad072a37fc06f80ff00b502b60c791132c22037c02dc05b194d024600c8cac80ab006402a8cac80c3243c3e1955a80ab06ec969815500aa0182042c4ab0d860f1a02ac6f100aa0ce46508c9f0f5a063c6489611110e015e16b819480ab15941d08891112a22648da91ff23ca2d040ce402d805a32bc00c8cad196606ec96984e701b21adc2378049243210dcab2805513ae4c0a02ad219086610dc2d1859d09ce036435b846f015a55940dd8ca325a616fc869839500aa32c43fb92630da6137c2bd88b50ddd0156869836717ae16fc2b1876300aa25244a788e51136015c1a2806181222d2a02bc0490f220e7c32182c70e5e051437785e30be61e0431d95d50aaa10641eb40558ec655f43eb8cc50d9e3252018c2f10ce21cd2016ccb300aa00b40188057003232b41898061016e02142638b52816f131c5aa40858b5a4a5c4a691e5093e1722030d297129a47942b28ca92762329a02bc019198e33346618cc5010a1dbc20e8c948063))) (q (q (ReplayFast.packedGroup 6 0x284c02a8563144612ac2e588f7113608ec8f48a0282ff0154509809d00020fc4511805f02fe288c509800100aa087c10c834507e2017c2b185c1013a029c11584ab0b9623dc44d823523d2269c11dc36b23a108d61158a230bee17c437287ff1e1e40fa115c9bd23d22a7210fc0d905ed05fe4cd81ed095621720a5c57d2b26556204ec0550002284c5118505076205fc04e814b043e15f45b783af1dd608ac577836312e908ae8708563095a172c42e88f713a21c8c44d843901c60db44e0421f9446284c000805502fe02740a5821f12aa12b442e8c8503d9087e5118a13000201540bf809d0296087c1a28563075e0ecc7768765043225d46c493b111ee226c501836b243d087e50980550b3202745098055144600040bf814b0ac6255c256823f1349052e1f883af2aca08aca2d8219029647a402f8977136e158c9d8824d11ee226c475912b068a47741d289a1059e269a0a5d5650ac6052c6c489d1276223ac47b912b113647744e0818f21a60d9c37f8a028433217424f8a1e8297052c4cf849f10b90276000809d02fe01540008a130a0a0ec42be927521c208ac5b789cf12de2a641a182e72b9d05fe02a8001142605fc04e927521c208ac52488ab139e25bc17382b51d4e26ea04eca2f224202720bfc0550002284c5118a07075e0ecc0bf8219095a127c3b2896c84330da419d8563237e172a0f6c9772a9a267a0bfc33b0ece158c1d7800f00420ec400e80172aca13b40868895113223948f2879121aa4ec432186c114fd04361b4833b074102761d7800f0762005c2ba832509d20272083c06b269503f62be8b6e81c706ec0c192e903ba0d9c06f821881730da41244055814e5372017d1a30f72243a002c7ad06de1b0c0ca40019426029c511800100aa001401780b9152e29e42b082b7133a0fa4475912b236a477410989bf2a9a2a7a05cc005056e284c0008055000a038c05c40fb937601fc54140e39446029c01785630956172c51180a7005e23ac89591b52afa26241a291dd0cc2018608389b4805f29dc54d8a950ace129415b899b10ba172c54e88eb22564774aa689bc800b0004519805500020014a6b84f1142601840539655144600bc07186c713ee0ebc32690b713f20edc4fd40e3814e535c278965501c61934a5190be81c7535c2788a7514e629bca0288eb1186288ca3885f7003a17c400b828713ee1ba41b580fd1f1e42c44da8391044100bea6b84f114460ebc2fb85f10dca1ffc86190bb0d8654e2002ca130002015403080a72caa288c2fb85f1000a29cc547864d005e1b943ff80fb152500be5118a1300aa00040308c77000a553454689b906da06e4a7b802f15dd0016509800100aa018451180e314ea29dc255810d000a26d2086d40511d646d4abe8107aa9a29ea071c055142600040308c77014e288c05c85ab094a171447591b52afa041c08680e302c3553454e40e38c9a556c34e957705ae038a086d65509f255343ff96371539041e509800100aa018451180b9094a31dc2e288f711360ebc1d9810709f2119c34e810d06da06e4a7b827d0d6a2572086c9bd04d2255a083c02f137a1934aad869d2aee0b8c4d240b980aa029c0009655142608d4083954d0b7a1ebc4dd88fb005e2a2c511801712de02e427c80eb1f01041e2fb85f1152a288c54c86e50ffe03ee36190c681c70b8c4e94061814e288c54b8a9b152212aca0288eb225646d41098a9f2a9a26fc68d80f1140101560008a1300aa038c07d8107014e288c53c8a9f07ba129c10986c31292252c8ff88c9127e11fc54380df00c2444c13b8973056a05c4525899d06723882083c0fb014e5954511810704ee0ad4086836f2afa1b0c4a4894b11622324933817f12aa05844c7417f8d860d1410f8a45006625aa086ca7b12ea29344cf82ed06d20e32083c90f0bee17a403086bb0032041c6c48a7b0d4219343de90c4820f0b8cabe86c31296499c0838a6f094256f2083c4a7247d03ee48787ab014e288c53b8a9b153a0dbc3b180fb00c22a1462a89fe81f72a6c54e87630ace288c1ee827712e2352419d80fb056a266a071c0550b82000450980a71446038c4de8a9b153a55f403f894d150a463c9ba899b29f243ec4b840e380aa284c0538a2301c629e454f89bf07ba129c10986c312962534464918f08fe24fc9ba80eb150e2674a7c897281c717dc00085f100aa1b9405396551426288c07189b51382129c326957d0d86561c4a4894b217e26dc45888c924ce13940b0895681c7284c2fb80010be2015437280a72caa288c07180991446007400b81070c9a40cc7b686c301d625d2071c5c100fe29ec537957d12962534464918f26ea263ca7c867912d6126c356405580021fbc1af91a2809b41947ad82932131000650980a71446003c1d98505003a005c00085b9142e4b9c0269535013e015411e87af01ba00642d481b501c604341a281ed02fe255c03880cd1d8105fe24e83dd0646258a071c95512ee264c25482e106da03ac066884880ab1fd400e801701c501363fd942d014e288c02694ff07ba17044aa8993133a267c254842f2afa01fc4a589771192468c23d854300a901360538a23009a04341a281ed093a05fa0f6c96d023226da0bfc5c102fe01fc4ab417f87ba0c8c4d5410d87ba2a1c4b989bf093a0c8a026c569014e288c13b91a30baa) (ReplayFast.packedGroup 6 0x13c6a4c812089d30bb49354027804e048a234c09708d1133e8d983392545125e2c6936a88bf4dac2c6936c888b0e1c13a43c38af2117a145c0630a8a16a41e18bf083c3078436f828a83c303fc8898551031e133c2d2839503c10846222908504220a4c82e428b81fe136c24a84970b4a36a210dc28b0435012635986b729de47f402492c527d1137e1d984de89230ec41d984910001138639893370c82050226fc3b1099e0002268c5b31df9131e3e587c3098d133e26d8492898f1d0494e447f8f663b22229c00320110aa689a80bb0506532c15480bf20e50a46148847e851b000c14c828d1fd90a660018fd8851b0a347d7421988a608647d782991e4d114e7d0870f1e350a6e14d845289470a0c05d80bf03b9085e3d68273070a085ca0640efa56603ba123c03d048e44e2245d0c90bce590a1efd43f07b70f7c1ed40ef81de479a229c45309160a7c5a2448b9e620a5479e447f88fe415a242d1110b51120647692ea88ff427c14a907c88fb197c8c842918522417c146908a85230a44a3f447b8c4e4fca23cd135050a0a0ca3d80bf07a5074e1c181d28297052c8d141d381d206e40e991c9103d11d63b395ca88e703b410744698afa4b3a231c0f708c306ec95f4443a39e110a22fc1830355114e14d905b21020a4c7a6445182aa0caa204d0e52c710fd620483f486a32fbc1a8845106fa0e2460a44519216303a225c44b08a2413414b8f3488a30a7c14a8f4088973d4c82f8293211511161088297053e412a221c57b0ee61fc496144418a8e1a4c8fe443faac22e1cb3d4431a1b6067a215cb131c4a03ac61a44238e9e1d0220ec0031e4e3f641498fae883715c42aa4417864e1552208c57b08450ff62b883fc88030ec400082bb079a1b7c24c43fd87fa1d643cf43ff9f8643c21fec61b0c32479a1fdc36919fd0fce1b583711a750fc66998ad905da3432014c029086107e60fc88e919990fb620a819087d304cc88d43118a0e142418843e18a76588a0a9c1c90046071c0a943dfa5f241ac147908487b74be484e429b85360a6414e828f209d0a6e14d8f37051a3d0a14dc29105363cba1ecc299053a3a421eac343179d0f4e28185a8879b005c00e81048797055460943c78fce23aa1e1c5bb0a8a122c2d443c1874a46143ea43bf872659dc1cc415d82ba0efc82a828f20950efe14c829320f50ee6242892a861b45cc18643ad80e23c321d5c0010753135c990438d86f617721afc7ed10450d465f788de85030db4140432b8ad60caa192c2b5190d087e10f83ca84a316b412843238fda44da126c3b304990c3e830800085ef536400040c181821a6a173d05900010aeeaa28000856f4ab400042b594fa0002156c2d50596328a13ec69727ed09ee2b9958c80db157c0364277897611e20a1c565028509a62d79312849b290400042498ac20fa2120c56524f908fe7b380bb1f9502363e8921b011908f6774940484771dd431b873884570bb40e883a30a5a27120a7c14f0a3601240b7421985360a7478a41c3817607840e1828283db1ebc3f687e482ff03c41bb81d2829715048854121918e252411b41078d9e0de43eb40b780063fb202dc56500b646f4a5840a78f1e2cf204ed4e706a223aa034c5611f0a230c15d405f86e2476a02ac0f10d9e0e3c1568d34800300045054033875e0ecc27284688003017c04e80550002284c5118069006628bc0758d1b10b2253cabe920b00fe2a146c482ed2a6a214c4c9403380d204440198277135501a6019805f013a015400080a7144617dc2f8814b00d2041c4dd91e90dca2a643ff80b6820f557c13b895680d301fc090955f241625b2019c05f013a01540008a13014e288c019810700fe0484aaf8965055601a2090c96f043e2a0a034d55f12da01a44ba4107946603ac68d912b11220db417686b5120e2772019c05f013a01540008a13014e003c010801d002e00cc6a489ad1492557c15a896513160bb41a295cf02fd00ce04e8a33014e284c0008055013a017c09083690676288c01980e3112a23948ff810703da15d48d187bd121d041e1d783b1137627042ba953512ee140408383e28243052c09089bb2abe255a090c121112246d4abe82192a9a25d210cd55f03db553454c414b92e2557c54a412186d20cec35a823b12be557c4f340e385da0e9202fc09d00aa000450980a71446003c010801d002e158c071805f045607b415a85cb11d623dc44d8219029626f44d6895705da048210cd12b06da4e145b8896483db08ac2b185cb11d644ac0f691dd270a262a0f6c56303da172a0bfc00f0042007400b823e80bf038c02a85631426027400083f1014e288c02f821f02fe07b440f93b109562a120f6c3af11d623bc8da88e523fe55f411e82190ade460c8f381550e8637a458c953703d908f647591b52afa003c010801d002e07b411e823f935a5534526423d868a08d61b491c0843326e4aa68a9282ff006c4d5414b801e008400e801706ce0da497489ac81c7027402a80011426029c511817f0afa553c0a585630456172c42e88f7153a25d417680e3190a27020bfc05514260274511817f0456217410c81ed190a255210cc0550ac6284c511809d0456172c475912b10ba0d148ee8218845712b425589708433027410c816182c226f210cc0550ac6284c51184ab0b9623dc44d823b134e)) (q (ReplayFast.packedGroup 6 0x1bf66c48b8d13061be2317c5c10df61fbc37e807f0d8218ba37ecb151c620b8436446fb966601fc5dc46f986de246a353c36f0d4d1a963f786a48dab06e442b46a58ff61f243de801908ae13442dbc7851282115c3de87c90b722e1437c86a503761b4c1ab818f05f216dc36a46f9a2420364272846f008a4acc20e46f382e60742368c6d106de55f44a7889b2b0a2bca368c76315fe18b456d4229a4160b845b9836f2afa253c44d8229073d115e3de87c70b7215b48f3967b0ba2115c0e283d289a31e142dc86c1037613443688345247a2b9417086ed8da60d5c0c786db85f21b5625180b68da74024737963900051b463668aa289a3482c0dd80d9240613942378543008a4acc26846cd96e60dbcabe918521ed1b063608345247a1b2417082e315fe026460e46c9868a48f47fa8bf88d831b0417082e31546026459946c196e606bc59346b98ec601fc6d88dc28d5b361c6bd93e11b211aae34b8d0e8083072402046a9885e073c4a346a7a46a55f2352cc0b0b32357a351cc2f00fe381a336c66d16551a7e86985430ba11a5e59f88910bc110c62b5834502e610c2149c697052a0a4c7ac469ba12e3d1414f90508d2f418c14b8f3884fb16f43ef827c8b171dcc2c5415182a20c2a0e0c1890381124e1d883b309251a3e0089414814319c433780a087cf15ec7cc91a107cd1a2e34c87e08837140c20d4689a606444a0c5c18b06611a1e63c8a68843b094c10e46858c463022341d5f51af51a065bf83391a8d19f60bd876f2bb503c60b9807f068a49a46c440e995ba03a40788b0683a306e40e84677957e380a336cb9d00fe2e92335cab71576193455c446780724d0a0f5c66b08ce07ac70c466b985631041b78c1c88cf0dec1c38dc8808b44d4233846b008a0f5c2f282888ccb063c251465f9b96026460a465b800640e2268c4d1083919666e58dc91b82371432bc2e5046d134643f828c888b1eb42688947088918fe0388569116247fc31f450f8a1e342a090cb0b160e2c0c0908b088cab30b46138c23024230aa15cc2b90fa9179e2f3867a8ca72ba40908aec8c8f384404c8aee877b0ef436286c31a490ef61de8e0a8c8310cc7b4463fa66a04d231ec63d1a1a1b0c683463d8d8a1b3c6c7445f894e15a43b786c307ba117a24bcd650a4a3582090c7630d8604841ee849682431d8c2da864d02420f7463843819a7a0e046a7463b8ece0cec3c846378592342a18ec00101fe137c187420d801218c20bec20d02fa0c7230fcc170c3e306231ac4a7046f193411b463385c20b8c59045b78b6e2c8416a8d388c6310dc9364519895e193428c41e983d2344230fcc69183505fe0bf80f10c3e2152317c7fb0fde3102316c2d72bdd18ae2b683af00020adc8f387c5225108de36187031232230c8da82368c530b5c6e386c50e090d561a28354845357d45c0822916b9186e1d08bd50d5117fe64785fe889f186c573414b8fde052a211c771084509769cc86d70db60a94000919083ff15ac0ff41cf8b5e113a039c5bd00e5045e3d6825c822b064c0e740cf8952033a089cec50226045c08a4627964a14645984623868a2c9a310cb9906da2cda30fc8c906bd187619d8bf68c370cec571435ba5660d6a1aac355112a36f2083c0ed020d182e6a48db71b7236d46df82751b5d041e367837905aa17840838195112214cc2c9965a86071584181449d8d9e182a1afc42f09390b9e1af872105cd186661d83dd1865185617681ae89ff0ec41d984fe83a30db40e8422f8eae53bc3fb822e8b6f0bb42db46138fee0344647857f2a9e473a308c3791a85183e00084db0921127624e93268c1b0ddc6f344cf86ea133a23fcfc321c501263ab857124be481ca7783af0a4628ec6be8049232e11fa305c49f0c1651ca13ac36f292a09d2295d1ab074214dc295926e8c174e342e442cf86820b3c1d3449389260002304c37506de36ba303c36f06f6307a302c377059220320d7c37b035d180e8c3859a8c030b2405b4337866e351a2fac371238117b61b882ea8bc30de41754107a46a041a28ec66f0a391776337857b0a390f961bc86cf020e0f94a7a45db907e11ba2e9c2db101917367468bfe860f0ce418340678aaa18fc03345b785ae2b822d3c2d71019015e362837900ad1686217849f204d167e36f92508b3b0b8c1768ad48b370b6c557459789964b1a2c8c33921b64372181c0f1060605fa200c3b308010eee1dd880a866f0cdc62e458f9266351a1b9c37302f607422c6c0ed29e1162e2bd879e8afb03fc4a2456785ae0dc41d1455d8d8e55d229ac42f01e24f7c29a93508a8f0b5c25b87028a7b0ce442390dc8a734f9c08180228a5b01c425481248a531eb40ca427784ee22fc957452589820484458856b00e2492228cc3dd0a3106961c8818f0efe16f426e937b034a078c2d085a710f245bc2e685548a3f213445b451b8a664d7a04bc57d012e248a1f3c3e70ddd00ae361802a811b1b0c046451985b22c72071c56301c5145e9fc880e8a2b2f1c475880f0a5a14ac925451186d60baa068c34f0eee0342287c76f042d0a6613982988a1b046c7f14507870a042a27fc499000109b63b3833f04d90c1e1ba8565074213cc18344f9a19e433208ec56523660ce42678175129225348ff91e5033e04742e544f38b0e2b7a071c80f237a038a24bc58f092d) (q (ReplayFast.packedGroup 6 0xe5e5528ba717362e7c5538656830b328c19a842705260e5c0c243c3808e35b21c0caeb00fe2aca1aec57927950c7e1008e188527272c86841e98af24e2a0d5cba501322caa06bc7ef01ad054e17c850c81af035c08dc0470ff635aa06bc7f901ad043e149869a81af043c0dd8381008e1fec3e487bd0032243c08d912117ae06ac0e480d701a60f0c1ab835d08ca063c18f887f2b76054a0d5cdab121e06ec0e581ab06ae199437582010cb506ae507939a8237006408d81c907862b9c17285968237006408d8357031e0be425183f482374ba40d58394821f0e0402387fb0b821f243de87f90032046c32f81e9021e03642ed835b0d420e648b4901683d31fe408d80470cbe44843fd87c70f9200642e084572cea10fc2ed835b0bc6179435086e5073245a41de90b4821f197c89085c105be0d740878255028a04f424d84d909ca037c0f4835b17f602640b98387022e3832087c65f05be00642dc85c10732043c2ed86a106b645a475b8ecb0895043e89284e508d610dc09f93bb222a043a16fc5c129f20b7c1adc6a31c350b7ea7c85db0cf2136424d85792242044432a80990c8e06e42228e0c8523309435c8e0482371fec02387c90f7a006408d8ae705f20a420f4c1e917490a4617281c70b7207de05b8e672c71046e3fd82f90235075e89a828708da17949d7411b80321ef43e487c70b72046cb3d835b038a075c14d411b8f92006402381f725662b9ca4586a10236072c2d2846d1ac5046e00c87c9008e1fe41c087fb0f7a046c0d581f72196514c14383f483ef086400c41ab8b7215e40c3834b03560b7c17e81c50f2618a208dc357072e109c2bc811b2406176c350901682370d5c33c8427072e16e4573811b0392071cada81f70b52010c89a82f90521046e17c811a84030ef410043d99d5a0f64725411b872e109c7f28f1f02363b6a05ecd671a9e34f46b08d650ab606e405e4381870206ec2dc87c90f7a1b4c00c438187320e022edce0501323092226cb051615023629b808c870311340238d6f08ca0e04800450d9db2143478e4427884e39346d941d7a26a0f4a0c2c5b90af2061433c41178372045c0eb444d808e1132213ceb1084d11365fd8d4f1ade0e1c800443b8bb608420f4cba7173607a45cf442b842e2d8a213ce99181d0fa63b3925c87972c043798aba84ff42cc5e04269831e0e52109c6fb179106c63618213032a2534176918f15464dd455941a995ca2fe40d38d5482ef44ac5c08c0726ea356a023c0470af21feca9a86790f8e1f243de87f9003205dc1e1938b25d23a140e480bb072a0d2c3c983e9053505deac5953502ee369417181b129f236243508c0b2a6a53e46c4867909b2448424d80991c7a37b47168e370b5e0db41db842f089a09a4460815511362d940d441b1aa6a05dc60581770af209fc0c381ab036207241a5879305fa086213fd5351b4a0b8c33c849b0af216e413f8397030a0cd41cf8891112a44ac47283cb178637b21e5d12b04fe170403f8d89241613c46af83cb0ece3bcc907842a87972be451c8dba82ef562c33c849b2a6a15e42dc860b05c6109ca7c912109b20f2c0c38177035606c40aa83350c122f4c21d8c3d0c3230e44598c328c13448404c837b073e224444988c3236a197430482131c4638cc6098e2e8c13377c6ec893f1ba10f2e171827f0796026430e843b8df2187a1e5c609128e253c32e889b073e0cd40d48d991b0e0f2c6bd442785c6109c0c381ab036207240e2834b0f2618b2213c2e304fe0e5c0c28335073e19f444891b5084e4a5c5fc4427981a55f46084185835206c40b381c9038a0acc2a48551030a16a489a844b03de4acc5878fbf0876109c468467d85c60e7c44891b5235e34ecabe8d4a8c1715e42dc860b180e02646d1460b8c16061c0d581b1039207141a5879305be18b617e8629853644d42d48e8f1d5a0a7c723460b9a92301c33e833b1b45011e02387fb0ff21fbc3148da28c13182c304876f252e51bc6ef46299b4e35743d680571a1d165e0dd85b90dd90ca617187ef0ff2105c19444f19a62165c21981c707c1105e60481af1ab90ca662186f31bd90c9e17686f283d31d8c27840478d4a1e143fd85b90f8e1f243de87ef00321b040dd890f064e18a41a286fd22422f5c6d58707008e140c2b6846106b60f4c21f8041226a178c2f5821107de03dc1ab8329082d011e3508dab22420d1417187850b72011c2328367073e2254472862d1b2607a46be462d8ec618b437c920f1a2d011e0dd83571c5658ac75a8189039205bc2d48047226a0842383c2e31b121be46e786351ba91bf637e86288dff2bdc37c8ae48c530c9c37f8785128237a45b98763031e0dbc8898b5d01be09cc31446ff970a1be45b94327921e06ec3c285b917020d1437f912117ae1c1c230835b2cf60f4c21f804102ca44d42f58023042203dc8e1832706ad1c1e381870708ca0d9c6d2870b868a356cabe894f11360e7c1648d0c8e0f44840dd85b91c56150c2a485d10b52126c2168d5b1b4a55f44a38d97039e35e2381c3451c62375c1b7957d129e226c1cf82c91a5d1bfe5c086fd868a1e142dc81bb0da60d5c0c784a300170be400546c18ff61fbc31780990d8118be3f785c10c5e1bf437f807f0d831b0460546ff868a0b8c6c486f91fea306237ec6fd00fe2cdc31186f91651) (ReplayFast.packedGroup 6 0x16e42e087c90f7a1fec651801f141e01142268d63019a2fec33b807f0d4237e470883b71d76119c7aa4045921e13d200fc02519461fec3de87c9008200cc02385b90b82026c049958305ba0bf400d844d06b6358c00f86770d4258ec7569342803f309c6148c2b0b5e007a019c007004a00cca7c8b748067001c01280332a6a2dd2020c007004a2dd2019c7f90ff6001c01280470f92115c15b8ca3006601042bc86791a62126c26e8d6b008a2c2c70d8df91b9638343d6838701d6023408b40459ad6126c651804f008a07240448b0d1bf6383c172864d276e34aa044c089039a328c0908659037258141c38947111a00e413883990895013e6b780bd024101166b581cd1946031c16e82fd21f2591448f950301d23dea020cba5174e2e243b181b9085500ce01287fb000e011c01985790cf234c424d84dd0036043a019c03d165500ae6e580951c19001e01280470b72001c3e387c90f7a328c015912100660114281856d00810116890802519461fbc3fc87c9008e17040c881310bb60d6c32f86a117f602647088df9076e013c2598e0d09b242e2019c02b0fde1fe43fd80251c2e02640c28c2a8057009465187ef0ff21ef43e480070ff6064c02385b90b8202a422680b106b60a4435080cd1cfe119c793401f885e1b0c13b400783260094023802b2242480c06c924f09ca00cc00385410aee00ec31894390f9211bc0eb92cb02de328c95980a3003e011414d83350526092c0c5402b8ff6064c012804700d600f43e487bd0ff21fbc651920b09e202c408d8ae705ca00ac6e680951c1d00ae6b284af0055046e0a78c2f156a309c2928c228163385c2e78c2a812b0c24896811a807b482c00a40258ff2011c01280b1025206ac0df8679012a04ec09b87c9007a00620dfc7ef179a026459b40518376014488941adab5254340c541ab816204c63f78184800f036496981310b4a001c93641298ff204a401287ef1b4d04a63f78047004a02c40948099181504a61a2806b0376035c1b383a1112a47fc0cc917f02aa05c40e58129222505762cc8ae481631fbc3fd80250b8202c42bc815d0ff2006431981ab1b12302c03f8da6835734c46058af71abe42cc6c9415d803602c2084cb8518162bdc1938d5e81631fe405487fb004a006408480b10b6e18ba084cbcb1c7e37ac2cc8c40816300941948bcc8153011c00a958300021f1c3de8109016100963fd802501521fe400c8da305c6105a098d2d30b4a4b7c006926c814b19e40988e84804b1f3c0c280a9008e16e43e487bd0ff61fe400c81ad0cf2006c17c860702ba1f3c1cc8024807b029410c40398f5a0d92012cea5007a00e4012403da13e3d2c0d5829f052e06fc82b907d007a57020d6c0a90ff61fe400c815d0f7a1f1c02385b9035a0acc20b8109807600542ba95830ba210548f3816f2596514c00f81090d1106b605487fb0ff200640ae87bd008e02c420b41ab9d4a3d2c84f85a9052e44d483e40b18b7206ec00a81cb241600e406e934301621524889415d8b3a0b8458f4089807607bc052815d011239aa0aed2b3287e11b2063c187069606b2054c7cf008e16e43c2815d035619e413d80a92242026404a808f010613bc09d81370cfe2f4c17b87c90f7a0064052829b03e644d488485a907b2392414e8eaa815306ac0ae80470b821fec00c80a9018e080403f83811b0a18546a942018f0a2acc6018bff0b9a301c88e85af23b1031e33c849b0b82026cac188f9018e01fc1bd81e90686315a0f4c39f112246d4abe8d52818f0f54063836f03d1031e60d8c19183a031c5e840a980321fec3de87c9035619e424d857902ba13c426e80a906f606a4abe894f113643dc3298af2835306a46ad40a995662ff460080a9180d07a6abe894f11361be4a238ab881530b8431a404181de44c421f8041015106ae0ae81ab00321fec04c862303d207de37c8c0683d302645fc4045a242011c06c84e5277611bc02292d3256610ec96594e104c20a6a0d5c15d0f921ef43fd80190c5e115c268415d80361f3c0ae818580321f246d58001008e035c0dd8f09072a063c88991c3026204bc09485d10536072c2a081ef007a0294123848b04b6062a028c1cb031201420aec047002a49d490587c70f921ef437e801880b30f7c0ae40158376005400b82d0802b06ec168868f000e005402c8688815304ec2f280a8829f1fe4616411b895e464a087c655185d035e6ff81310d3d02a6204829a809f06e422240478236061489080d7008e1fec2dc87c70f921ef43fc87ef194602a402785032cea59ec21f81c50bc6358c3c186a103ed013e8908335021e053c26c8dab0356176c5fd86a1013258a46bd8e11009e53b20a7c335021e44842dc814f1ac61a84b148e7f038a514c2d4869503ed053e5d28ba7173a2e6cb498b9e821f07a416f865e8153011c65187ef0ff21f240c2912101ae0cd43fd84e524060364a7c924f08de4b1c02293bb0a82150c14992b325a6053c19780a90402043a0fbc201207106160238ae7008e1fec6b5804719460b940c281bb0ff616e43e487bd05f207da0c2c39701ae0cd402387fb0b821f243de87f90fde0d6c0c2835d0cda2fec35c8d6c872f1fe41e1920b01ae0cd402387fb19461f243de87ef09e20fd40f48d6b072e2b9c24b8d6e87eb328c19a818506ba35ac1cb966f17f5))))) (q (q (q (ReplayFast.packedGroup 6 0xac246800729fe17042ba96910bae2de424d8b2701020db401e807f177d020603f8b96804b007c00c80150056123400394ff2cf22de45938b7b01ce2dca00fc01f012a4634003802b002a006404d8081012612342e0808f23ba2154464802528da052c35e807f1af63e146c8402595e60b8c0124081800e00ac00a848d0032026c0498081180e2acc5fe85cd223a1a84a3684b3218242f41e890c4812712346c282e30dea024a04dc01500561234973967915d62acc5768ae915ca06e40bf8ad8812b007c00c8015005612343d780070b8244842ba92752d22175c579849b05c600943b98aeb012a2bb457281b90a6a2b6204ac48d156500960498ab300fe2bd200fc019002a00ac0038095231a0b8424694ff0b82009404980cd003e023c1b691dd10aa44ac4188891008e1a0c1ce408f80fe357200fcc071812007c5fe402585c259e404780cd013600941b691dd10aa44ac46488910d5a0d141ce40259aba35540128d50813759e40478c09180630045fe85cd0ad616bc03888ae811f04440478d86812b001ca15409397fe361c4298d52811f35c45ff8aeb16f200946bf408d86da40b2019c3b70b5e00ca044c14504be0a6a027c4b31ff5010648b8b6a807b03ac51c882d019a213a013c5690a3e4ee200ad18d000e00ac0138015242651b4a6085d5093600646d391211b0e00f47088e291c7238cc13a8de4807b44846c385af1af6368c6c883b70d861a84019c3dd1171005600a8af5004f00540158007004e0064a7f8033242602646058bfb0d0a07dc5fc40338b820e02013c00729fe00ac2ea91a30376126c2a1857503be07741b380df004e484ca368133025a3c2400c80330dd6001c020831f000e36941718ff280671bac02083bd007a00ca020d0a91eba0a3c84d403d8ec600f480982e31ae65154683403d8e162e02019c983007a1c1c3819434804f001c8d18575005615b42ea94ff002a006457b8ae715d62a8c577849b03760d143688ae515d2135cabe86a915d9005600394ff004e35b40138b75004e00ac00380332982045400a91a30aea01046b04015822230a48d18575002a592c6f94041876e01c40888ca3019a010499993bf1e19010603883b71d8606447ab4027804e01045c1404780e258f2020c0271b4e009c003942b00821aac6044041822200547838ee6804f009c00c86cd170900f64c181e8804f006417083450056001c2e080f1074e225c41880270126302a013c1110baa468c24d85432226037c05d80268067358c015c00729fe001ca32803300562b9a019d18d00562a8c0158af5005600cc00c8041000e43d40cb803d01020b8c0ae866b05f2429a020c033000e16e42ea91a303760694271853b0a86444c3d78089003237a41ab80bb05f216a422d83da806700ac0198019032e00f417183cb068a1bfa01ecda31572166457f40338056001c2dc85d5234606ec271853b0a86444c019808901760be400c82e3016d00ce5908b1f068a1b44569402b806600ac5ba4033a31a00cc00390f5005601045538047007a013c04d8b7b05da03ac04795c9172d013e3788b2d223e189a023c033000e43d40158041154e006417680a3009e023404a8047171d02360468b308147006401982ed0de2001c2dc85d5234606ec29d854301121b6a04dcbab0daa2e2a04ac2ed034e03ac3108ec71731013e0278baa811f146436a8b60811b2cdc11b8b34809f2ed40d38b2c8067463400c82e1008200cc015803d032e2ef45ca90b3166500f63d780070baa468c0dd803d034a138c1f08de906ae116c0a940338056001c00c918d0065011e17081af04fd00ce2ea84e3179608a45e4402ba31a001c019808d008e328c172804f011e01c45fd802b004a3592047c007011d013e003803d008e023404a80710de2328c17c804e812b001c023808fa1ea3582023c0a3012a023404d80a50ee6001c0fe84cb05da011c379808f1aa9011e00381fd099630040238bec814b001c0fe84cb05da1bc405286f303520422052c10917f23004ab387ad0361028e04d8095011a007c02080a31876011c5fa40a3803e0bb43798d5c803f01c42b48345003d026e04a808d05da001c87a8bfd0de6354204ac007007a0234b2580072346150c0dd81df06ce077406f85770ada1754265849b05da43d4341839d112e20c409180c50299023600390f5011a02540cb809b1bee30ac0208e0b0232009406783351c2e190c2bb93a28137065c04a808d0136001c0fe84cb0ee615dc87a8d79180e363c08c91d5019d026e0468197000e43d46d1801905c235e40388431180d023e07584a90816023a04ac09504b2369404a8259011a07ac6b5817711220e8c1708cae812b065c6d2808d032e02c400c8da305c23fd43538c1c81271b241708018811f20b4296408d800e17548d185430376077429d85b9003202ec001903d011311648fd404f85ca3c0a023c2d90d8e0192022c36f0a510106003803389961752012c3dd095216cc2b5817301d60464067892d0f0e052200fc4c12d1208cc326851b1129001e3fc801f224200cc0238025000e010404795b70cf21364277849b014a54d42bc85c1021e026433b82df1b9501063fc912117362e742e0866d174a035c6d58367173e0f743f78dab173e2e9c3b185810ff62e8a00fc7ef008209ec3fc8047008219e401983ed004a) (ReplayFast.packedGroup 6 0xe4c1a884990936496c04886e70e2e014c05cc2c90059029e34382e505c625a2048ca671366290c5328e01149d01e6524876f153101560d385c880a717c400b822113e617dc00e828706a241f483482b11ef100b6048805300362f6c0168c9f00aa32c46518ba9194202e46554055805a327c029801b17b602440658ca2805b014c00d8bdb005a32cc048877f194632840dc836d00f232c404c8ac70456320402a8cae80f3014c00d8bdb194206e4651802d196602445d48613195632bc2d5860d1921014e65180911696159403c8cb11942166410a8053193e0da40868767238214f444a88990c3632ac0aa88e523fe47943a1913d0a020f8c2e58403194901e6016809119662d2c6508ca30fd601e477a8339188a327c1628243194a2f6c64881b90de60c0c16b8ca9054a32ba03cc7eb012216f43d7877324b64e641b391c11956140c3ab852329de15c41fe87cd02da07143cf91fb08ba4df433793d080ab0c8c654405380a647a45ed4053996600b602980e124fe328c02a80a7012202a41bd802d00a601e4563821302b2327c0708cab0ae2558c8fa9173076a055409a8ca480f32d2c02ac05301c22ea46554053814e00b40708cab01222b1c658942f193e328c054837b1c7610e45a58c450ae605a40634043808611ec57e960a805b00b45ed805301c232ac29180991961014e0708cab02d22d2c0168bdb281e02442b281c900a605c40aa891504de066c0358ca30746275c16380790279014e0aa809100a6015405381c901f215940b9826f122a066c035813d058e0e8c65140f981c232ac0b48b4a81cb02a41d040a7805a2f6a029c05300ab00b43e7940f03f22f62029c0df01c232ac0b2816d02d2024402980a700f225fc5a480f916aa015408784a516a6087c5a84079814e055404880790285029e0708cab02da059406f802d012226945ec80f917ca1b3c0878be3043e2f841ee84a5041e161c0534079866a02442b280e1195605b40b280df0f9e287448e91ad14be44ac4a688eb0faa172c35e849b092203e40f480790c79014e0708cab02d20554016809112f6268c0ac891d04de09044ed89e9066a1ddcad4402d8f9e00b402981cd01c9019e35b81b080a7328c02983451946024444081b7074a2b1c1568c9080a7328465880e1195615c407787ad194616fc281809129de1d5c29183b502aa2b1c08e8135193e32943bb818f22e6007c2068c4500ce014a09ac4bf03262d9a072c21116950386070801b01ca2f6a070c13501ca2f6c04885590b56171c47591b5252e328c1b787ad012215642d585c711d646d464f818f01c2444c64880ff29ea32a209ac0910ab216ac2e388eb236a230c0728ca317be06ec09a8b4f060e32d40c781dd192a037c1f28cc501fe038209ac0e500362f7a072c0910b564714650406d8ab201b2070cb4b012215642d585c711ee20d444d88ef23fe22c447591b5194627644ea8ac719421eb4abe836f0faa32c429887d30a661db43b4821319220ab427c86cb195e0864652806d87f201c425f806d026a0384072840702ae0eea10cc7f70589084e62287231dea0e92108c01b17b508061bb8c80829f12b41bc814f0b0e1614239853310dd07de448889911864794a84401f881e10642aa4015803e00520f7c7810bde590c19841ed9b4e02a4604416b830e05aa0f5c2cd0d8a09cc9a783850e09002634c800883d354cc64e41df935226ac01141d78002135424841c3875e47c400041bf89aa3c020d8c4c90c8106ae68889091b1106a61d883af0841069e2d68994831712e40c541a5879a0c3a0cbca090dc235520c9c63f11dd06465fc8bf701ae302a0c5c4c3186d06162f885f70dce12420bfc69307cd053e076814e82ef140c3ab94ef081a1e92085c10b02bb0e14680415395ca2bdc579934f15b1053e25686cf014d05363378a3c829715f42a28520829305d413640e785b2039a056c4a1015904ee1b690f6823b0dd408e413789264b52098c33f07d104b623b89ca825337a4149412181b2449208dc7b10845046634c82a880931fdc02441178fda086a08ac69908f102be2fc80ae821f16b424e41098b5a1682078c54d088103ae2a5828a801344d4348800881d30c641604039870a00e205fc7ed0f961acc357821a80130a14141952b017e11b42f2800907a60f5a043c17b010d039e07692d6807b1fb43d7803c81530dec0544029a92e0f8c86a802881af4c6c94b40cfa56e00e205ec1c31fa102c67a3829f20a502a6448838d225646d42c485872aa5029688982691bfd000e0c784a30005028e2c485870715026e1b6860323dd02561b4836b16bd024e1bb85a680cf140c2b88066811f58442a8857c810347b42c4880c8083203444885890b0e222c1c5403385323f2c7ef871f05f100ae170880c804b532c25185530d150066001903c802b0d5c1498210800f006400a800700564634a7f8b75091a358c5fd81151ad9006600394c10031007e1ab8de90421006600c8015000e00ac00f802500821bd424694ff0b820204593808f224251b42ea814b09361af410986a100fe2f145d98033177d023e03f8aac81032eec597809915510106a7f92e7154500f61df81ec804b007c012918d00320054015848d000e53fc2e0803d16f2033459380810372010425d807f122e2db2020cbb1096a010201ec019002a)) (q (ReplayFast.packedGroup 6 0x55422a8055068a285c5b38071253d00d60278035037e000202ac035146d013e0488001012e013c02a84d70499015604b809100b60692027c09100b600d402789bf136626e44d889c106c626ea027c0970122016c01a804f153e2a6452e8975013a01e2027c04f14ca293ca808a66809f025c048805b00020ebc04e804f21e6024c02a896f0c2a295202ac2811415013e0488055009d027624d824c80ab069c8e28a4f14a601540fd88eb0d7a03843f340978386024402d80010bee007404e860f208e27cc1438097013e1c2438a86010059027e1cc8fdf203600b4139832c813b070c02d80350bee17a417b87ff0d76003c010801d002e00b4a9680188123016c18e8090812f00d45368a6b149e299c0d38506812700d454d8a57152a217454e4091801e007404880dd0376072c00d8b1a8123243c0008091056e132c3dd85d48123016c1d7800121e6005c010801d001e54b401681bb006a16ec1d985050ffe47ec00c405baa9a016c0078021003a005c0ef8035013228da02dc05b0fda0be402d87ed005a029c00b8021003a003ca9687c9016d01e60e989f280b700041d7805b21e647c401680a701e5016e3d780350bee17ec2f4805b05761d7435d87cc80b7001caa6804f00f2100402d4079806a2a1c5488a5912e626fc2ac890913e5016e003954d009e1ebc02d89571366062c02a88f7113627cc02982ea80b7001caa6804f0ac6069c3d780010b7614141d985a9036a016c28283b113e6093424d84fb0b8a23ac895805300f203f48b14079931a41244aa405ba91223ac89592ab00a70d9c3f1877f06a1013e01a80fb152d00d61d794ef055e014c0278035038601e46c08a8f14e61584048404f809e00d400083af07660ec426a932d025e1042029c2af0a16014c02d86bd076600d41d88001009e537c16381c300f2003c2fb801d0be217a42d5809314de2a14a6a85c311e2499c380802d050e27cc37387eb14a2452413980b08127156403c80911465014e02780350386000400783b300a5024602d86bd009e0b1ca5884b711e2499cade802c80b7013c01a8491026613fa029c57b265a04bc491404f9426013c03c8a32809f013c4f9803503860abc50f809104a2014c2b085c311ee226c04b805b0c22024c5038a3f23d226aa04bc09104a2014c2e188f71136158430880930ace267c4bb91e91315014e25b809104a217244789267142e00d4000857b09aa075c0d486bd0c86151a027c9f3006a070c048807900020ebc0078eeb012e027454a8a7515062a3416b8053009d027603c8a33006a070c000800f075e3bac04b89f305ae014c7f484b7097a29ba029c9f305ae027413c80010b76550404f84890726014a04fd399013b00d40e18001001e0ebc77580970b7655044f980790bee17c40c286e7063a126c1cd82af034e027454e953905ae3f9a04ec379013a0b5c850409d937a2e4c6a4409180f200d400084d905ee1fcc0fe407980020ea404f809d012201e401a89f309be037c15d831d0386299c4d98a63071e094425894791439027e03c8035057629b204ec07914ce024403c8001006a27cc15d831d09b616ec1d781c3013a5504775839b1486298ca9d84b1215e0e244d9409d80f22632048c079006a09145304079806a183c35e82bb063a09141d7807914ea26d453d80f903f6263c7758a7280f3000401a89f305760c7412285bb075e024403c899f138255040e18eeb06ee0e6ca9c901080f3024401a89f306f201e404e860f0d7a0aec18e81c3013d02760488001006a27cc1bc80790ac2183c35e82bb063a16ec12884b1013a512c4bb876f2a8226ba04fc3af132626dc77581fb1b0101e62da8001006a27cc30786bd05760c7426d85bb075e008400e85f1002e26644dd95411dd6070c0638a4900f208841cd8a8d150605ec3ec84fd076e156c4a69071215e201c10583f718c63c12048c03513e6137c06f860f0d7a0aec18e856901220de404f89bb143a21644a787d5018f1eb452a409f806a27cc1bc860f0d7a0aec18e80f9038626dc12885c711d646d43ea87ad1361024601a89f309be037c15d831d153227040e18377143a2a24895825109620cf201ac035145e0eac0634035818e000401a8091054a25d2048c035018e0ad4048800f002e047404f80cb00020ebca7782a50fee54e41d68a7a806b031c00083af21e603d44b18a1f006a032c2b281a70b8e23dc41a88eb236a0414048800f002e031c08e809f0bee007425c814314e626e403887f7121e294c14389f31dfe1eac1b782b9245d050e0658091001e005c063811d013e0ebc0a180710aad050e0638a17023b00041d785dc806b04140658565018e02441d785f7003a25a44d994ef056a27cc5328a63097258244878a4f050e23ac47787ab070a46d445880350d7a1f64299876f148608c42bd81d514c100d64b485652c1223dc41a8001075e003c1d9801709fe00d406f809f14c201c41db83f91df20a8c78541058196159406380f912d20ad4531960911d644ac9ba8a4e81f315941bd8a5f235a25343ea86bd092213fc24d80df078e172a070c0df09fd032e0488988818f284c0038a2f146602444c48963219a23dc44d8ac306ce496c505836f147d024600085bb2a8202440c182791c5502468c683af1dd600042dd9541076617dc1d8801d0be2005c4f98105049a) (ReplayFast.packedGroup 6 0x3640c390eb069e4b949198083041a025a044c02d001a03441a792930f9603d4270808880231ddc949834f030e034497290eb02ce058c8a6814f0662004411d821c8223044417c8fca83070b841d341818d221a643e6416184ba1f32000c00108c50566000835882af0004a5740bf800202fa0a7c0010359050e00086888267000429c411d800211f208bc001022d0416000844281e3000407840fd80024a7201bc001006d02be00080ae81f700047d340f980024c0a07bc001057d03d6000818081e7000480c40e380023222070c0010379037600095d48197000477840c7800203da05bc001260902d60008c648163000495e40a780021b8204fc0010ea502760009270812f00048d2409380024642048c0010f6d008e0008022809b01343c58295016101fe1278df51c12129c709407ba26a02d40e3848480f3422485682971ea101c6000800d0f450186000853f07d6123c2438225098e0bcc92c405f8ee61ddc1ca405b80022f5c8e195d4806b0004a7787570ae200342a9818f24ca05441fe879f06a6046c33186b126a900360068a0e80430d9c5a1400d8042282402d8a3b06de00d44d491c5055602a42d58a05144a0e8419a800d24822612006c00d1412016c51d836f004200d44d480a907420cd48e285ab144a58746d88a350ebe1fdc96c40358036261402f801b130a00d41a28a3480bf00842b28a0900b628ec1b787ad0742224444a8899036e46d48ff91e5146a14c40ce90d502aa148c512405b80b62824016864f13e1016e504805f13520db402d405f91324794448888b1412008400d89850aca171c01680a313e1016e00080211132479486a8a25112244ac504800d0372297c8cf91ef11e626140b88a050b5a562c775877f14360f144024055831e5842006ca0900aa00340108a3b003a26a414091c50a2a12dc25584bd0b56258450d8a21142a51445124055941200340108a3b003a006c3d6836f130a159402d8a0500aa28d41a281e71225016e00d8985060e008202ac035031e1ddcad4834d138e27c416986c5078100d600d898503e207d419a8339140a063c8a0402f89d2203a006c01d1412015401a800d0042016c4d4802f003628144c28de90cc228542b7835513e1016e010856301320db44b080e31a3e145c19a89852482281202aca09006a00740108a2500aa26a4017801b08ee08d45024055804202644b084c303a627c201aca35001b00042fe85f90be617ac9cc86e908e2065c4f88029273217cc2fc86e90fd607cc006802d059209cc84182f905ea4c6437b963f053100a63f58523038a00a2017c77f03e207d41c8818f066500860038a2a803b00746b58d0d005e0fc401a8b810aca01846d283791ab61eb401083a51122225403891b523fe0554298819c804300d45c08d6b00c2369402a805b180e343401783f100be35240c78af30042363c2dd8d97066a0d146d185710a461ddca77817702aa0ed409a8d7880e334346b580611b4a0de402a8d97036e148c6d1405f8aca017c27984ce80c3356c6b5805b180e06ec01a8b810aca00bc1f880211b1e01546cb85031a1a0dac3d785211b0a16b4406405b806a2e046b5802f07e2016a01ac02f15e634346b5801b180e235c6ad402f800201546cb8d6b146200bc5c0801b203206f42248c07030e35e42758d490ac20cd4a11402f9ad634340178c0701720182017c0010042363c6b580551b2e140c518846308c22f5cb0880ff0aa206240c7930322024aec6a49105060e09f46d240219ad6343405c800100aa365c6868d6b14620084579802f1702006c0de8ef1180e36140da8108805f00040108af3005e352402a8d971a1a35ac518856500be018444a8899180e47fc8f2846117ae43749d88155263a3612010c02f1a9234346b580ed095a00840fb805f170100be00080551b2e34346b58a31005e2e0400d8187180e40641bb8c8115e500be00080551b2e35ac518802f00c2301c01a846311220d9c1d140619ad6016e3798d5a805f15942388d0d1ad62bcc0a780ed095a36942e588f7106a0fe40928d7900de317c0178201180d00be6b58d0d072211fc017836b1ab501566868d6b21aa23dc44d8d5b009f193c0164035a36a230c6868d6b031e47a48898da501be0f92017cd0d1ad623dc44d801b1702017c6a483910efe063c1d28335068a0cbc6d1873d22760c32014c5bd0f5e140c3ab8ddb21fa1a341e440218036301c6ad81b906fe4e14976912b1b2e23ac6f08b671af238d46c2401d800e367200bc007002e35a400d8c05003a36841bd802925ca4e7c6ac8d4718ba00840164029800e28ac00b801b003a15fc0b18029030e564c1a79233073200043bb832f00f64534b2186670bce1e92014c02d000e006c00b801d1a8e30146ac81b90a1e3682010c3050b35007600085ff1919005e0038d9f0132006c602400f82ea0cfc01440019426000402a804f001e28bc31589ab00fe287a007c001145e013c1d7856d005e5582000c04f075e3bac4c480550002003c010801d002e016c04c803503c2077a02dc05b12c500d602a834500e2070c04c803500c2177c2d68a1e80c3013c02a80610cc20582038c05b00aa259c04c89b12a9a0c7202dca0b00aa016c3a18071068a158c5d7805500e2347c0ec89aa80e3013c1d78eeb1311016e02783af1dd6262402783af0a4e))) (q (q (ReplayFast.packedGroup 6 0x353400e8169016902060218345066a0214920808100e602761bb836d19fd020604c856315de2b642d58605005901ce021856300e633fc16a808080e7010c6408099037247b41158d07003a01cc36f803c810b010c04c8b5d16e6235c5514073805a01cc5778af706c62b92039c56305c200ac35f85ab1b3501462b8800d01de1fdc3ab8523006e060492f81c90ee203f4026404f82da0f3a001c0430036013c5ba8003009e006c0638d671a9e014400f81e11ac635949d8849f085e23ac46180851ade47a404e911301be0d7c03980ad8af6358204ec00d0a86054404e40858f5a099c68040519a9e00740288d6f00aa358c0478d65010a037c05240558f5a52c447591b5015a4a5c6b280551a79014600e8d4f1a0201446b080ab0e8602dc6b1802d1e121fac3e582730d42426205bc1bb25a6055463d865d11da50142558d650f5e052a055d1e9003602ac1a986750fd6162a055c57b24a901468f48d3d1a020df42d585c311d6222c46180511aca15742ca859306ca01b6139802c80a306ec00696110aa206242be81591ac64b6c9d940038006013c0068d4f15ce35bc680802d0f5e1fac9cc82ad04e6532c84182f905ce0582001c04f1ace013c0288d3d15ce00b486a88f7106a23bc8ff88b111da21c447591b51a9e1eb45068a1102ba1f4c3ea85370a661db43b486bd1a020ab4a7a82731aca000c365806d0542358406684051ac501462d5804f1a9e006c06380d6809f013c05b80ab00a2435447b889b018234ec571851119f9014602780b70156006c0638d451aae2bbc19c836907422244016888b0056028c684404f816e02ac028804f1aae366c684802d1e121faca67404f809e030619c91c107e60fea027d0d511ee226c69d804f19f9014600d80c7001a1f3c1838e2b1a7635140c4836f0b56056440682c700a2037c07f805880a3006c028813c816f006c05b8b7c80e34e643f58773001a5844371854302a2024c08d8070816f006c5b9801b21aa23dc44d804f16b902ae06180b7003602ac5ae801b016e030c05580c7037634240608ad905c200b2060d0d511ee20d42d5818f101a54941b3834103ca037c06083f915b103060c78777066a0cbc1888c490182340a055c0c706d602ac577851105aa2244406888b014600b2055c36b0b5602aa063c5590aca2df2061c0b70eee063c00d81bb16e6355c57290d511ee226c41a8cff05d60b542f082cf06ce54946af8c5103ca0cd406f935907f20c446a880c1a2e615ec95c847f227502de0c791e92226584406f80b71abe33fc6ab8d55010a043c00e801f1aa502de0c790d306ce58448f480b71b3634246c587ad0d9e02e40ca40b7831e444c06f90d306ce58448f485590b56016468880ab8172203202cc7ad0b56156486a880d11d6230c8da87d50fa618f4299801f0172341c17d8d0480a7007c00e40438086001c6028bfb005a2fe402c8b2700a6302cab380ab016e30245d487770fee4ed46018bcf0ab216ac2e940b797f6010c0c38007180a55f44a691e50d4e003417090d5156603cc60140ab97f6014c605956700b22c9c5fc802d000e301400e86b5088e226460491e5175202aa029cbfb005a1ebc02c8b2717f2010c0038c05016e1fb43098bed00a63024164864f0ac6010205bc059164e2fec5fc802d0086007405b8c090fd6004205bc007180a158c05b800d21aa52c44078c0317fe0384559405997f62fe40168059016f23dc44d864f17d901660038c0517f61594021800d21aa171c2e58c030b0e16b45ff80591816559c15e8c0918421ddc5fe80370492007202cc49b0086001c602800d0b7a1ebc3bf80e317fa2d9c12484a5156600747c18c008087001c60285b117ee02dc593856517f60ce41838c0b00b203045f78891112a226429e91c111ca47fc8f281551806171c29191810b06010c60440b797ee001c602800d17f602dc02c80c301c238d45598bfd16ce23dc44d85ed17d9030e05b8007180a300c86a88f71136030602c8bfb005a2fdc0068bf917de043435a8c09064a007205bc007180a302c05b8c030ab216ac0c840b797f62ea45fc8c090c3a48f2055d0d5180501660168bff00b22fec0038c050b5a007417184b7015630242b1861d0b8a23dc44d8bef073d02ae0038c05003a12dc5fd86a105c64e6401486bd180608f438040598f5e01643b987f116d101665fd8c090c3a001c6028563294e1ebc5ff85ad001a1fb45d68bef016200ac3e68ab30e8605e4a3e8b90808707fc5fe403b859a0b8c6804015802a0724006846101a6050c09585bf005a0a0c05b81bb003e00ec3e387c10f9655cc398403b808602ac1464015801a00040dd80cb08c2007c5eb81e10b7e072c02d80dd0a86063c0ed80c30076168c060802d09da03bc117812906ae005439080588187003400081bb0396016c0ed8bd701ba032c2df8137027e0bc4a70803b087a0034000805b031e47840ed8553014a465c3f68117013e442a01dc3d30d32030a00fc1bb17ae0034969801f01ba10dc90c401f83764b4c00680fb01b2139c0f085bf28a6058c0a2803b018e05bc07c8509030a11bc9d494eb086a1cbc39a87dd0dde178c31c801f07ad06160dd92d3001a03ec27380d902c6051401d9453005a50fc0d083b882c71adc01682f1275244d40dd92d30f26036420e414f800e1a046b4408381c2) (ReplayFast.packedGroup 6 0x16fc00688eb11ee222c461883500720d842ca82ff006e35949b080df017601841fc8e63015a155201bc4ad0d9e0c8201ac00f0086006c5ba84f91a0100ae007801b16ea06ec57385bf00421ebc9cc94cb1a0209cc1658e630b5200ac00e82f9098641fc11f848301da3592015d3990d7a1dcc0068323020a35940328d608043353c007c0210086003c016802b003a0b8c01a80371b3214bc6ae40378042010c01b836724b6208201bc035005a00ac00e82e30042010c1d18891113202a489591e514be43545be8d571b364e143f580111a8900d6016802b003a0b8c0108043006a00a45d48821074622640548a5f170900d6016802b003a0b8c0108043001e00346ae836d03721bcc115837317062bd46a58eeb02d203840b5960f062d00ae0108043001e00340158031006a00f435b80b1064600da01ec02b006a1fb400680211bb6027c01e40358042003c01580311aba00b40f6804080630144016402b804202740168043001e00c401a8049008a1adc266843302421d1436e81c9009e00ac57b82e100a60cd4aec808d02f62e141a78d4c80a700340298c6104ae026c5c291951a99014e3fb93eb0ce2024c36c872a8057013c01880450d6e048400780210086027401a8049005a02a4015813b15dd013e022800f0042010c04e8031006a01240158d56808b0084021802d034e01146ab85590c0a33fa022c1a7001e0084021809d006200d402491c51b12011457b804f096235f498c866f18c211a412b8b84809f00c426d800f0042010c04e80351b3606e402487f7001a5014a0d88eb02f605cc8958d4d170a346c0689293011215fc1a780f501be047438880af092901160078021008602740188035034e47146cd8559035500d60bc82a506462bd46cc8d5d0a9e1dfc0dc822d1a96021c6c34031806201143f68034808b00c40d38021008601146af8d551aae07ec3678cfe808b008404e802d008606e48e288f30c9e3442018c02d0042010c00786b7008a01243fb802b1aae366c6c581af0502320c16d849b15de00c462d402b8fee008404e802d008615642d590d50c0a00ac40688eb058e34445e381fb15ca1af44c840499b4e3664a808d5c808b00b40108043001e00341928d990ab216ac3028d0e806b008404e8043001e00342de87af006a1dfcb3b87e30dae518401b825d0f9a02fc8f190050f4100de6ae8d911b0e343c0dc8108806b2eb43b98d991aba36446c380771a9500860e680350006003c00d80351b3200848f48d4b025217d46874035801e006c01a80211a1e00dc8f4812906ae3f3c0368d5c806f00840dd85bf226a1ebc1e94035804200343b980370052008600d81cd001e00846d38b8500061594016875729de148c01a83b502aa072457b82e1026a16446be80491a9a30848b98d89019a056a010c01b00422dcc1b7802d039a003c00d8b83000600d455190f7113247945b38de116ee30845bc40358a460034000826900b500860e6800f0aca00842d685c711ee226c01a80031aba00b4020c64f1a1d00d62b280210b5a171c47b889b001e00d46ae836f005a00ac35a808115e900d61838565004216b42e388f7113600d447591b5001a00b4291805b21a60d9c015805102a500d60e6800f001a154c0c78d3b1a9600b41b780030d6a00dc00e4021860e006c0dd85bf001e003402080210a86063c0c68d4b1a8203dc0278437006a1ef41e940418aca073400780031aba361c6cc836f005a16ac406802b05c6014c57a4021801e0034010856f0ae235ec6ae8d8706de00b40178af516ce46f487b402f8376016c96940218376003c006802100b64b4c8fa87571b0d0086183800f001a00846c38aeb1a82354c01685230eee0b840b2816d006e011488981330c7900862b2800f0042357457a836f0f5a00b487b802b11221624445838b1a1d00860278503037616fc006852302aa0594869911306ce017c09983950836018c07587ab0a560cd40bb80b303de0fba007c00f004200bc0218599047233fa017c0590ac6003c017801d005a0b84a9283a7113247945b38de1103e12b40208d551aae35440338d528083003c02c802d05c20e9c44c91e5103e12b46f085630b8e224444581bb005e007491e80a31a22341c68287af14310086010801b16e6008400d800f00b248f45c28563005e00740168eed05c2060c04a804116b90086042800f00421d0cac58073013b027402140218086016404e85631139003e02c800f00860264572836d249a06e48e08aa31262581c577400f801e006c01080590f0a02d405bc357201e1f240168f0908a502d602c818f23d2434c889961106ce037c6c983a1238207dc6cd84ab0103005400e400f80422bdc00d8aa3001e47a4571400f95ca01642b1817506d21d9c29e810d0c3647040aa8891112a22643a18aef227a220c47291ff23ca2ba418d84750c96003a010c0590042020400d80432ace0392010c059060e38ec91e80431a76063c01090d28103016491e8b7280b31e140068345010206ec00d8129031e02d45518bd723d2434c889961123862dcc5c2836701be2dec02c8b5d0ec63ffc5be8b7901ba4b4a05ac08100360d1405a8b8516e60dbc0db90f7005902d60408785003647a4094408180860d0c19d85630f0a003404c80810252113c627802d0a2634ec01582e1037216ac35f822b1a8a)) (q (ReplayFast.packedGroup 6 0x6c0078d47029e36841ba8d590f5a0042007c001000e35a400d8b7f001e367c1a291e91b4248f46ac400f831e11c400580090002001c3bb800f0fee004c6d0839122de049c3da91531f86575a009c001000e35a40048af1020e342a007c001000e35a40048af1069a00d468581071b41002e000801b00164d840a7400b8002001c6ac800b1ad2006c5bf800915e2003c6a3818f03c60d9c1c88da11a161eb416a839d112a47fc1e0810723561af46c6853724a238846bb400f801e00b2008c001000e35a48d48da0801f0004003800b037616fc6ff9113001e15243f687af2c7253347ef400f86260e52005c007000200245788d69003a0bb400d8b7f1bfe444c1b3854302e215440c78d47029e0e7444a88e523fe38846bb800b001e01ac037842918ba190c85184751b3d003e003800100362dfc0cc819f07c605542af8d9f0a463652005c001000e35a400d8b7f00122bc46ff8367003a0bb4889818f029e0e7444a91ff0376002c007806b25b60662005c00d0016036c06a81428017001c88980090aa215240dd84f7120a0a24005802c801f0004003800915e20be408940098012001c000801b001e444c0c7814f001a07040ac817116fe007c00a81e11b0636546c6801109da35dc1db802700d601d409e82f118b90046000814f000e050409f82f100d6342c1a9858f00f9003e00380011ad2006c0dd80df01fe342c6c6801126f6351c0a783710012007c6c183a11122230c1af8d77005a003c6ac40118002001c6858d691b42356400887ad00ae0072008c0070002342c07f8d8d1b421b3c00080071ab235a400f8d0b005a3c24a6682c905323f2c7ed86b30025003e006827301761fb4082835721110026016801d0002001c6ac8d0b0012368405280df03d5002600080071ad23564685836b1e12533417181bb003600349bd8d47029e56144488895113621cc441888b11ca0d8418080090d7a0b0c16080df0b1e444c6ff81c10a86154c3ee81592106422412a826306ae01343e5879e801300040038b7f1a8e05d40a78d691ab20dac5168a292732367c1ab856b0c7659f43b38e9d1d3e421c3248645108605f436383468007009468540018006003c6a78011008635b40008d67005235bc0188003001e353c0088043005a35b40008d67005235bc3d790d511ee20d447588c310e62b9c00c8d630012359457384ad00362dd40dd85bf1ada353c6808273055a03b409183f9018a35840109143050600ba010c2ad003a0be42c686c701ce10b41b385a90232398a004c00f15ce353c0088043005a1ebc0dd85bf00421484680801d05f209cc15684c31cc63aa426480088033003c6a780031ada0044021802d0002359c0148d6f21aa23dc41a88ed10e216ac00d8b750ac612e406680191aca340413982ad040e011c15080df1ac21a842cf801c8033000c0078d4f0022010c01680cd1ada00046b380291ade1ebc86a88ed117616ac00d85bf085e5114957869d003a1fb477687cd003204b41ab811500f100a62d580288003003c0088043000635b42b18d4f001a001c0158015000200741b380311ade01549988d63129a087c04791e500fe207a018c01b23d204b405b402b8a06003c00880430006353c01681bb0b7e35b40158d6f0f5e16a489a800f005a2b9c6808273055a00ca017c00d0fda3bb4841812d06ae0b9c03c402b801e1d8c0148589042e3402014c00f021500460078d4f2cd6003c0018d6d01322b9c6a780111ade158c6408d65005200843bd8d628053003c6b6801d0986074c6804021845a153c1914011801e58144a6918f01321df2001c00f0042000c008802b1ace003c6b78387001e00345d4803116ea00742b28173238a09bc01485ad093612f46b18c4b1ac100ae2d5800f002235bc00191c5004100463f58010805315941774011801e00ac00181cd0042003c680838320360e4c0018021001e00a40088d6704062dd2015c773001a4e641918325020a1af46b28d6300d23582012c387037209cc06781b280333a2403d8018800700b401580430b7e0084007800d0376006c5ba8565006e00740178d610006358c25b86a100aa35bc3d787eb2732009401480ab1a021d543a787cb04e6029ca9e8e63212216a409c869528a6072a001c00f005e35846108002805f00dc00e800f0086006c5ba8565005a00ac0dd85bf004216c401c8d63011e35941ee802f1ade1ebc92d87eb2732090c012802906ce1af46808d3d1ace09cc0ba84fd1cc616a42169575118a231c466888d106e21dc01d80e906c100be0078043011e359400d8b75001a1eb4001845f005e063c69e4039803a006c5ba8565037600e46b280ff2c2215242a8818f120a01c402a8d6e807316b400e842f29c635bc1539398806f003c021801b16ea00b401581bb004200540f0801f1ace35946b181a7093e10bc01b8d61039e120201bc1e11aca06ec2df800d020a19bc2768d6f006e340478480a504e61b3c7319093025e05fa01bc4ed0cde1fdc006814d0e661f2c35980f1258900ae015802c806b1fc4093831522de4d6436f83fe8057010c010800f15ce00ac6b78035003a34041398385006e0e5405e4037801e006c5ba80311ace16ac3fb856515ce00dc47a96091ac2358c33782c505e6527a01bc777031e0084007802b1ade34041c28ae7059609cc3fb801b16ea) (q (ReplayFast.packedGroup 5 0x2bc46b482ed000a30140e88d5880130004003801300220cd4005800f16fe15fc0c38777001219c43378c5d002a059c9e580a12c1a081402e8331044e0c442aa4015800e0004005800f25ca2dfa004c001000e003c5bf818700220cd400591cb000e00040098af11ad20074176850b00220cd4005800f16fe15fc00681c9279601aca7580150012507c045841f012e4cac6c184bb05fa104a004c001000e003c5bf800b0afe004419a8d692796097c035801315e2007417683130c8600143c28c051aee005c111826504a600241a48fb91f42068c2ec40178002001c0078b7f001615fc00883352796061c009867b1cda07ba00ac01d0c86004c0058001000e19a430b8d770fd24ca46c140138002001c007801716fd00460008007000a30146b48d5906da06e4008965f1a8d00460008007000a30146ac81b91ad22b04008801d00160004003800f16fe0d3c3bb8187000a30146b48d5906da15fc006959301e648cc87592e518ba36546bb806b0c4a0554174855b0ca24ca41cf8d83112a020c8f888b109364a146c640118002001c6ac800f16fe002c0028c051ad2184c6d0836d2335003e007802d0002001c31b8d68801f00040038005180a35a43798d58801700040038d9f00162dfc6858d590002001c6b48345000a301405c808c8017002c448912b0002001c6858001000e001460280171ab206cc578400b8002001c0028c051ad200b400b8d5902762bc2004c001000e0014a568c04800b001c0008d69001a006c5bf800915e2002c0028d8d0202040c68582d5001e351c0a7817506e20e744488895110647fc7108d770022367c1ab8767065645fc098831b02aa01ac104858f05fe4bd4011801309a619cc212804b04d5004e00380011ad2006c5bf800915e2003c0a78d471a160b541b8839d112a47fc0088d9f1122220c098858f04120d5c47282f9029100460168007000235a400d8b7f00122bc4007814f1a8e05d400580051b1a342c16a8371073a22548ff8e211aee15ec44b883101be003400886f109a619bc28e91a1007e01ac0ab8199023e04940cf8147019a0324262855f02be20ec4674011800e00046b4800915e2002c68582d501be0be4a66823e801f00b40c78001000e35a40048af11a160b542518d59299a00ca002c007000200245788d69001e0074176801b16fe002c06f84af0022367c1a29689112e20c409180c5112a47fc6ac80051b4206ec8f481cb08a2351a008c007000235a4016800915e2003c00e82ed1ab200146d0800b27324cdca668110801f11c400780110002001c6ac800b001200340168d0b1f8602ec18580bf0531004600080071ad2) (ReplayFast.packedGroup 3 0xe00040028c050016003c5bf857f00220cd40098af1001200346a3817b002a00749d28da1005a000c6ac400d80120004003800f16fe002c949857f00220cd43e3893c8013001c0008011066a002c0078b7f001236540b4800d002e0072006c00b0002001c0078b7f1ad200246ca958b0ea2004c5788005180a00340488da10d2e342a004c007000235a4008800b001e2dfc00481550032007433892e5066d00660048155000e000400883350016003c5bf8017802a05c48e54009800e00046b480050022002c60280091a8e0cdc0bd8671003a005600380010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33766 : (runProg 6 (evenMask 217) (s33766,get4 s33766 0) p33766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h80 h87 h90 h94 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7354 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4412 u87 87),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1853,(R (R Z5240 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2522,(R Z5763 u96 96),Z2522,Z2522⟩⟩,⟨⟨Z167,Z3561,Z7574,Z167⟩,⟨Z1068,Z4628,Z1068,Z1068⟩,⟨Z2022,Z5391,Z2022,Z2022⟩,⟨Z2680,(R (R Z6280 u16 16) u80 80),Z2680,Z2680⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1267,(R Z4856 u93 93),Z1267,Z1267⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R (R Z5511 u26 26) u87 87) u90 90) u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2864 u64 64),Z6824,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4068 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,(R (R Z4987 u26 26) u90 90),Z1585,Z1585⟩,⟨Z2294,(R (R Z5626 u26 26) u90 90),Z2294,Z2294⟩,⟨(R u107 Z3045 107),Z7158,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R (R Z7379 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R (R Z4442 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1884,(R Z5267 u93 93),Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z5796,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3633,Z7664,Z190⟩,⟨(R Z1119 u30 30),(R Z4736 u86 86),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2052,(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),Z2052,Z2052⟩,⟨Z2750,Z6450,Z2750,Z2750⟩⟩,⟨⟨Z376,Z3830,Z376,Z376⟩,⟨Z1388,Z4900,Z1388,Z1388⟩,⟨(R Z2203 u110 110),(R (R Z5541 u87 87) u93 93),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2882,(R (R Z6925 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z591 u16 16),Z4192,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5015 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z5646 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3100,(R (R Z7295 u16 16) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z1009,(R Z4474 u96 96),Z1009,Z1009⟩,⟨Z1943,Z5309,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z5965 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3679,(R Z7836 u64 64),(R u65 Z239 65)⟩,⟨Z1170,Z4793,Z1170,Z1170⟩,⟨Z2068,(R (R Z5455 u86 86) u93 93),Z2068,Z2068⟩,⟨Z2794,(R (R Z6715 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1430,Z4944,Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R (R Z5590 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z6963,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),Z4252,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,Z5041,Z1755,Z1755⟩,⟨Z2435,(R (R Z5708 u93 93) u96 96),Z2435,Z2435⟩,⟨(R u126 (R u94 Z3191 94) 126),(R (R Z7314 u16 16) u80 80),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7480,(R u65 Z126 65)⟩,⟨Z1032,(R Z4556 u96 96),Z1032,Z1032⟩,⟨Z1981,(R (R Z5351 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2660,(R (R Z6240 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z303,Z3722,Z303,Z303⟩,⟨Z1215,(R Z4825 u87 87),Z1215,Z1215⟩,⟨Z2088,(R Z5484 u86 86),Z2088,Z2088⟩,⟨Z2827,(R (R Z6774 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z3998 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1487 u30 30),(R (R Z4968 u87 87) u93 93),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z5608 u26 26) u90 90) u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3002 43),(R (R Z7053 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4328 u86 86) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1802 43),(R Z5213 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2505 49),(R Z5737 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R (R Z7332 u16 16) u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R (R Z7358 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z4426 u26 26) u90 90) u93 93),Z936,Z936⟩,⟨Z1862,(R (R Z5244 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z5769 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3585,(R Z7596 u64 64),Z175⟩,⟨(R (R Z1093 u86 86) u93 93),Z4648,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2032,Z5407,Z2032,Z2032⟩,⟨Z2705,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R Z349 u87 87),Z3811,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1279 u26 26),(R Z4864 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,Z6863,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4072 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1589,(R (R Z5002 u93 93) u96 96),Z1589,Z1589⟩,⟨(R u45 Z2301 45),(R (R Z5631 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,(R (R Z7174 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R (R Z7384 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z992,(R (R Z4449 u26 26) u90 90),Z992,Z992⟩,⟨Z1888,(R Z5271 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z5804,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3641,(R Z7686 u64 64),Z194⟩,⟨Z1156,Z4743,Z1156,Z1156⟩,⟨Z2056,(R (R (R Z5436 u26 26) u86 86) u90 90),Z2056,Z2056⟩,⟨Z2757,Z6470,Z2757,Z2757⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨Z1393,(R Z4926 u93 93),Z1393,Z1393⟩,⟨(R u43 Z2212 43),(R (R Z5547 u87 87) u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2886,(R (R Z6929 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4202 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1678,Z5021,Z1678,Z1678⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5653 u93 93) u96 96),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3104,(R (R Z7300 u16 16) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,Z7411,(R u65 Z70 65)⟩,⟨Z1020,Z4496,Z1020,Z1020⟩,⟨Z1960,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1960,Z1960⟩,⟨Z2639,Z6082,Z2639,Z2639⟩⟩,⟨⟨Z259,Z3684,Z259,Z259⟩,⟨Z1203,(R Z4801 u86 86),Z1203,Z1203⟩,⟨Z2076,(R (R Z5460 u86 86) u93 93),Z2076,Z2076⟩,⟨Z2801,Z6740,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1437 u26 26),(R (R Z4952 u86 86) u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2234 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),Z6972,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4268,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1771,Z5051,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5713 u93 93) u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3505,Z7504,Z139⟩,⟨Z1038,(R Z4576 u96 96),Z1038,Z1038⟩,⟨(R Z1991 u110 110),(R (R Z5363 u93 93) u96 96),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2668,(R (R Z6248 u16 16) u80 80),Z2668,Z2668⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨Z1219,(R (R Z4829 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2092,(R Z5490 u86 86),Z2092,Z2092⟩,⟨(R Z2836 u87 87),Z6779,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4012 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1573,(R Z4973 u87 87),Z1573,Z1573⟩,⟨(R u43 Z2251 43),(R (R (R Z5612 u26 26) u90 90) u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),(R (R Z7057 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4358 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5219 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z5746 u93 93),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R (R Z7337 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7370 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z958,(R (R (R Z4431 u26 26) u90 90) u96 96),Z958,Z958⟩,⟨Z1869,Z5255,Z1869,Z1869⟩,⟨(R u49 Z2530 49),(R Z5776 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z179,Z3614,Z7619,Z179⟩,⟨Z1099,Z4684,Z1099,Z1099⟩,⟨Z2043,(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2714 113),Z6334,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3818,Z353,Z353⟩,⟨(R (R Z1305 u90 90) u93 93),Z4873,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2175,(R (R (R Z5520 u26 26) u87 87) u90 90),Z2175,Z2175⟩,⟨Z2873,(R (R Z6885 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z558 107),Z4090,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1617,(R Z5006 u93 93),Z1617,Z1617⟩,⟨(R u45 Z2308 45),(R (R Z5635 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3077 u64 64),(R (R Z7181 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R (R Z7388 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z997,(R (R Z4454 u26 26) u90 90),Z997,Z997⟩,⟨(R u45 Z1904 45),Z5281,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),Z5834,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,Z7805,(R u65 Z221 65)⟩,⟨Z1160,(R Z4769 u86 86),Z1160,Z1160⟩,⟨Z2060,(R (R (R Z5440 u26 26) u86 86) u90 90),Z2060,Z2060⟩,⟨(R u126 Z2768 126),Z6484,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨Z1410,Z4930,Z1410,Z1410⟩,⟨(R u43 Z2221 43),(R Z5566 u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2890,Z6934,Z2890,Z2890⟩⟩,⟨⟨(R Z616 u80 80),(R Z4212 u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5025,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5662 u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7304 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z7420,(R u1 Z90 1)⟩,⟨Z1024,(R Z4524 u93 93),Z1024,Z1024⟩,⟨Z1966,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1966,Z1966⟩,⟨Z2647,Z6160,Z2647,Z2647⟩⟩,⟨⟨(R Z273 u14 14),Z3691,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1207,(R Z4806 u86 86),Z1207,Z1207⟩,⟨Z2080,(R Z5474 u86 86),Z2080,Z2080⟩,⟨Z2808,(R (R Z6765 u16 16) u80 80),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z446 65),(R Z3918 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1459,(R Z4957 u86 86),Z1459,Z1459⟩,⟨(R u107 Z2239 107),(R (R (R Z5599 u26 26) u90 90) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R Z7000 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z747 u16 16),Z4312,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R Z5197 u93 93),Z1778,Z1778⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5722 u93 93),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7324 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3528,Z7539,Z159⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1996,(R Z5372 u93 93),Z1996,Z1996⟩,⟨Z2672,(R (R Z6256 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1246,(R (R Z4833 u26 26) u90 90),Z1246,Z1246⟩,⟨Z2096,(R Z5499 u86 86),Z2096,Z2096⟩,⟨Z2840,Z6794,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,⟨Z1577,(R (R Z4979 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u107 Z2271 107),(R (R Z5617 u26 26) u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),(R (R Z7066 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z5224 u87 87) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R Z5754 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3295,(R (R Z7341 u16 16) u80 80),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R (R Z7374 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z983 u87 87),(R (R Z4437 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1878,(R Z5260 u93 93),Z1878,Z1878⟩,⟨(R u113 Z2550 113),(R Z5785 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z3618,(R Z7629 u64 64),Z186⟩,⟨Z1107,Z4708,Z1107,Z1107⟩,⟨Z2048,(R (R Z5424 u86 86) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2725 113),Z6372,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,⟨Z1375,Z4883,Z1375,Z1375⟩,⟨Z2179,(R (R Z5534 u87 87) u93 93),Z2179,Z2179⟩,⟨Z2877,(R (R Z6919 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z586 u16 16),Z4104,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z5011 u93 93),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2312 45),(R (R Z5640 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3093,(R (R Z7185 u16 16) u80 80),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R (R Z7392 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z4465 u26 26) u90 90),Z1003,Z1003⟩,⟨(R u109 Z1930 109),Z5289,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z5857,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,Z7819,(R u65 Z231 65)⟩,⟨Z1164,Z4780,Z1164,Z1164⟩,⟨Z2064,(R Z5447 u86 86),Z2064,Z2064⟩,⟨(R u126 Z2777 126),Z6620,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z395,Z3863,Z395,Z395⟩,⟨Z1419,(R (R Z4939 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z5583 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),Z6943,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4232,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1744,Z5032,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5690,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3185 126),(R (R Z7308 u16 16) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7429,(R u65 Z115 65)⟩,⟨Z1028,(R Z4544 u93 93),Z1028,Z1028⟩,⟨Z1972,(R (R Z5345 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2652,(R (R Z6234 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z288 78),Z3715,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1211,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1211,Z1211⟩,⟨Z2084,(R Z5480 u86 86),Z2084,Z2084⟩,⟨Z2816,(R (R Z6769 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z474,(R Z3989 u86 86),Z474,Z474⟩,⟨(R Z1463 u90 90),(R Z4963 u86 86),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2243 43),(R (R (R Z5603 u26 26) u90 90) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2986,Z7031,Z2986,Z2986⟩⟩,⟨⟨Z764,(R (R (R Z4319 u26 26) u86 86) u90 90),Z764,Z764⟩,⟨Z1782,(R (R Z5208 u86 86) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2490 49),(R Z5729 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R (R Z7328 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z163,Z3545,Z7558,Z163⟩,⟨Z1056,Z4612,Z1056,Z1056⟩,⟨Z2017,(R Z5378 u96 96),Z2017,Z2017⟩,⟨Z2676,(R (R Z6268 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨Z330,Z3765,Z330,Z330⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),Z4848,(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2100,(R Z5505 u86 86),Z2100,Z2100⟩,⟨Z2852,Z6811,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z530 43),(R Z4061 u86 86),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1581,(R (R Z4983 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u107 Z2275 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),Z7110,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z906,(R Z4392 u87 87),Z906,Z906⟩,⟨Z1847,(R (R (R Z5236 u26 26) u90 90) u93 93),Z1847,Z1847⟩,⟨(R u113 Z2517 113),(R Z5758 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u126 Z3302 126),(R (R Z7349 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R (R Z7355 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z932 u86 86),(R Z4420 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1856,(R (R Z5241 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z5764 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3572,(R Z7577 u64 64),Z172⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4632,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2025,Z5392,Z2025,Z2025⟩,⟨(R u49 Z2682 49),(R (R Z6286 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨Z1270,(R Z4859 u96 96),Z1270,Z1270⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2865 u64 64),(R Z6828 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4069 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1586,(R (R Z4988 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u45 Z2298 45),(R (R Z5627 u26 26) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3047,(R Z7162 u64 64),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R (R Z7381 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z989,(R (R Z4444 u26 26) u90 90),Z989,Z989⟩,⟨Z1885,(R Z5268 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z5799,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,Z3635,Z7667,Z191⟩,⟨Z1152,(R (R Z4738 u26 26) u90 90),Z1152,Z1152⟩,⟨Z2053,(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96),Z2053,Z2053⟩,⟨Z2753,Z6454,Z2753,Z2753⟩⟩,⟨⟨(R Z377 u16 16),Z3831,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1389,(R Z4922 u86 86),Z1389,Z1389⟩,⟨(R Z2204 u110 110),(R (R Z5542 u87 87) u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2883,(R (R Z6926 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z594,(R Z4194 u86 86),Z594,Z594⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5017 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z5647 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3101,(R (R Z7296 u16 16) u80 80),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,Z7399,(R u65 Z67 65)⟩,⟨Z1016,(R Z4476 u96 96),Z1016,Z1016⟩,⟨Z1949,Z5311,Z1949,Z1949⟩,⟨Z2628,(R (R Z5966 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3680,(R Z7841 u64 64),Z244⟩,⟨Z1172,Z4795,Z1172,Z1172⟩,⟨Z2069,(R (R Z5456 u86 86) u93 93),Z2069,Z2069⟩,⟨Z2795,(R Z6730 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z404 u80 80),Z3880,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1431,Z4945,Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R (R Z5591 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z6967,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),(R Z4260 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,Z5043,Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R (R Z5709 u93 93) u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (R Z7315 u16 16) u80 80),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7483,(R u65 Z127 65)⟩,⟨Z1033,(R Z4560 u96 96),Z1033,Z1033⟩,⟨Z1982,(R Z5352 u93 93),Z1982,Z1982⟩,⟨Z2663,(R (R Z6242 u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨Z304,Z3724,Z304,Z304⟩,⟨Z1216,(R (R Z4826 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2089,(R Z5485 u86 86),Z2089,Z2089⟩,⟨Z2830,(R (R Z6775 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4000 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1488 u30 30),(R (R Z4969 u87 87) u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2248 43),(R (R (R Z5609 u26 26) u90 90) u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),(R (R Z7054 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4338 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1807,(R Z5214 u86 86),Z1807,Z1807⟩,⟨(R u113 Z2506 113),(R Z5739 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,(R (R Z7333 u16 16) u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7359 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z4428 u26 26) u90 90) u93 93),Z941,Z941⟩,⟨Z1863,(R (R Z5246 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z5770 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3589,Z7608,Z176⟩,⟨(R (R Z1094 u87 87) u93 93),Z4656,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2035,Z5408,Z2035,Z2035⟩,⟨(R u113 Z2708 113),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3813,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4865 u96 96),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2155,(R (R (R Z5516 u26 26) u87 87) u90 90),Z2155,Z2155⟩,⟨Z2870,Z6866,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1590,(R Z5003 u93 93),Z1590,Z1590⟩,⟨(R u45 Z2305 45),(R (R Z5632 u26 26) u90 90),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3073 u64 64),(R (R Z7175 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R (R Z7385 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z993,(R (R Z4450 u26 26) u90 90),Z993,Z993⟩,⟨Z1889,(R Z5273 u96 96),Z1889,Z1889⟩,⟨Z2575,Z5806,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7722 u64 64),(R u1 Z195 1)⟩,⟨Z1157,Z4744,Z1157,Z1157⟩,⟨Z2057,(R (R (R Z5437 u26 26) u86 86) u90 90),Z2057,Z2057⟩,⟨(R Z2759 u62 62),Z6474,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z382,Z3849,Z382,Z382⟩,⟨Z1394,(R Z4927 u96 96),Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R (R Z5550 u87 87) u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,(R (R Z6930 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4204 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5022,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2330 45),(R Z5658 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R (R Z7301 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7413,(R u65 Z71 65)⟩,⟨Z1021,Z4504,Z1021,Z1021⟩,⟨Z1962,(R (R Z5329 u87 87) u93 93),Z1962,Z1962⟩,⟨Z2642,Z6086,Z2642,Z2642⟩⟩,⟨⟨Z260,Z3686,Z260,Z260⟩,⟨Z1204,(R (R Z4802 u86 86) u93 93),Z1204,Z1204⟩,⟨Z2077,(R (R Z5461 u86 86) u93 93),Z2077,Z2077⟩,⟨Z2802,Z6745,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R (R (R Z4953 u26 26) u86 86) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2235 107),(R (R Z5595 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6974,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4270 u93 93),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1772,Z5053,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5714 u93 93) u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (R Z7320 u16 16) u80 80),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7507,Z141⟩,⟨Z1039,(R Z4580 u96 96),Z1039,Z1039⟩,⟨(R Z1993 u110 110),(R Z5365 u93 93),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2669,(R (R Z6250 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨Z1220,(R (R Z4830 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2093,(R Z5491 u86 86),Z2093,Z2093⟩,⟨(R Z2837 u87 87),Z6781,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,⟨Z1574,(R Z4975 u87 87),Z1574,Z1574⟩,⟨(R u43 Z2252 43),(R (R (R Z5613 u26 26) u90 90) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3015 43),(R (R Z7060 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4360 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5221 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z5749 u93 93),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u126 Z3291 126),(R (R Z7338 u16 16) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7371 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z959,(R (R (R Z4432 u26 26) u90 90) u96 96),Z959,Z959⟩,⟨Z1870,Z5257,Z1870,Z1870⟩,⟨(R u49 Z2531 49),(R Z5779 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3615,Z7620,Z182⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨Z2044,(R (R Z5419 u86 86) u87 87),Z2044,Z2044⟩,⟨(R u113 Z2718 113),Z6354,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,Z3820,Z354,Z354⟩,⟨Z1360,Z4875,Z1360,Z1360⟩,⟨Z2176,(R (R Z5522 u87 87) u96 96),Z2176,Z2176⟩,⟨Z2874,(R (R Z6901 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5007 u93 93),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2309 45),(R (R Z5637 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R (R Z7182 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R (R Z7389 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z999,(R (R Z4456 u26 26) u90 90),Z999,Z999⟩,⟨(R u109 Z1918 109),Z5282,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z5840,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R Z7807 u64 64),(R u65 Z225 65)⟩,⟨Z1161,(R (R Z4771 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2061,(R (R (R Z5442 u26 26) u86 86) u90 90),Z2061,Z2061⟩,⟨(R u126 Z2771 126),(R Z6490 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z389,Z3860,Z389,Z389⟩,⟨Z1412,Z4933,Z1412,Z1412⟩,⟨(R u43 Z2222 43),(R Z5573 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2891,Z6936,Z2891,Z2891⟩⟩,⟨⟨(R Z617 u80 80),(R Z4216 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5026,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5671 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R Z7422 u64 64),(R u1 Z91 1)⟩,⟨Z1025,(R Z4532 u93 93),Z1025,Z1025⟩,⟨Z1967,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1967,Z1967⟩,⟨Z2648,(R (R Z6170 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z275 78),Z3707,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1208,(R Z4809 u86 86),Z1208,Z1208⟩,⟨Z2081,(R Z5476 u86 86),Z2081,Z2081⟩,⟨Z2809,(R (R Z6766 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z455,Z3926,Z455,Z455⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z4958 u86 86),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2240 107),(R (R (R Z5600 u26 26) u90 90) u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2978 126),Z7012,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4316 u86 86) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z5199,Z1779,Z1779⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z5724 u93 93),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨(R Z3234 u64 64),(R (R Z7325 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3536,Z7547,Z160⟩,⟨Z1044,Z4600,Z1044,Z1044⟩,⟨Z2002,(R Z5373 u96 96),Z2002,Z2002⟩,⟨Z2673,(R (R Z6262 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z321,Z3762,Z321,Z321⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z4834 u26 26) u90 90),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2097,(R Z5500 u86 86),Z2097,Z2097⟩,⟨Z2841,Z6801,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z519 43),Z4040,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R (R (R Z4980 u26 26) u90 90) u93 93),Z1578,Z1578⟩,⟨(R u107 Z2272 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3031 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,(R (R Z5225 u87 87) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2514 113),(R Z5755 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z984 u87 87),(R (R Z4438 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1879,(R Z5261 u93 93),Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z5787 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,Z3619,(R Z7631 u64 64),Z187⟩,⟨Z1108,Z4712,Z1108,Z1108⟩,⟨Z2049,(R (R Z5426 u86 86) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2726 113),Z6402,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z365,Z3827,Z365,Z365⟩,⟨Z1383,Z4890,Z1383,Z1383⟩,⟨Z2196,(R (R Z5535 u87 87) u93 93),Z2196,Z2196⟩,⟨Z2879,(R (R Z6920 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z587 u16 16),Z4108,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5012 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 Z2319 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3096,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R (R Z7393 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z4466 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u109 Z1931 109),Z5295,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z5859,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R Z7822 u64 64),(R u65 Z232 65)⟩,⟨Z1166,Z4781,Z1166,Z1166⟩,⟨Z2065,(R Z5449 u86 86),Z2065,Z2065⟩,⟨(R Z2783 u86 86),Z6638,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z398,Z3864,Z398,Z398⟩,⟨Z1420,(R Z4941 u93 93),Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R (R (R Z5587 u26 26) u90 90) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),(R Z6945 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4236,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1745,Z5033,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5692,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3186 126),(R (R Z7310 u16 16) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z7430,(R u65 Z117 65)⟩,⟨Z1029,(R Z4550 u93 93),Z1029,Z1029⟩,⟨Z1973,(R (R Z5346 u26 26) u90 90),Z1973,Z1973⟩,⟨Z2653,(R (R Z6235 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z291 78),Z3716,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1212,(R (R Z4815 u87 87) u93 93),Z1212,Z1212⟩,⟨Z2085,(R Z5481 u86 86),Z2085,Z2085⟩,⟨Z2818,(R (R Z6771 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3991 u86 86),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1464 u96 96),(R Z4965 u86 86),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u43 Z2244 43),(R (R (R Z5604 u26 26) u90 90) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z2989 126),(R Z7033 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z767,(R Z4322 u86 86),Z767,Z767⟩,⟨Z1784,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2496 49),(R Z5731 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3241,(R (R Z7329 u16 16) u80 80),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z164,Z3553,Z7568,Z164⟩,⟨Z1064,Z4620,Z1064,Z1064⟩,⟨Z2018,(R Z5381 u96 96),Z2018,Z2018⟩,⟨Z2677,(R (R Z6270 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z4850 u93 93),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2101,(R Z5507 u86 86),Z2101,Z2101⟩,⟨Z2853,Z6812,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),(R Z4062 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,(R (R Z4984 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u107 Z2276 107),(R (R Z5622 u26 26) u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3041 107),Z7113,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4400 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1849,(R (R (R Z5237 u26 26) u90 90) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2518 113),(R Z5760 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u126 Z3304 126),(R (R Z7350 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R Z7356 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R (R Z4422 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,(R (R Z5242 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u49 Z2524 49),(R Z5765 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3575,Z7593,Z173⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4636,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2026,Z5396,Z2026,Z2026⟩,⟨(R u49 Z2688 49),(R (R Z6288 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3800,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1275 u26 26),(R Z4860 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5513 u26 26) u87 87) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),Z6856,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4070 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1587,(R (R Z4990 u26 26) u90 90),Z1587,Z1587⟩,⟨(R u45 Z2299 45),(R (R Z5628 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R Z7166 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R (R Z7382 u16 16) u64 64) u80 80),Z35⟩,⟨Z990,(R (R Z4446 u26 26) u90 90),Z990,Z990⟩,⟨Z1886,(R Z5269 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z5801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z3637,Z7679,Z192⟩,⟨Z1154,(R Z4741 u96 96),Z1154,Z1154⟩,⟨Z2054,(R (R (R Z5434 u26 26) u86 86) u90 90),Z2054,Z2054⟩,⟨(R Z2755 u62 62),Z6462,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z378 u16 16),Z3843,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1391,(R Z4923 u87 87),Z1391,Z1391⟩,⟨Z2205,(R (R Z5544 u87 87) u96 96),Z2205,Z2205⟩,⟨Z2884,(R (R Z6927 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z605,(R Z4196 u86 86),Z605,Z605⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5018 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R (R Z5649 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R (R Z7297 u16 16) u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7406,(R u65 Z68 65)⟩,⟨Z1017,Z4480,Z1017,Z1017⟩,⟨Z1955,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1955,Z1955⟩,⟨Z2633,(R (R Z5967 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3682,(R Z7845 u64 64),Z247⟩,⟨Z1173,(R (R Z4799 u86 86) u87 87),Z1173,Z1173⟩,⟨Z2070,(R (R Z5457 u86 86) u93 93),Z2070,Z2070⟩,⟨Z2796,(R (R Z6732 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z405 u80 80),Z3881,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1432,Z4948,Z1432,Z1432⟩,⟨(R u107 Z2232 107),(R (R Z5592 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,Z6968,Z2949,Z2949⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z4261 u26 26) u90 90),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1768,Z5044,Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R (R Z5710 u93 93) u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3195 126),(R (R Z7316 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7485 u64 64),(R u65 Z128 65)⟩,⟨Z1034,(R Z4568 u96 96),Z1034,Z1034⟩,⟨Z1988,(R Z5353 u96 96),Z1988,Z1988⟩,⟨Z2664,(R (R Z6244 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z306,Z3735,Z306,Z306⟩,⟨Z1217,(R (R (R Z4827 u26 26) u90 90) u93 93),Z1217,Z1217⟩,⟨Z2090,(R Z5487 u86 86),Z2090,Z2090⟩,⟨Z2834,(R (R Z6777 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z492 78),Z4004,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1490 u30 30),(R Z4970 u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2249 43),(R (R (R Z5610 u26 26) u90 90) u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3007 43),(R (R Z7055 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z776,(R Z4340 u86 86),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z5215 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z5740 u93 93),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,(R (R Z7335 u16 16) u80 80),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R (R Z7360 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z953,(R (R (R Z4429 u26 26) u90 90) u96 96),Z953,Z953⟩,⟨Z1866,(R Z5247 u93 93),Z1866,Z1866⟩,⟨(R u49 Z2528 49),(R Z5771 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3591,Z7612,Z177⟩,⟨Z1096,Z4676,Z1096,Z1096⟩,⟨Z2038,Z5411,Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3816,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4867 u96 96),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2170,(R (R (R Z5517 u26 26) u87 87) u90 90),Z2170,Z2170⟩,⟨Z2871,(R Z6868 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z556 107),(R Z4084 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R Z5004 u93 93),Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R (R Z5633 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3074 u64 64),(R (R Z7176 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R Z7386 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z995,(R (R Z4451 u26 26) u90 90),Z995,Z995⟩,⟨Z1890,(R Z5274 u96 96),Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z5815,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,(R Z7765 u64 64),(R u1 Z200 1)⟩,⟨Z1158,Z4748,Z1158,Z1158⟩,⟨Z2058,(R (R (R Z5438 u26 26) u86 86) u90 90),Z2058,Z2058⟩,⟨(R Z2760 u62 62),Z6478,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨Z1395,Z4928,Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R Z5551 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2888,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z614 u80 80),Z4206,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5023,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2331 45),(R Z5659 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),(R (R Z7302 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z7415,Z88⟩,⟨Z1022,Z4512,Z1022,Z1022⟩,⟨Z1964,(R Z5335 u87 87),Z1964,Z1964⟩,⟨Z2645,Z6124,Z2645,Z2645⟩⟩,⟨⟨Z263,Z3688,Z263,Z263⟩,⟨Z1205,(R Z4804 u86 86),Z1205,Z1205⟩,⟨Z2078,(R (R Z5463 u86 86) u93 93),Z2078,Z2078⟩,⟨Z2804,(R (R Z6748 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,⟨Z1448,(R Z4954 u86 86),Z1448,Z1448⟩,⟨(R u107 Z2236 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6978,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z724,Z4294,Z724,Z724⟩,⟨Z1774,Z5055,Z1774,Z1774⟩,⟨Z2478,(R (R Z5716 u93 93) u96 96),Z2478,Z2478⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7321 u16 16) u80 80),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z156,Z3517,Z7525,Z156⟩,⟨Z1040,(R Z4588 u96 96),Z1040,Z1040⟩,⟨(R Z1994 u110 110),(R Z5368 u93 93),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2670,(R (R Z6252 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨Z1221,(R (R Z4831 u26 26) u90 90),Z1221,Z1221⟩,⟨Z2094,(R Z5493 u86 86),Z2094,Z2094⟩,⟨(R Z2838 u87 87),Z6788,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4020,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1575,(R Z4976 u87 87),Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R (R (R Z5614 u26 26) u90 90) u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3016 43),(R (R Z7063 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4366 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R Z5751 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 Z3292 126),(R (R Z7339 u16 16) u80 80),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R Z7372 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z960,(R (R Z4434 u26 26) u90 90),Z960,Z960⟩,⟨Z1876,(R (R Z5258 u93 93) u96 96),Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z5782 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,Z3616,(R Z7622 u64 64),Z184⟩,⟨Z1102,Z4696,Z1102,Z1102⟩,⟨Z2046,(R (R (R Z5420 u86 86) u87 87) u93 93),Z2046,Z2046⟩,⟨(R u113 Z2719 113),Z6356,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z3823,Z356,Z356⟩,⟨Z1362,Z4879,Z1362,Z1362⟩,⟨Z2177,(R (R (R Z5532 u87 87) u93 93) u96 96),Z2177,Z2177⟩,⟨Z2875,(R (R Z6917 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z568,Z4096,Z568,Z568⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z5008 u93 93),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2310 45),(R (R Z5638 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3085,(R (R Z7183 u16 16) u80 80),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z7390 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1001,(R (R Z4458 u26 26) u90 90),Z1001,Z1001⟩,⟨(R u109 Z1924 109),Z5284,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z5842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3658,Z7812,(R u65 Z226 65)⟩,⟨Z1162,(R Z4774 u96 96),Z1162,Z1162⟩,⟨Z2062,(R (R Z5443 u86 86) u93 93),Z2062,Z2062⟩,⟨Z2772,Z6554,Z2772,Z2772⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1413,Z4934,Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R Z5576 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2892,Z6938,Z2892,Z2892⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1731,Z5028,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5677,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z7424,(R u1 Z92 1)⟩,⟨Z1026,(R Z4536 u93 93),Z1026,Z1026⟩,⟨Z1969,(R (R Z5343 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2650,(R (R Z6172 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u78 Z282 78),Z3708,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1209,(R Z4810 u86 86),Z1209,Z1209⟩,⟨Z2082,(R Z5477 u86 86),Z2082,Z2082⟩,⟨Z2810,(R (R Z6767 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z4959 u86 86),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2241 107),(R (R (R Z5601 u26 26) u90 90) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2983 126),Z7018,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4317 u26 26) u86 86) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5204,Z1780,Z1780⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z5725 u93 93),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7326 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3540,Z7549,Z161⟩,⟨Z1045,Z4604,Z1045,Z1045⟩,⟨Z2006,(R Z5375 u96 96),Z2006,Z2006⟩,⟨Z2674,(R (R Z6264 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z323,Z3763,Z323,Z323⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z4835 u26 26) u90 90),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2098,(R Z5502 u86 86),Z2098,Z2098⟩,⟨Z2843,Z6803,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),Z4048,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1579,(R (R (R Z4981 u26 26) u90 90) u96 96),Z1579,Z1579⟩,⟨(R u107 Z2273 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3033 107),Z7090,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4376 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,(R Z5232 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R Z5756 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3298,(R (R Z7346 u16 16) u80 80),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3359,(R (R Z7377 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z985 u87 87),(R (R Z4439 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1880,(R Z5264 u93 93),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z5790,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,Z3620,Z7648,Z188⟩,⟨Z1111,Z4720,Z1111,Z1111⟩,⟨Z2050,(R (R Z5428 u86 86) u87 87),Z2050,Z2050⟩,⟨Z2734,Z6409,Z2734,Z2734⟩⟩,⟨⟨Z372,Z3828,Z372,Z372⟩,⟨Z1385,Z4893,Z1385,Z1385⟩,⟨Z2201,(R (R Z5536 u87 87) u93 93),Z2201,Z2201⟩,⟨Z2880,(R (R Z6922 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z588 u16 16),Z4112,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5013 u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z5643 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R (R Z7293 u16 16) u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z4467 u26 26) u90 90),Z1005,Z1005⟩,⟨(R u109 Z1936 109),Z5300,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),Z5861,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7826 u64 64),(R u65 Z233 65)⟩,⟨Z1168,(R (R Z4786 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2066,(R Z5451 u86 86),Z2066,Z2066⟩,⟨Z2787,(R Z6669 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),Z3866,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1422,(R Z4942 u96 96),Z1422,Z1422⟩,⟨(R u107 Z2227 107),(R (R (R Z5588 u26 26) u90 90) u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z6959,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4240,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1746,Z5038,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5701,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R (R Z7312 u16 16) u80 80),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7449,(R u65 Z118 65)⟩,⟨Z1030,(R Z4552 u93 93),Z1030,Z1030⟩,⟨Z1975,(R (R Z5347 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2654,(R (R Z6236 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R Z296 u86 86),Z3719,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1213,(R (R Z4816 u87 87) u96 96),Z1213,Z1213⟩,⟨Z2086,(R Z5482 u86 86),Z2086,Z2086⟩,⟨Z2819,(R (R Z6772 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R Z483 u26 26),(R Z3992 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1465 u90 90) u96 96),(R (R (R Z4966 u26 26) u87 87) u90 90),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u43 Z2245 43),(R (R (R Z5605 u26 26) u90 90) u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2996 u90 90),(R Z7035 u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4324 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1789 43),(R Z5210 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),(R Z5732 u93 93),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,(R (R Z7330 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z165,Z3557,Z7570,Z165⟩,⟨Z1065,Z4624,Z1065,Z1065⟩,⟨Z2020,Z5382,Z2020,Z2020⟩,⟨Z2678,(R (R Z6272 u16 16) u80 80),Z2678,Z2678⟩⟩,⟨⟨Z333,Z3773,Z333,Z333⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z4853 u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,Z6815,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z532 43),(R Z4063 u86 86),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1583,(R (R Z4985 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u107 Z2277 107),(R (R Z5624 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3042 107),(R Z7117 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4404 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1850,(R (R Z5238 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2519 113),(R Z5761 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3307,(R (R Z7351 u16 16) u80 80),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R (R Z7357 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4424 u26 26) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1859,(R (R Z5243 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2525 49),(R Z5767 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3581,Z7594,Z174⟩,⟨(R (R Z1091 u86 86) u87 87),Z4640,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2029,Z5402,Z2029,Z2029⟩,⟨(R u49 Z2694 49),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z3806,Z348,Z348⟩,⟨(R Z1278 u26 26),(R Z4861 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6860,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4071 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1588,(R Z4992 u96 96),Z1588,Z1588⟩,⟨(R u45 Z2300 45),(R (R Z5629 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3061,(R (R Z7173 u16 16) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R Z7383 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z991,(R (R Z4448 u26 26) u90 90),Z991,Z991⟩,⟨Z1887,(R Z5270 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z3639,(R Z7681 u64 64),Z193⟩,⟨Z1155,Z4742,Z1155,Z1155⟩,⟨Z2055,(R (R (R Z5435 u26 26) u86 86) u90 90),Z2055,Z2055⟩,⟨(R Z2756 u62 62),Z6464,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z379 u16 16),Z3847,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1392,(R (R Z4924 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2206 u110 110),(R (R Z5546 u87 87) u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2885,(R (R Z6928 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z611,(R Z4200 u87 87),Z611,Z611⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5020 u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R (R Z5651 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3103,(R (R Z7299 u16 16) u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,Z7408,(R u65 Z69 65)⟩,⟨Z1018,Z4484,Z1018,Z1018⟩,⟨Z1956,(R Z5324 u86 86),Z1956,Z1956⟩,⟨Z2636,Z6054,Z2636,Z2636⟩⟩,⟨⟨Z251,Z3683,(R Z7847 u64 64),Z251⟩,⟨Z1201,(R (R (R Z4800 u26 26) u86 86) u90 90),Z1201,Z1201⟩,⟨Z2072,(R (R Z5459 u86 86) u93 93),Z2072,Z2072⟩,⟨Z2797,Z6735,Z2797,Z2797⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1433,Z4951,Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6970 u64 64),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z4262 u26 26) u90 90),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1769,Z5047,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5712 u93 93) u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R u94 Z3197 94) 126),(R (R Z7318 u16 16) u80 80),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7502,(R u65 Z130 65)⟩,⟨Z1035,(R Z4572 u96 96),Z1035,Z1035⟩,⟨(R Z1990 u110 110),Z5358,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2665,(R (R Z6246 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z307,Z3739,Z307,Z307⟩,⟨Z1218,(R (R (R Z4828 u26 26) u90 90) u96 96),Z1218,Z1218⟩,⟨Z2091,(R Z5489 u86 86),Z2091,Z2091⟩,⟨(R Z2835 u87 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4008 u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1572,(R Z4972 u87 87),Z1572,Z1572⟩,⟨(R u43 Z2250 43),(R (R (R Z5611 u26 26) u90 90) u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R (R Z7056 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4352 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5218 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z5742 u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3262,(R (R Z7336 u16 16) u80 80),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z957,(R (R (R Z4430 u26 26) u90 90) u96 96),Z957,Z957⟩,⟨Z1867,(R Z5248 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2529 49),(R Z5773 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z3613,Z7618,Z178⟩,⟨Z1098,Z4680,Z1098,Z1098⟩,⟨Z2041,Z5414,Z2041,Z2041⟩,⟨(R u113 Z2713 113),Z6302,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3817,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1304 u90 90),Z4870,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2171,(R (R (R Z5518 u26 26) u87 87) u90 90),Z2171,Z2171⟩,⟨Z2872,Z6875,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z557 107),Z4088,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1592,(R Z5005 u93 93),Z1592,Z1592⟩,⟨(R u45 Z2307 45),(R (R Z5634 u26 26) u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3075 u64 64),(R (R Z7177 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z996,(R (R Z4452 u26 26) u90 90),Z996,Z996⟩,⟨(R u45 Z1892 45),(R Z5276 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z5820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3653,Z7797,(R u1 Z206 1)⟩,⟨Z1159,Z4750,Z1159,Z1159⟩,⟨Z2059,(R (R (R Z5439 u26 26) u86 86) u90 90),Z2059,Z2059⟩,⟨(R u126 Z2762 126),Z6482,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z385,Z3858,Z385,Z385⟩,⟨Z1409,Z4929,Z1409,Z1409⟩,⟨(R u43 Z2218 43),(R Z5562 u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2889,Z6933,Z2889,Z2889⟩⟩,⟨⟨Z615,Z4208,Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),(R Z5660 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7303 u16 16) u80 80),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,Z7419,(R u1 Z89 1)⟩,⟨Z1023,(R (R Z4516 u93 93) u96 96),Z1023,Z1023⟩,⟨Z1965,(R (R Z5340 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2646,Z6140,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3690,Z270,Z270⟩,⟨Z1206,(R Z4805 u86 86),Z1206,Z1206⟩,⟨Z2079,(R Z5473 u86 86),Z2079,Z2079⟩,⟨Z2807,(R (R Z6764 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1449,(R (R Z4955 u86 86) u93 93),Z1449,Z1449⟩,⟨(R u107 Z2238 107),(R (R (R (R Z5598 u26 26) u90 90) u93 93) u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2973 126),Z6997,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4296,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R (R Z5195 u26 26) u90 90),Z1775,Z1775⟩,⟨(R Z2482 u110 110),(R Z5717 u93 93),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3211,(R (R Z7322 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3521,Z7526,Z158⟩,⟨Z1041,Z4592,Z1041,Z1041⟩,⟨(R Z1995 u110 110),(R Z5369 u93 93),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2671,(R (R Z6254 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨Z314,Z3760,Z314,Z314⟩,⟨Z1224,(R (R Z4832 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2095,(R Z5498 u86 86),Z2095,Z2095⟩,⟨(R Z2839 u87 87),Z6790,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4032,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1576,(R Z4978 u87 87),Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R (R (R Z5616 u26 26) u90 90) u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),(R (R Z7064 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4368 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z5223 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R Z5753 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3293 126),(R (R Z7340 u16 16) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R (R Z7373 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z970,(R (R Z4436 u26 26) u90 90),Z970,Z970⟩,⟨Z1877,(R Z5259 u93 93),Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z5783 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3617,Z7627,Z185⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨Z2047,(R (R Z5423 u86 86) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2720 113),Z6362,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3825,Z359,Z359⟩,⟨Z1374,Z4880,Z1374,Z1374⟩,⟨Z2178,(R (R Z5533 u87 87) u93 93),Z2178,Z2178⟩,⟨Z2876,(R (R Z6918 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5009 u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u45 Z2311 45),(R (R Z5639 u26 26) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,(R (R Z7184 u16 16) u80 80),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3401,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1002,(R (R Z4460 u26 26) u90 90),Z1002,Z1002⟩,⟨(R u109 Z1925 109),Z5288,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),Z5851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,Z7818,(R u65 Z227 65)⟩,⟨Z1163,Z4775,Z1163,Z1163⟩,⟨Z2063,(R Z5446 u86 86),Z2063,Z2063⟩,⟨(R u126 Z2774 126),Z6614,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z392,Z3862,Z392,Z392⟩,⟨Z1418,Z4936,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R Z5577 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z6942,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z633 45),Z4224,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1742,Z5030,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5684,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7307 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7426,(R u1 Z100 1)⟩,⟨Z1027,(R Z4540 u93 93),Z1027,Z1027⟩,⟨Z1970,(R (R Z5344 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2651,(R (R Z6233 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z284 78),Z3712,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1210,(R Z4812 u86 86),Z1210,Z1210⟩,⟨Z2083,(R Z5478 u86 86),Z2083,Z2083⟩,⟨Z2815,(R (R Z6768 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z463,Z3984,Z463,Z463⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z4962 u86 86),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2242,(R (R (R Z5602 u26 26) u90 90) u93 93),Z2242,Z2242⟩,⟨(R u126 Z2984 126),(R Z7021 u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z750,(R (R (R Z4318 u26 26) u86 86) u90 90),Z750,Z750⟩,⟨Z1781,Z5205,Z1781,Z1781⟩,⟨(R Z2486 u80 80),(R Z5728 u93 93),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3236 u64 64),(R (R Z7327 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3543,Z7554,Z162⟩,⟨Z1051,Z4608,Z1051,Z1051⟩,⟨Z2015,(R Z5376 u96 96),Z2015,Z2015⟩,⟨Z2675,(R (R Z6266 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨(R (R Z1250 u86 86) u87 87),(R (R Z4837 u26 26) u90 90),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2099,(R Z5503 u86 86),Z2099,Z2099⟩,⟨Z2846,Z6810,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),Z4056,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1580,(R (R Z4982 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u107 Z2274 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3035 107),Z7092,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z883,(R Z4388 u87 87),Z883,Z883⟩,⟨Z1844,(R (R Z5235 u26 26) u90 90),Z1844,Z1844⟩,⟨(R u113 Z2516 113),(R Z5757 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u126 Z3301 126),(R (R Z7347 u16 16) u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R (R Z7378 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z986,(R (R Z4440 u26 26) u90 90),Z986,Z986⟩,⟨Z1882,(R Z5265 u93 93),Z1882,Z1882⟩,⟨(R u113 Z2553 113),Z5793,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3632,Z7663,Z189⟩,⟨Z1114,Z4728,Z1114,Z1114⟩,⟨Z2051,(R (R (R Z5431 u26 26) u86 86) u90 90),Z2051,Z2051⟩,⟨Z2737,Z6411,Z2737,Z2737⟩⟩,⟨⟨(R Z374 u16 16),Z3829,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1387,Z4898,Z1387,Z1387⟩,⟨(R Z2202 u110 110),(R (R Z5538 u87 87) u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2881,(R (R Z6924 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5014 u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z5644 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3099,(R (R Z7294 u16 16) u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z1008,(R (R Z4468 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1939,Z5307,Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z5870,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7834,(R u65 Z237 65)⟩,⟨Z1169,(R Z4789 u96 96),Z1169,Z1169⟩,⟨Z2067,(R Z5453 u86 86),Z2067,Z2067⟩,⟨Z2791,(R Z6670 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R Z401 u80 80),Z3868,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1423,Z4943,Z1423,Z1423⟩,⟨(R u107 Z2228 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),Z6961,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4244,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1754,Z5039,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5706,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3189 126),(R (R Z7313 u16 16) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,Z7464,(R u65 Z125 65)⟩,⟨Z1031,(R Z4554 u96 96),Z1031,Z1031⟩,⟨Z1976,(R (R Z5348 u26 26) u90 90),Z1976,Z1976⟩,⟨Z2659,(R (R Z6238 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨Z1214,(R Z4820 u87 87),Z1214,Z1214⟩,⟨Z2087,(R Z5483 u86 86),Z2087,Z2087⟩,⟨Z2821,(R (R Z6773 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3996 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1477,(R Z4967 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2246 43),(R (R (R Z5607 u26 26) u90 90) u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,(R (R Z7037 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4326 u86 86) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u43 Z1801 43),(R (R Z5211 u86 86) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2502 49),(R Z5735 u93 93),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3252,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z166,Z3560,Z7572,Z166⟩,⟨Z1067,Z4626,Z1067,Z1067⟩,⟨Z2021,Z5384,Z2021,Z2021⟩,⟨Z2679,(R (R Z6278 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨Z335,Z3793,Z335,Z335⟩,⟨Z1254,(R Z4855 u93 93),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2861 u64 64),(R Z6817 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z533,(R Z4064 u86 86),Z533,Z533⟩,⟨Z1584,(R (R Z4986 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u107 Z2278 107),(R (R Z5625 u26 26) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3044 107),(R Z7136 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4408 u87 87),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1851,(R (R Z5239 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u113 Z2521 113),(R Z5762 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u96 96),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33766 ok33766)
