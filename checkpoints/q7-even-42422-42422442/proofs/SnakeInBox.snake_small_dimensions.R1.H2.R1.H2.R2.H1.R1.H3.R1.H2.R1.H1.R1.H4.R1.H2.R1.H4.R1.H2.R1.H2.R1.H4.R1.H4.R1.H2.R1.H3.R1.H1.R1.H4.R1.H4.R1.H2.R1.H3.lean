import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s32884 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162419) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 9371864807339775852568) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 1080980467123880020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 8560036925811680657422) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 11476983951) (lf 927828392979054622) (lf 11476983951) (lf 11476983951)) (node (lf 1080978823360118984) (lf 1004407181514620964) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718439) (lf 936842191719497770) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 918821190502735902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 918834384642506806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 140748226887688) (lf 761939) (lf 761939)) (node (lf 17114800375) (lf 7674611236765148987428) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805797005) (lf 1080976073842098252) (lf 10805797005) (lf 10805797005)) (node (lf 125907840311429) (lf 17046683772) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 6493992581253686394892) (lf 1990885) (lf 1990885)) (node (lf 141303956250849) (lf 8707800052675719594040) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 1143997876692549656) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 122606285062156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 738678309751390228) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 532529) (lf 11274813480) (lf 532529) (lf 532529)) (node (lf 8117540287063797563540) (lf 140751649767472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 828760198708920370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1745045) (lf 100066497396790) (lf 1745045) (lf 1745045)) (node (lf 66524279021593) (lf 9371954895824997842998) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 8707655911099364409352) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 8707800041680603316260) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191075032088930599054) (lf 9150296712871999160344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 1117005965339246656) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1153014972490792972) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3375437) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 819742001921966110) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092016033906830) (lf 1004399483456716814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 8707655917696434176020) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301854223) (lf 3539321) (lf 5301854223) (lf 5301854223)) (node (lf 16308920467) (lf 1116985074618204200) (lf 16308920467) (lf 16308920467)) (node (lf 1777815) (lf 720652915320127496) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 1062953976402378814) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159239) (lf 15033172003) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 8781587002582412951560) (lf 1810637) (lf 1810637)) (node (lf 8523849851) (lf 1153018273038991402) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 8855355999663247949896) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 8707718963693170966540) (lf 16443547813) (lf 16443547813)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 3288637453) (lf 1080950779504230430) (lf 3288637453) (lf 3288637453)) (node (lf 7583965261) (lf 122607493185586) (lf 7583965261) (lf 7583965261)) (node (lf 69826438291535) (lf 1098968479770247204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435924489) (lf 3539327) (lf 5435924489) (lf 5435924489)) (node (lf 1499191) (lf 9371954888128416448552) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1152999579059339272) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798484) (lf 1099005863165591656) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715631349897) (lf 109962102112320) (lf 101715631349897) (lf 101715631349897)) (node (lf 1614019) (lf 13825441870) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 6051198665889813790732) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358985975) (lf 7674701315354766327856) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 12282306727) (lf 1008889885857677336) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443753096) (lf 8855392030659290234956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 828750301896310798) (lf 1908841) (lf 1908841)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 927825094444171288) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 8707655914397899292686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261243017) (lf 3260777) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040386703) (lf 9371900839435329765406) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 1004403883113906214) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 1098971778305130538) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678253408260) (lf 1080971123556745246) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 100063880151094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8560027915313891016712) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 7010555471708161441828) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 1144037463741677664) (lf 10805747853) (lf 10805747853)) (node (lf 8412670170696942895236) (lf 1008916274136809536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7231862344203410636812) (lf 1990887) (lf 1990887)) (node (lf 1157564758855909600) (lf 8781713129760258621496) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 7527028273677414498334) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 1004399483322499084) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 801728704534691860) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (node (lf 729159) (lf 950373882933149752) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 1062947379332612146) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691192343) (lf 1597504) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 1144014369366966326) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956932425629850) (lf 7010591485112017682440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956283625) (lf 8560081975002093977638) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140077751713934) (lf 756688304577249304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 1117009263874179136) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 7231916387398939181068) (lf 7315693605) (lf 7315693605)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465229) (lf 116009215361044) (lf 5436465229) (lf 5436465229)) (node (lf 110016824881924623630630988) (lf 9002947938064399990804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 1466533) (lf 7822320299542938452008) (lf 1466533) (lf 1466533)) (node (lf 1827015) (lf 6789032397843495747592) (lf 1827015) (lf 1827015)) (node (lf 9445818464107209818288) (lf 936856485370658884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31337759301641) (lf 16107462768) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200551833759) (lf 13422788680) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 1153051256106614792) (lf 778271) (lf 778271)) (node (lf 139654823035114) (lf 8707718980185845383210) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 6778331173) (lf 112160387203096) (lf 6778331173) (lf 6778331173)) (node (lf 128107668906181) (lf 8265096218100487585864) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 8560226075896518934540) (lf 7047274567) (lf 7047274567)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265060569100) (lf 7527172388865490616350) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 7584096337) (lf 122608701145156) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 801732003874881574) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080049508360) (lf 1080947480969371672) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 34638307680295) (lf 1144006672785571880) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 747685508200841224) (lf 5973286937) (lf 5973286937)) (node (lf 16712114405) (lf 140753327358060) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576596) (lf 113260637044800) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 747685508469276684) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358953151) (lf 1153025970023153712) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282290311) (lf 1143997876692058136) (lf 12282290311) (lf 12282290311)) (node (lf 15772262603) (lf 9372026965513663807564) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 1062937482520002574) (lf 66527500509225) (lf 66527500509225)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 116009215262728) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 8707691943194918322190) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812294652502150) (lf 3195245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953479747289230) (lf 9372062969021915398174) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 1004407181917274154) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 855780696961564720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 107212987924510) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558553) (lf 900819989354315830) (lf 35737953558553) (lf 35737953558553)) (node (lf 614427) (lf 6494019600652427411464) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 9002803831672416895012) (lf 2039929) (lf 2039929))) (node (node (lf 1220749) (lf 6715326495137909162008) (lf 1220749) (lf 1220749)) (node (lf 98531217785703672605851654) (lf 1144024264971190336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6494001588452941152268) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1153035866567475262) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222821) (lf 756691607138664478) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644900102929432590) (lf 1004417075508805644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 936836693356052500) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 3342709) (lf 5167489035) (lf 5167489035)) (node (lf 16107577512) (lf 11275305000) (lf 16107577512) (lf 16107577512)) (node (lf 974919) (lf 1062972120357503038) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 882806692772347960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 13690830883) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 14227767360) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 1153022668803866632) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 1153035864956862502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 9150341748868272947224) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485877828) (lf 1117015860944044096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 9002803818478277361676) (lf 15906709733) (lf 15906709733)) (lf 3408145))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 131951999451166) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192783) (lf 116009483894820) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 801730904363253796) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 927828394254614662) (lf 3506557) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515685) (lf 8855355982071061905448) (lf 1515685) (lf 1515685)) (node (lf 1630359) (lf 9002641686692668473352) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 140750643003460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 16644595832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 131955086458956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 6272532573176966791180) (lf 1826975) (lf 1826975)) (node (lf 1711436586065690716) (lf 1153035865225297962) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15369281669) (lf 131951596797976) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 1008916276016054344) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1153051256375050252) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040468651) (lf 9150485867354883948574) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573321) (lf 134155385176180) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 1044926383753330726) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 828750301493657608) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 131952334995520) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 136354475212896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397715736690848) (lf 828750301762093068) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099734106334) (lf 1153035865627951152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 954876379022393422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 6125057700878335901710) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 9150666008041444212760) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 950373879711924232) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150634525732254580904) (lf 8781587005880947834894) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 8264961092519480180776) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 950373882396278832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 1062946279820984368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 12214255651) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 927841587118587958) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056413) (lf 6789194527430081380360) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 1153022670682914852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 7526983234382605828120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 112158508154944) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 6789167508031340363788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1153052360450097232) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 7379517371482252951582) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 140752454778892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 140748226986004) (lf 1941613) (lf 1941613))) (node (node (lf 13758472325) (lf 3424633) (lf 13758472325) (lf 13758472325)) (node (lf 11289920813158002606098) (lf 927833887450071080) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777875) (lf 140753327874156) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 1098979474886524984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 13826023502) (lf 10671546515) (lf 10671546515)) (node (lf 1116994424628641944) (lf 1015872) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101305037) (lf 9002893888271801679880) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 7674638261661448142890) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 819738699360550936) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 1144046255204073536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 7674674273965792755724) (lf 16443613413) (lf 16443613413)) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (node (lf 7315267627) (lf 900806791725056030) (lf 7315267627) (lf 7315267627)) (node (lf 62127843418185) (lf 122606956314666) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 936838893184614436) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3288457225) (lf 3408255) (lf 3288457225) (lf 3288457225)) (node (lf 1351829) (lf 9371873823335123632168) (lf 1351829) (lf 1351829)) (node (lf 6510288981) (lf 6493893499862860808200) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 1098992669026058320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520954929289) (lf 1597564) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 116562057658446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 8707502790911056789516) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 7231952435987167510576) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192706764834) (lf 900803493190172696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7969930299079227113608) (lf 1117002667073142856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 747685508603494414) (lf 16040911015) (lf 16040911015)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243151) (lf 918821193724297246) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579145) (lf 1004396186398179364) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 792727003643379754) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 107212987432990) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 1044923083607834632) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 6494019616045590200356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 139648916504640) (lf 1269907) (lf 1269907)) (node (lf 125908377215173) (lf 16107143280) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 1062937482385784844) (lf 876611) (lf 876611)) (node (lf 9408965512754617893054) (lf 1153051258790969392) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241189) (lf 7822338305145354944536) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1117005965608026190) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 7674584203072756809742) (lf 132506789404841) (lf 132506789404841)) (lf 3195179))))) (node (node (node (node (node (lf 90119) (lf 3195187) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 7822347312344609701912) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939107644646129676) (lf 1117009264142909524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 7674611224670521081870) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819193999) (lf 9371873817837565493278) (lf 12819193999) (lf 12819193999)) (node (lf 1080987069898670280) (lf 1044957720103157796) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 1044928582776586282) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243039678253408274) (lf 927831144039825438) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 9076653869361651925158) (lf 927841584031465526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 8707628904894762926116) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 112163273277516) (lf 1319067) (lf 1319067)) (node (lf 8412670172896167502018) (lf 918844280247222336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 6567779557548658819084) (lf 1876163) (lf 1876163)) (node (lf 141304291852528) (lf 9002947957855609290808) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 92369580261406) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1004392886252634124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 747685509006147604) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 7583834161) (lf 109962437656616) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406036) (lf 140752455073840) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 882803394237464626) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 524323) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750265880) (lf 1080963974449463350) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056395) (lf 9002803816279254106120) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 1153035864822644772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843104918) (lf 711652312329994264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 113258019799104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 6567833600744187363340) (lf 7047258149) (lf 7047258149)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 9371765731446508404766) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 1004407180038225934) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 1153018271562596372) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789794827) (lf 3187075) (lf 43432789794827) (lf 43432789794827)) (node (lf 133602945163411) (lf 92367298756648) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728711) (lf 6051162634893771505672) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 1071961175657136190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216672799) (lf 123158724870216) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 9002947931467330224136) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 8707664936990316838954) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 9150503904843137646664) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1153025967607234572) (lf 15369543845) (lf 15369543845)) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 7315267621) (lf 1116979577060065310) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192777) (lf 122607895838776) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 140748495519780) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5436219405) (lf 10939990040) (lf 5436219405) (lf 5436219405)) (node (lf 34638441930803) (lf 9150666016837537234984) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 720657313366704136) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250566740) (lf 140753058922600) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 119309428007049) (lf 109964249595968) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 139651802185806) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358985967) (lf 8560145030894435418160) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503532199) (lf 1080947480969347096) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 9371954907919625748556) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 882793497424855054) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 9371873814539030609944) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1117024657305698416) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 1153018271159943182) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040583311) (lf 9150666011339979096094) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 1004407181648838694) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 140748898172970) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 1116982328389730334) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 1144014369366474806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 6494001586253917896712) (lf 1007699) (lf 1007699)) (node (lf 17114783927) (lf 7674638258362913259556) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319061) (lf 1117024659922944112) (lf 1319061) (lf 1319061)) (node (lf 8412670172895966150788) (lf 1080973869248479296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 7674584201973245181964) (lf 1892547) (lf 1892547)) (node (lf 141303889133792) (lf 1153051259327840312) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 7822176178857304195102) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465414) (lf 1004403881369075724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 828750302298963988) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 123156577386536) (lf 7583703081) (lf 7583703081)) (node (lf 974937) (lf 1044957721445335096) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 1098976176351641650) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080563219) (lf 13422362659) (lf 2080563219) (lf 2080563219)) (node (lf 101717107875993) (lf 13422362688) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283577) (lf 8707655927592038826022) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805829785) (lf 7379454317788934766616) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 116556554731584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 7674638245168773726220) (lf 7852564549) (lf 7852564549)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 113260301500446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412361) (lf 122606285127700) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 747687708834709540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 1466517) (lf 9150485872852442087464) (lf 1466517) (lf 1466517)) (node (lf 2023647) (lf 7674476113383164837896) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 1044942876427747396) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 16107044931) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 139651399532616) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 720654015100207116) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 7674728333653995716650) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348921001831055364) (lf 113259898847256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502109321) (lf 8855392028460266979400) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879669927) (lf 7600959365160463040542) (lf 11879669927) (lf 11879669927)) (node (lf 114912858317001) (lf 129756533358700) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 828753601639153702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331226124) (lf 1116976278525206552) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93696104730989123407855638) (lf 12214337590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 765699906710355976) (lf 8120901657) (lf 8120901657)) (node (lf 16712114389) (lf 1099009161700474990) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822186296669536392) (lf 113262784528448) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 14228095060) (lf 46734412128261) (lf 46734412128261)) (node (lf 8302034753247350751392) (lf 765699906978791436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358887615) (lf 1153029268558086192) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503646887) (lf 7527172385566955733016) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 1117004866096398412) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 1071944681774759950) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 954846692208443416) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510062301325) (lf 122606285029384) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063176) (lf 7674728318260832927758) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900812294652502148) (lf 3162479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731369614) (lf 1144001175227432990) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135043605) (lf 140752455024682) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 882802294725836848) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 1144001175226703902) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 918834387863830582) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007643) (lf 6789167505832317108232) (lf 1007643) (lf 1007643)) (node (lf 66528440393785) (lf 1153018272636338212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1810573) (lf 86871619387416) (lf 1810573) (lf 1810573)) (node (lf 13893181639) (lf 927853678659469376) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 7674593209172499939340) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 9371702681051725103134) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644899552838074382) (lf 1044957718492545036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 1044923084413141012) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 140752455188542) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 936849888300892216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671562903) (lf 13691543628) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 15033172032) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 7674701293364533772296) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812360920) (lf 8707908129171172032550) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 123156108132504) (lf 756688308603781144) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135164195684672269221896) (lf 123153624596544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1153018271025725452) (lf 16443580645) (lf 16443580645)) (lf 3440913))) (node (node (node (lf 1006706695) (lf 3490127) (lf 1006706695) (lf 1006706695)) (node (lf 128654337392778) (lf 136350046027806) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223439) (lf 122606553661476) (lf 6510223439) (lf 6510223439)) (node (lf 1080994218402152652) (lf 828752502127525924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1006739465) (lf 3539325) (lf 1006739465) (lf 1006739465)) (node (lf 1515669) (lf 918826691282436136) (lf 1515669) (lf 1515669)) (node (lf 2023575) (lf 1152998479547695112) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1044949473497514064) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 1015843) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 136353133035596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 6493893502061884063756) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037532) (lf 9003074050948594499626) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1026913085091496068) (lf 136349643374616) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 9150666034429723279432) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 720657313769357326) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 2751668233) (lf 3490145) (lf 2751668233) (lf 2751668233)) (node (lf 12819243175) (lf 900806795214782494) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595529) (lf 17181597856) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 1062940782262845478) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 855771899257929736) (lf 14564368537) (lf 14564368537)) (node (lf 8121147507) (lf 6494001601647080685604) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595987) (lf 131954482479168) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 15033401440) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 882793497290637324) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 8707908134668730171440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663461) (lf 9150485864056349065240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9371900865823608832078) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 6272631653468280750094) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 1080947481775046680) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8707854109071898132676) (lf 1004417075240370184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 9002947934765865107470) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 8855256902879259574312) (lf 4362477609) (lf 4362477609)) (node (lf 134704738771141) (lf 1004417077924724784) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488242360368) (lf 1071953479075741744) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295441557) (lf 12215148598) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 954863184882860086) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 7010555456314998652936) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 7674701308757696561188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399830) (lf 7600770210677578252312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 1144026463994478656) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 7010528436916257636364) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1153055658985029712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 7822239229252087496734) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 122606285078542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722712141) (lf 7231862348601457147924) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112159649513604) (lf 3449251) (lf 112159649513604) (lf 112159649513604)) (node (lf 1378164161560985618) (lf 954855485616947240) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1827033) (lf 140753462091886) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 140749837697080) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159251) (lf 14227767331) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 17046683712) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1153029265873731592) (lf 1843421) (lf 1843421)) (node (lf 9445854497302006923448) (lf 8560081977201117233194) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 136347764326464) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 8707691942095406694412) (lf 15906676933) (lf 15906676933)) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 2885984269) (lf 918821190502973470) (lf 2885984269) (lf 2885984269)) (node (lf 5436448841) (lf 116010289201200) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 1044925284241702948) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 3441023) (lf 5435940873) (lf 5435940873)) (node (lf 2007205) (lf 8855392010868080934952) (lf 2007205) (lf 2007205)) (node (lf 5973385289) (lf 7674485120582419595272) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 140751448309840) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715631349911) (lf 17046683683) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926222979120) (lf 123159127523406) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 8781289767206029213708) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 7674674293757002055728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 918817891968090136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 9372062992111659581512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 765699907113009166) (lf 16577781927) (lf 16577781927)) (lf 3522847))) (node (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583345) (lf 9371864810638310735902) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353741) (lf 950356289404665892) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 801734202898137130) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074131) (lf 900806791724818462) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 12214829110) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1062937482117349384) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 6567806592340562624548) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269899) (lf 1080973869248479267) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 139654083887216) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 1098966279404814348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969585) (lf 8707908135768241799218) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 31339370061863) (lf 8855355973274968883224) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947140) (lf 9372062995410194464846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 8560027918612425900046) (lf 136904835915977) (lf 136904835915977)) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 8855364980474223640600) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 9372062998708729348180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 8560054940210190172174) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040419471) (lf 9150539910550412492830) (lf 16040419471) (lf 16040419471)) (node (lf 1080987069898653896) (lf 140752454975524) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 1062942981286101034) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981044251920580612) (lf 927848736225869854) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 954863182198341686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 6493992579054663139336) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 9002776810074652622884) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269909) (lf 1117009268907638868) (lf 1269909) (lf 1269909)) (node (lf 7822338331541218279556) (lf 927851479636181056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 6789140486433576091660) (lf 1876131) (lf 1876131)) (node (lf 141304291852512) (lf 1153035866164822072) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 756691603112132638) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 1004396184787566604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 765699907515662356) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 925745) (lf 112161460944936) (lf 925745) (lf 925745)) (node (lf 9002984002601856041108) (lf 140752455090226) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 936846589766008882) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1335360) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 1663131) (lf 1153018270757289992) (lf 1663131) (lf 1663131)) (node (lf 141303956299961) (lf 9003074047650059616292) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874311) (lf 1144027563506122816) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 6789194529629104635916) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 10603724830) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535523156041) (lf 1062972117136277518) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 8707691946493453205524) (lf 7315693645) (lf 7315693645))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 1144006672785080360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014896) (lf 1098982773421408318) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 131954818023496) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 1153035862943596552) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 8707691958588081111082) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351717) (lf 10201071640) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 918844283468480584) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 7315267597) (lf 86869740617758) (lf 7315267597) (lf 7315267597)) (node (lf 6510223433) (lf 122608298491966) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666995278) (lf 765703206855852070) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5436219401) (lf 13087473688) (lf 5436219401) (lf 5436219401)) (node (lf 31339772796967) (lf 1080956277868068904) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 7674512142180183867400) (lf 6510288921) (lf 6510288921)) (node (lf 16712114419) (lf 1071986464424575084) (lf 16712114419) (lf 16712114419))) (node (node (lf 6789122479188201341064) (lf 112161125400640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 7231790286609372577804) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358985919) (lf 8707718983484380266544) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 100616656707719) (lf 1116976278525181976) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231115) (lf 9150666036628746534988) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 936836692953399310) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 1144046255204171888) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 7674674275065304383502) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780697633505422) (lf 1080950780309930014) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 140752454991910) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 801737501433020464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268876947) (lf 1116999920575774750) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 8855337975369133785142) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 7674593206973476683784) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 8560081973902582349860) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319053) (lf 1117024662070427760) (lf 1319053) (lf 1319053)) (node (lf 1630279) (lf 1117002666804314176) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707601870102859120652) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 1153055657374416952) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 8855193846986918133790) (lf 128105521160359) (lf 128105521160359)) (node (lf 100948774286038799349235726) (lf 950363984375562252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 855771900063236116) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 131952670539816) (lf 7583834161) (lf 7583834161)) (node (lf 729111) (lf 1062972119954849848) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 140749435043890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080563207) (lf 13423108168) (lf 2080563207) (lf 2080563207)) (node (lf 136901614297257) (lf 13690830912) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 8707691956389057855526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813471) (lf 7527028270378879615000) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 1144030862041055296) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 8707655913298387664908) (lf 7852564517) (lf 7852564517)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 116558836432926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843434569) (lf 950373880517230612) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 765702107344224292) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706439) (lf 3441021) (lf 13892706439) (lf 13892706439)) (node (lf 2007219) (lf 900812292772921384) (lf 2007219) (lf 2007219)) (node (lf 1826967) (lf 8559919828922833928200) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 1062957274937262148) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 16107724912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 116561923440716) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827023) (lf 6051171644292049518604) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756268) (lf 8560226092389193351210) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11342749829) (lf 116558433779736) (lf 11342749829) (lf 11342749829)) (node (lf 128106595131529) (lf 954873080487510088) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 8781587004781436207116) (lf 7449927719) (lf 7449927719)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 12819243179) (lf 7822320294045380313118) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573325) (lf 129757338665068) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 882796797167697958) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023082331226120) (lf 83571205759000) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 792721504474628104) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 140753461575790) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576584) (lf 116559171977280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 792721504743063564) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 140204578889919) (lf 8707800048277673082928) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15503515783) (lf 7600959361861928157208) (lf 15503515783) (lf 15503515783)) (node (lf 15772278987) (lf 9372062994310682837068) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 1098966279539032078) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 9371900836136794882072) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323533) (lf 950356287525617672) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 8560226076996030562318) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3211631) (lf 1138699) (lf 1138699)) (node (lf 1071961176731336846) (lf 100066832859176) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 1004403883784994864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 936845490254381104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253525) (lf 1144003926154002462) (lf 1253525) (lf 1253525)) (node (lf 31339772715033) (lf 8265069186607118663734) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 7674611221371986198536) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 8707664933691781955620) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990879889287708812) (lf 711652308303462424) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503794375) (lf 1080976068271767616) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 6494019602851450667020) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 8707908152260916215888) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 100066161770526) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967755) (lf 1062972117002059788) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1062937482922655764) (lf 16846250155) (lf 16846250155))) (node (node (lf 630797) (lf 3375481) (lf 630797) (lf 630797)) (node (lf 1378131176212152338) (lf 900812289283194920) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 974871) (lf 1099000917779185732) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 1044936279357980728) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 13691805772) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 16107044928) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 1153025967338799112) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360888) (lf 6789194546121779052586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 9371702677753190219800) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 1117024657037197376) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 8707664920497642422284) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 3288686629) (lf 10604216350) (lf 3288686629) (lf 3288686629)) (node (lf 7583965263) (lf 122606687879206) (lf 7583965263) (lf 7583965263)) (node (lf 131957302051020) (lf 855774099891798052) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 3288457229) (lf 3359103) (lf 3288457229) (lf 3288457229)) (node (lf 2007225) (lf 9150512894450206359592) (lf 2007225) (lf 2007225)) (node (lf 9076798002143725928598) (lf 720654014831771656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 1062963872007028816) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832560971784) (lf 1335420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 13691224140) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 1153051258388316202) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 10201563160) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1080973870054113352) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 7674512145478718750734) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 4899151881) (lf 3514795) (lf 4899151881) (lf 4899151881)) (node (lf 11879637135) (lf 9371846796239801221150) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353743) (lf 17181696160) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 1098969579281874982) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 882793497022201864) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 7674593222366639472676) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595979) (lf 10939760704) (lf 2080595979) (lf 2080595979)) (node (lf 125907840344261) (lf 139653010145376) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 936836692819181580) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 1153049059767681072) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338833174565) (lf 900803496679899160) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 8855446074954330406990) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 6493992582353198022670) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457321)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678565896) (lf 9372026936926361485336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8117504253868195217548) (lf 140752454746120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 1153035863346249742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 401449) (lf 9150404808059149271080) (lf 401449) (lf 401449)) (node (lf 134704470204565) (lf 1044957720908464176) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 1098975076840013872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220741) (lf 12214362166) (lf 1220741) (lf 1220741)) (node (lf 66524816023593) (lf 8855446061760190873654) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 7674638242969750470664) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 8707718976887310499876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399822) (lf 7822131139562495524888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 954876376337989696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 7674611223571009454092) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1153055660595642472) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 8855256897381701435422) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125297806) (lf 1004392886386851854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930637) (lf 1153014973027663892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1008898681950699560) (lf 12282388627) (lf 12282388627)) (node (lf 1777863) (lf 140753864745076) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 882809991307231294) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546503) (lf 14228414548) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 112163608428616) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045)) (node (lf 9445854496202495295672) (lf 8707655929791062081578) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 1144050653250650176) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 9002839847275296391180) (lf 15906676901) (lf 15906676901)) (lf 3195157))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 7315218469) (lf 927828389891932190) (lf 7315218469) (lf 7315218469)) (node (lf 62128917192781) (lf 122607358967856) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1062939682751217700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219407) (lf 3473791) (lf 5436219407) (lf 5436219407)) (node (lf 2007189) (lf 9150539916047970631720) (lf 2007189) (lf 2007189)) (node (lf 8120901717) (lf 8559928836122088685576) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250681444) (lf 1062977066146562152) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 131955220676686) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 1152999579327774732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 8707691961886615994416) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120682653817520134) (lf 927825091357048856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 1144024264971616328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 792721504877281294) (lf 15503777959) (lf 15503777959)) (lf 3178789))) (node (node (node (lf 92919001325703) (lf 3228003) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468623) (lf 7822347315643144585246) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353737) (lf 1004399484933111844) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 828755800662409258) (lf 17114718443) (lf 17114718443))) (node (node (lf 46730922074117) (lf 900809546275553310) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 1071944681372106760) (lf 14564270233) (lf 14564270233)) (node (lf 8523800679) (lf 6789167521225479897124) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 109962102538312) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 16644014200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 140748226920460) (lf 1892581) (lf 1892581)) (node (lf 141304358969569) (lf 7674701319752812838968) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 26940786663433) (lf 9150503878454858579992) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 1144027563506499662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 8707601871202370748430) (lf 136904835915945) (lf 136904835915945)) (lf 3260715))))) (node (node (node (node (node (lf 548883) (lf 3277107) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 9150512885654113337368) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724082885) (lf 1144030862041382996) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899561) (lf 7674638246268285353998) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819161231) (lf 954849990743326750) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 1004399485067329574) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1071950180540858410) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678052057092) (lf 1080953531370700830) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 1080963973643763766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 7674584199774221926408) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 1153014974101405732) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269901) (lf 1144037461594194016) (lf 1269901) (lf 1269901)) (node (lf 8412634141899923931268) (lf 954873077803057216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 7010501415318493364236) (lf 1925351) (lf 1925351)) (node (lf 141304291786976) (lf 8707908139066776682552) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 101716705222823) (lf 7379454321087469649950) (lf 101716705222823) (lf 101716705222823)) (node (lf 1695823) (lf 950356287794053132) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 792721505279934484) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 4362477609) (lf 113260972589096) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 1004407182856798264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 1044932980823097394) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080579607) (lf 548928) (lf 2080579607) (lf 2080579607)) (node (lf 12416639129) (lf 1116992771468492854) (lf 12416639129) (lf 12416639129)) (node (lf 2056347) (lf 7674647250169005228040) (lf 2056347) (lf 2056347)) (node (lf 136905775456441) (lf 1153051257985663012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843072142) (lf 92369177608216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 1080980466318344256) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 7010555458514021908492) (lf 7315693637) (lf 7315693637)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 109961766567966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 140752454795278) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 8707800032884510294036) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671480971) (lf 3375485) (lf 10671480971) (lf 10671480971)) (node (lf 1515699) (lf 7527172394363048755240) (lf 1515699) (lf 1515699)) (node (lf 1728663) (lf 6493884492663606050824) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 140750240350270) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31337759301653) (lf 16107044899) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325175) (lf 136352864600136) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 8781695088973470040072) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 1153022671085568042) (lf 17114816747) (lf 17114816747))) (node (node (lf 2751766533) (lf 109961363914776) (lf 2751766533) (lf 2751766533)) (node (lf 114912455598217) (lf 9371873840927309676616) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1153029266142167052) (lf 7449944167) (lf 7449944167)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 7315169293) (lf 1144001175226941470) (lf 7315169293) (lf 7315169293)) (node (lf 7583965257) (lf 116011631378500) (lf 7583965257) (lf 7583965257)) (node (lf 13503584176538450182222) (lf 792724804620124198) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225005487863463944) (lf 89620398735384) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 34638441930791) (lf 1116985074887098408) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 738678308946083848) (lf 8120901705) (lf 8120901705)) (node (lf 16443662549) (lf 1099008062188847212) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969714099905612644488) (lf 112163272884288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 738678309214519308) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358953199) (lf 8781505959779352690736) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875314855) (lf 83571205734424) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 1080976069077368908) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 1044923084010487822) (lf 62129453998121) (lf 62129453998121)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 8855392002071987912728) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 1144050653250683000) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 8560117990604973473806) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176731369638) (lf 1116979577328959518) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 1004399485335765034) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 828759099197292592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220755) (lf 89620801880094) (lf 1220755) (lf 1220755)) (node (lf 35737953558569) (lf 9150485880549023481910) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007691) (lf 8560036922513145774088) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 8707655926492527198244) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1810593) (lf 131954482577520) (lf 1810593) (lf 1810593)) (node (lf 5302198343) (lf 109959484866624) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1153011673955860492) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8707746012778725933118) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 9150341752166807830558) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 1004407179904008204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 882793497827508244) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 136350717116456) (lf 16174686377) (lf 16174686377)) (node (lf 778263) (lf 140752455139384) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 855785095008075832) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691241495) (lf 13423370312) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297241) (lf 13825065024) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389402717) (lf 9002839845076273135624) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 8560226090190170095654) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954585) (lf 7822176175558769311768) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874249) (lf 1080987063388209216) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 8781442889593360089100) (lf 6778560549) (lf 6778560549)) (lf 3375377))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130965958639626) (lf 123155906297886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465225) (lf 140752454844436) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218402152652) (lf 792723705108496420) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892837519) (lf 3473789) (lf 13892837519) (lf 13892837519)) (node (lf 16443138213) (lf 9371846801737359360040) (lf 16443138213) (lf 16443138213)) (node (lf 2023623) (lf 8707493781512778776584) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 1098986071956291652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 123158993305676) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 6124958620587021942796) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756252) (lf 8707800044979138199594) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 15369314469) (lf 123155503644696) (lf 15369314469) (lf 15369314469)) (node (lf 128107668971721) (lf 9371900862525073948744) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 1153035863212032012) (lf 6912794663) (lf 6912794663)) (lf 3522841))) (node (node (node (lf 1677795335) (lf 3440993) (lf 1677795335) (lf 1677795335)) (node (lf 11879669903) (lf 8855337962174994251806) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595533) (lf 134154579869812) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 936839992696242214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023082331209736) (lf 1144003925751349272) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 801728703729385480) (lf 14564368585) (lf 14564368585)) (node (lf 1117027414004498644) (lf 140753864228980) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7969822190145161560200) (lf 123158389325888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 131956428636256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 801728703997820940) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 140204578824383) (lf 9002947953457562779696) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 7822320290746845429784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1144026463994871884) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 140748226936846) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 9150593950447406153752) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 1004407179635572744) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 8707800029585975410702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176328683662) (lf 7379517376979811090472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762089264516544363790356) (lf 1004407182319927344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 1044931881311469616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295441557) (lf 13087604776) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 8855364996966898057270) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 1153014972222357512) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 8707691955289546227748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 1117004865827602496) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 6567806579146423091212) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 9003056057440805912656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 819741997895434270) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967695) (lf 1071979316256817164) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 1098966279941685268) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 1378164161762451490) (lf 918826688061112360) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 103367511432038938879508502) (lf 1099008066416705644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347121) (lf 1062950677867495480) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282175639) (lf 13825761358) (lf 12282175639) (lf 12282175639)) (node (lf 136901614182553) (lf 16643981376) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812229816) (lf 7010555475006696325162) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 131949717749824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 7010591487311040937996) (lf 15638241445) (lf 15638241445)) (lf 3490065))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 3288686605) (lf 139648580960286) (lf 3288686605) (lf 3288686605)) (node (lf 53331750395977) (lf 116009886548010) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 882795697656070180) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5435940877) (lf 3383707) (lf 5435940877) (lf 5435940877)) (node (lf 16443187365) (lf 927833890537193512) (lf 16443187365) (lf 16443187365)) (node (lf 1777753) (lf 6051171642093026263048) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1071971071261786192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520954929301) (lf 1015875) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 139651667968076) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 8559928838321111941132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 8707664940288851722288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10846928731713944436742) (lf 139648178307096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443769540) (lf 9372026963314640552008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 738678309348737038) (lf 15638257831) (lf 15638257831)) (lf 3473695))) (node (node (node (lf 4899282953) (lf 3539297) (lf 4899282953) (lf 4899282953)) (node (lf 16040468647) (lf 9150503881753393463326) (lf 16040468647) (lf 16040468647)) (node (lf 123709085556937) (lf 1004393987374891044) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 140748629737510) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 89620801388574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 936836692550746120) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 8560036937906308562980) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302683) (lf 13087244352) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 136355548954736) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 1044923083876270092) (lf 942183) (lf 942183)) (node (lf 9445881518900173848766) (lf 9003074054247129382960) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 22542605918217) (lf 9371846792941266337816) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 7010501416418004992014) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 1116976278794076184) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707800064226900869260) (lf 1004380791624548364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 8707908115977032499214) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 819747499480105000) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834406084) (lf 1062972119417978928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 140749300826160) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 13087719478) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023577) (lf 1008906380411404342) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 8560226089090658467876) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777367054) (lf 8855148807692109463576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 1080977167783411776) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8707628891700623392780) (lf 7852597349) (lf 7852597349)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 9150404802561591132190) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125265038) (lf 1004396184921784334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 7674638249566820237332) (lf 8389533805) (lf 8389533805))) (node (node (lf 2080497675) (lf 3506553) (lf 2080497675) (lf 2080497675)) (node (lf 16308953267) (lf 1080956277062369320) (lf 16308953267) (lf 16308953267)) (node (lf 2023641) (lf 5239505895649074839560) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 1044939577892864062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282224791) (lf 14228676692) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 113263120072776) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 8707800026287440527368) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 9002803834970951778346) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 139646433460288) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1153022669072302092) (lf 16443547845) (lf 16443547845)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 7315218445) (lf 954849988058808350) (lf 7315218445) (lf 7315218445)) (node (lf 6510223437) (lf 116010423418930) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324303) (lf 1071946882005975076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288440841) (lf 3506559) (lf 3288440841) (lf 3288440841)) (node (lf 1098979476094877844) (lf 1008898683830009896) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5973385241) (lf 8707502788712033533960) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316500) (lf 1071984265401319528) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 136353267253326) (lf 581699) (lf 581699)) (node (lf 141302345474209) (lf 720657313635139596) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457101795695841518534718) (lf 1153022671488221232) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144912192639614982) (lf 954846689523925016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443769480) (lf 927853681746493516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 801728704132038670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3260771) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819194023) (lf 9150512888952648220702) (lf 12819194023) (lf 12819194023)) (node (lf 1008921229322191048) (lf 1004403882979688484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452495) (lf 882798996190953514) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1243006692703223812) (lf 900827138461597726) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505322663) (lf 900819985864589366) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 1098966279136378888) (lf 16711884953) (lf 16711884953)) (node (lf 8523800631) (lf 7010528450110397169700) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 1080976068271767587) (lf 10671579275) (lf 10671579275)) (node (lf 117111747289221) (lf 139654620758136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 6272631652368769122316) (lf 1925349) (lf 1925349)) (node (lf 141304358904033) (lf 8560226100085774745656) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727649128487) (lf 918817895189413912) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827885064449117683724) (lf 9150593983432754987092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608430249) (lf 7674593210272011567118) (lf 128108608430249) (lf 128108608430249)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p32884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d40fc80990c4a17346958d3d0d66093c3fd88b310fa0b542128d270f26341c0da8d43082e1b2c2bd44178b620d7469b84170cb1406e16a8d2a8fd31e4c68387e91a1a09cc13f8d1d04aa34523f4c7931a0e2b9468a87e92007097469f47e995ca34542128d270f26341c0da825504b63474665827904f6336c6a086250b9a3f9c3f487eb118623143ee887b2006350c2d686cb039600042bd50038f26341c0da8c1918360e2c2dc81cb0b5e407c20b8d3695cb1e4c68381c104da347413082632052332a212c42520563472212c4250f26341c80d8ccb04da096c68a482f8c521062212d02303e21e4c6838d33207234f42d184250fca21a441782c70492400c69f826b1a2a096c6658d450d6e195416682cb07e6105c57244258f26341c0da8424a07307c41638d2b04563434173904f0f26341c0da81d903ae173402b9038a047408c1638d2b0f26341c1078d3d209634fc819c6b30561408e3c98d07204640cc68a5023858e34ac811904f8fd2230c3ee87931a0e06d416682cb1a8633942d680350395413635985b10bae08ac30a504b8f26341c1638d2b03ea3434801c7931a0e09748014425884a072a824c2e10e2e0c8a2b1c4bd097e158a823c703208b13ec3088738a0471e4c683826b04da343469981f52045410e2ba81dea0830d741fc8370a07f064c04e4ae595ca34da81ec869105d40ee80287dc8833103420c8528a073350413e8cdaa06f089c0f75035881614a2819c25b2036332a818c5d30b3140be1cb8022a05b0d74249836ea057070c3c98d0704c209541318ccb1a2a40a669f8ff7813e3fda212c03500621094672438b8b721e4c6838025007200d40188d3719ca332c1b0849d0715409e27784d49fab1cb469548b180d207ba3d0c04b1fa91cf63d088b08e6b1cd425f873c910f22cc44350138d3e1942808c6251a811e363c680088f271e4c68e81bd2022404a811c1b705ce07640eb85cd00ae35041428cdaa0271e4c68e81bd1832306c16c8ce5202600bc01b8ccb1a6e408c69f8259204d408e20b9022a0271e4c68e81bd1832306c8098d3f04ca096466590279a2a406604f8193030e02ac12986350a51404e16c8ce52026332c02282db05920b446a18d271a56406481183f3082e34dc2d590258f1e4052811cc191836407a810c8ab118a221280fc193030e40763158656a037063467b50198922124c69b901786c20e2e20b838aa02b0d742d5849306e1404e3c98d1d04ae34540de862d04a6029406a8cdaa02315fc2de8d3f04ca09646658d151003027c12947cf918620023d2c7a50f9d403e2918420a01b1b84457c1070f3b1e74457500b900a22cc3fd500986c20e2a803c06909a922b64168799913222b23c7c0f30d9606ec413882d0f1e1e6440087bf115a0ae436f83190209401646187e88f2b1e543f64ff18c9e18ae314862b0a5122a60a083088ff323143fc47938f263fc43c988a90372400a454c2d11a56401417188a8a00b0b643c9821f0c6e34dc16d82c919ca350c24980371a4e03cc15a88010f1e1eec083500384d634523c9c79305b6350a15ac0f3056940066a2862d0d6e19427ffc799100d204e40088c310253ff61b0804d0b860e1a7fdc58f0ca13fe61b0804d0b860e227fbc62d04a51e4e3c98d0c8f8306dc0ec479d8f3a1f023c9c79311530b2469347f791861fda401c62d0ca11e4e0db82d919ca0b4469580f30d960b9415c88010f1e209c45487930c6e34dc1ae85ab006e124c36f836f0e221c5c1cf8d3d1a8a1af430d479385a234ac17281b70d960b6467280f30572200c3c987eb03e208d469e85cb03b13fd63f58ff3918a200a7f8c2731a650f860dd820305ca0f82212cccb031233da1f0c3e1000a0ae220fc4250a2e107a7f7c4ef1fdb14fc251482b916620aa31bc1bd009a170c0e940ab8c6e02ac1294feb8f2a21f42bd4fe98a6e13b42b546558caa15fc32c4fe78372015c0ed4fe58f5e3f8e46b87d09a7301542e581da95cb0d7401c837106da2b941d4849319c92b966a183a91a712b6e5728ae30db22b6a7f0c6f50e3e2a2e1ac8a6f917222ec40e45638a9615942b187710a4610e2513ca8b144e29c42f28a6e9fbf229441e4a8b951628bc2f18a2c9517179c2f48a8a8c3b1aec30dc61d0afa186a7eec54b091213b426a4d0983fe07cc6844fdb8a9611b41f3843a9fb305dc0d04ef18a9a3f021e4c1b7036a06e477843bb87920eec26a4c2d985a30bc26a4fd78c621a127dacfb5035205fe0bf802287c3172c0ee43db87c212f41ed4fd586c212742df838a8f131da43c446318c6218bc2944fd389fa05aa7e8c17902f6008a7e7c4fd02d917d643685f39196215a2b9c5f50ae617ca7e6c8cb10d93f2e1f283fc9f930fbc2204fc7837a06fc12448538a9e13543b085288edb153c26a876d0a511e8e3d18852895f12d425787589f8b15341c983e708d610ea7e1c54b08e23f061c9843e9f7f0e4c2a5847108753ef62a584770a7215a27ddc3e708353ee619784ff02d905be3ac87d910ea237a0b2c16f09820592054c0a904a53ede2e386250cc93ed609c817d03513ece2d986129f6302241ee4faf89d60c6438e4fad867a3e9a7d5c54309b214ac2ac4fa982ee068a7d3c12f03353e96296845f07f93e8e2a1846909ca15727d0c52d0a86117c7cfc4e50aa9027604e80a10a51) (ReplayFast.packedGroup 6 0x13ac86287d08f370024434879aa0db152483650d5824e0542869c07302a53e9e2a483431f4d21762688166909721d442e48258c363b8a3dcc8250f71055646b884a829b0554256814ca1a341a440e505b8912416a2bac4890ae9433e2f484e700ee0e3c22783b6a19b21dc865c82306b5228e45288a2a193130426987369007200c0b550c790320d62862c8d7103222d43e283590e3e085c0a94ef188e63bc2861c6e70b311fbe2a487eea1830c9c3f048c98e3a0c0e18188c8a17f345440d416f8a8e05ba85bc4eb216d42f6853871c9f9b151c7e650bb90ea21cc7d150b98cee1e2a801c5430a5e1d0480147d18fa223540cd85130eb142de0a882710e390c0e46588b686030c042698302a0f341e438c416f82de066a85ac117026e42ce2798168a163121c36c8498a15f13e483bc137064e41da856c19b0fdb1fb41ac50ab8fd20d5a854cfd10329429e2f988b6a14b1bd46724ae58a86138c2978ae49fdf12247f750a389fa05a2850c48706d2125284fc03b0175203646b880ca13b22dc38e467d8cfa426284dd0011169218646b8861096d426638287090b313fb62448feca12f144c7f450958912045c27984a2a127152c23e84f50ad1208e4128822a1232374428c8a510a1423e03a8152a11b01d466450038eb2400c2ac508b89ce42262f1871ea10f018c047507f8a9606b483f455589c2118c2aa50858bae185a841c0750005420604e8022a0ff04fc1a28fa8a0fb01d4676507b818e008a83cc4b1076d41de08a8168a0eb14e423d8568a0e712cc0a7507180ea053a837c4e108ca155a829c8191042235c43a87d110e6414c0cd506d9faa049c43b819b0fb720943ed480f9176203a835c86f20d322ec3e450678a7641723f7c7ef0335419646588c90ea1418e40c882111ae21d43e888730336141c2ac4d43867e350c7fb47e98fd2235281bd0370fa141863a387450b31407e24687450da11f663ec901f06ad417e244853d0945417624484a2a0b70dcc24f46958a5e150c40c886b118e0d5c2ad86950ea141662d88650a0af122424f505590ea21ca300c54f0696024e33b87768123024400580928bef18042fb5053895a1562828c5e1061a1cea340c67d0d021662827c6e50dd21662825c6770ee1410e334866f0b3140e627f81689837151c60d503791ae21aa60dc55910d6235c3e888d5183540ae27f88b09a6f151c69b4cdb89be121c66d50299f560d54811c873203f21d4410501b89f6182c39d50118e823eac7f4900390d6400646b88d49fef151c37f833f0eb13fa62a386ff06861d627eac4e50ab13f363ac8d4391aa235c40c83549a830d042a48d378a5e196467288c90956232c43685588227044c08580229a670e4c1ef4d2791661d3a68ac8cb1191215e42b8839919620e242cc8bb10b13436166830499cb151c3a086590eb2232446588d899b712640a8885711961f1a60dc19b096a1d6260cc13302d12b963a7855911673f3446445f78e02153c2fb85990e8e19a43b848b1826e05a243ec0c101d9201e369874e900b21d43ec480380da03b2400c71d0ff721cc43a88be8fdf0d543f6c7d10fd3235c40c47e1826e1c2c1824791867a0c4c75746598e821d3a2eec54b1fd115e6277853f094115d629e83730941106618f84eb02a5105e2ee85db09a90eee3858772871706fc2ee88b080071e4c68380031a3a095413182611a2a34fc66582b783823fda138c8bf03b321d43e641c98b6218520dac5b507761862003c1c11001000e2128d2703b2350c36587931a0e16b40e48d33036a306460d82711a2a000c68681bf04ee09d432c8d4119b6026412787fb1166201443e82b705760b8417180071a5615ec12e85c50b8e34fc81b8d3d209a01a403387270e621352001c2711a2a109469381d91a861b2c3c98d07039234cc0da82e9056e201c44c87ef0ffa0e2c66d827d1a8218942e680028717026402b9043049d09c62128d2703b2350c36587931a0e072469981b504de09ac1388cdb1a1a350417480570b9a0adc7fa81de83b31e4c683838b03b2166c2d485a31a7e34f435988031a2a1e4c683838b03b2168c69e85a9082e34fa1c5c61f0716350420c8d3f0b721a84328438b884a349c0e48d330cb2343417485750af2187c3c98d07036a18943108d151a7e0704137838b19b6015c0ef87eb118a1e441298095001203cc16e8ce48cb309ac13b90111a2907660e48d33084a349c3c98d0703b2196417482e31a1a34ac13582771a2a35042e38d3d0e5a413480146598b8a1e4c68381b50cb23504138827704fa34546868cdb0b96015c04c8d3d049e16cc35387fb11661fb40eb81f103ea3f5430a46598aee109469387931a0e06d42e68d0d04d609d468a8cdb0132093c3fd88b3100a0ada20cc7931a0e09c420c41d983b234fc3c98d071832306c12e8d15038240641338cca8833097468a41d98f26341c0da838b0b72106469e90011a2a0764686827519b6026412787fb11661f8432c820f203519663c98d07039706d40e541d9839234cc2128d27083234f41c587931a0e06d417481f903b240ec0e544198d6616e43c98d070ca218b468a8417882e096c66544178d6616e432886290caa306460d81870831000e0ef8003049d07263c98d07036a1fa45728d1504aa097412d81c91a3a34fc665827304f209ec6868cdb1a82)) (q (ReplayFast.packedGroup 6 0x3ece24a838d1f6545ee24383df07b60e341b388330be612528bcd16504e243928bbc03d01193ece1b383d68b1316cc7d985890ddd44de1dc8857092904ee09d9136a2cf02dc8b351758faa213c4555173a2ca09c47d7517189661c5c0a9516f807602ec009808ca2db18e434c516b8dea1d62887c0bd221d43c636990f0a1cb0c64872443b872610ea8b4c0b70045454e3699152a2cf0fac20e516582520c640a951638dea400a8b0c38f0859457e4318884a2bb01041c2515b8db245662f19078a2af16e439c51558b7219428a9c367092922ee0a088baa2a31d5c38c874b0cb6178431c86c6a29f19e421e514d8a561b647d585f58bea12528a5cfe3033145262f9886d0ab1451e422885a8f471e8c45350a98a7642a28a2c1390045450e37a91418e821d6289fc4c11fb144f61b48ecca27701b41d951398bc21ce289bc2bd01ed44d62df8386a14f429c24a509d87ce10e266dc4df0db214cc24c8cdb0be612d484e51338a7615aa1d1c6f909be121c36c85331f5e22d445b88610be60e8c24a51318a2210b2897c13901ed44b63cd8864874f0e9c430512b8b6a0e1a454c1e1061107960f288a887630ec438c51218bc60ee288ec87b223a44841b386d3094d44a60f0824aa24f1e343dd51258db23eba88fc15320d2447a891c7fb0ab90ec625883b0a243178c390511f90de157288ed0ed10f6178c1d884b10e3d446e1f2842aa217143c3a8506f8676418e0f08300a0a718441ed50418b6a0e0a7dac39307ad3e7e18a8f9e9a731b4c3a54d09807a010425048cb8282231603184d4918714dc2b448bb8276008a45cc15510811f263bd87c89157151488547cd89fe1f323d9c44f0f6522962a190629137150c82948998aa23ed22fbc77b0bed224e2a1906e9123169c820488d8c5219420fec1fd1a110ad60dd82b490eb081469c419d8a9206720ebc1b703ad15762a1855c857306ec15c42bb83760aea0edc1b703b5077e0db81de849f06e4127436d86ba0db21b7c35d06dd0dc61ae8370885b15142164499890e126224ac4870929156e2a1855a8eb3151c3ac41998a9206620cfc549033d1d6e2a3875a8eaf151c3ab475f8a8e1d7a219c545086510c62a2843088571514215442f8a8a10ba41ac87510691ede43a87b6907f21d441f4863918a218a440c8c5115520a646288288f7b23143de47df918a1f7a43fc8c51121211645288448f6b22943da47f5914a1fd225bc8bb096d21ee45d88b89087232c42147ff91961ffa40bc817113521a640b888c9063205c418439190d20e423d6c8690f59205644c88148f7f22643df48679186219a3c6c8c30f1921e646188928af721fc2bd486790f215ea432c8810af5218e43d857a896f219425b483590ce12da419c863096d0e4641a83908f3f20cc1c840098f3e00223cbc797001144662e581dd836e07722aac5430aa9445e097819b8a92066a2abc5430aad416e277853d20b544560bb81ab0266068a3aec5470eb93ebe37c8fae9f5b15247d650af836242ba815c32f205515e62448578a02b00dc80a5047865a411a7ecc5511fb13f262a68fc887070d841c1438986c20e22368c48d0da102a60e080a881ef123c07b41d3837a074a0f7c1bf03dd15be2a5856e8adb152c2b6456b8a9615aa2b4c54b0ad1129e24484a68943122425044a5891212921f8c36507e10e161b08384870f0d841c3443b8a9a10ea2b8c54b0ae10e761b1839c84a70704129443d8a9a10f221cc54d087110fe2a6843e8883153422047798a9e1de23b8c54f0ee11dd62a787749a0f1e4c68342c583860b127dcc1371f71069e2a881a69f5315447d441a18aa206820d1c551034506962a881a48ee7153c3b947778a9e1dda86bc4f521ad407e382901e815707040554fbd89ea3ef2089c023022604c40b3511389f6182c39c511181f20652827c7470e8a19bc2fb904f0e69443e1a281a98aa206a2049c54f0676024a251c4f10a7e122409084a2a21b0e5426a510b8332144421644a38dd6128a7cfc12909ca150c0a9906b1f3d44261f38420a20f00ec04543b58bd20ed2882c54d0726135287ec7550e821e1c3a7860b0da61ce286bc54b0a7211dc2b5483ba1ae20ea83ac8d1108f21d44234fd590962342439c54b20e920f61c78fcb076620e641c88428f9b1c0419a87c98e6e1cec37285f6893f150c7ea887310de21d445d88bf0f92235a1dac48900f213ac19090fd096a12c40a987cb0f9a229443a883d117e0ed439083670da6127a881c8a5096220f41db48d789d60c8403c85e911ad15662a18558a2030c5c37c871ca1ff0c0c3a750fd891213ac19085e921f61c7c25988bd117e229443a883d0f9a0ed40a6836701f2128287dc4eb064201e42f490f982a609c438f50f7916e1c6285ac327216943d62a48127033543ce8348152a1e303e482e47e98fd20d4a877c81906ad43b645d883aa1d741ac0a650e9a1a2054a870c4ab1f99235e870815291ab235c2a388d50eb1412e2a7904a9837306c25684ab02dd1ece03b87b2a1cf0c5c872c6f90e3d438e2a890e2877715441a483baa1c70d2c0d1483782aa20da7e0c551019e3f0224bc487092d42b62a490aca1c312d438f50df863a0d623d9d0cf01da20ec45d87b2a1bb0e3c1db50db82aa1eba86cc69d1172435e45d88a0a18b1c0439b47d186821bd418e8549024e) (ReplayFast.packedGroup 6 0x10e295bc3cd0b6a01041c44f4389fe046c82f8f4309494ad60d891aa81d31124074514789b6451a959c5b10b721cca958c4e10896155a957c4e10ab940de25484b30aae40dc0cd52ad89ce178c8fe52ab8c0e1ce27a1c703026e1ce40b58edf808216d41e683869b2f3b9474d86931dbd342e08b84a09a0b03043d94d03914621c20ffcd05041607fc10b8d029a0b341410881f91a1534166cb8d049e4b394473481f91d4d3c5600b8019213135962de81d2806300d401c80311ac93c463dc88769e0b11b42b44efb9e0a3c9412c8f109b1f3c4c6c782651e4d18ce05586331de702a42944db584ba38d26cbc2051de5360e6cb8d8304ba096c6da4d839e2a097c6c14d979e863bec1338d96a55314dc276856ca54f174c38752a58a06155a92dc60f24b541ae272846500ea15748359164a4c3012402684a0a48b04bc37c84e306864984891d2450ab1422601490f5033e14340ba817300a612dc083835f224d41ee43d906920f515d627184632246422209ec4ef20b615d436980f902790bb60db81bb05d94a8e3eb88510faa1524060838f096e142421652a189d6054294fc4eb245941ee275907b1f5d43c6287842aa16f0d9c1dc507ba1e2054209ec6f9216d047e09c92991f5205dc0d2811f027a41ea94ec4ef0ae9010e0218047094105fe09c81a7034a04f40bf529ba1321dda94cc53f1f5204e40bb84c1027a06940ca84a10136011c0115297854a3a6233ec7730cfa1dd294ac74b016a47fa949c4e50ab14a467b880df1b9d4a3e0e585ef251b21a43f35125a24a17ba945c4c109a20f7291ad235222d45261318efea25f14ac8a4417d82fa44ba944c71d06061d4a09cc1391f514a1e2918774a28b04f48a2528589ba139c4f74835906a1c7a85ec6d92179497e29c925ea50713d423e8570a50301b41ec527f86d242f685e8494a28f14c41b49146a4ef0e3c93b428584a60a1493ec7470ef149ee3238750a4f31be437a8b28941b138c506527780ea46c293ac5050ab1283626e84eb14190f3e2988498877f0f3c1df84d48bab17542e984d497ff28442728bfea4e7210c20052718dfe49469288556a4df04a40a8526d86d2125a935cfd50cb13e3e32383691f1d49a637a86f91641499e275887b20d21c7c25a8150a4cb01d467f521786d2485a931c4750add4986283850502dd46ee26e86d90a6646ea85bc129216d497e23d856ea4bb13d42b64d4b9a96335406f8ddca4b70e4c23983dea4b311a42ad5257867a04bc92ac8a506a90dee1bd811f0af1494e0488cd2a4a32354435524f864201cc0a6524da0d221bc7d5524b8db21c72924c4fb0c160f5a827c7010ee6413c3bb5247801a02328afd15f0be1434e19090d2a48b425c435524388de10f2883c061220d49061b28528a47f19dc3bb512590d200223fdd1250ff63eaa91ec07701d948ee1b3841ca47314ac2ab52378cea10e291ad0371f5548ce36c9172a4631cec3b987770dd21744830522f89a606a2916c0750bc645e2915d0610ee148a6408880f100a3e9e46d8fa6a44f1bd438e522583c2091a432c865207a0db2911c60906ea0f5a910c073243e0c8445f81d902a507360e6804ea43f0c842f28720a43b184439d40e9818203a290dc0c1033120be1f48541083a106c0c0882e9f3f01cc7cf467f8c1a1cd233dc67f0cf6166290cc39d09a945860609160a28f12548a38404a42f14c47e59147092920ce68a8832906b20d445f51d1a3a2066290ac5bf070543163be90c4a4273f440119211816e0652907d0550ab148361988164a41704d4047520990f61c72903c1e1049148161c98438a40701f409a8166a40314f482f84a10da60d9c1d851ff8a1e10028fec87b21da0ec28fdc8431a2a47e631e919fa33e0fea8fbc3691d6147d625f84d302cd47ce0238384a3e3134c0b451ef89fe183419b873aa293452424c51ed871216ec21051eb835247a606380cb0045479e38b8eb6a3cb11bc1f3914ea3c70e3c8c94fbb88de3eea83cc0770bd241e28f0c77b23bf1c0439d51dd910617b23e4c7010f91476e3808770a3b312f4268816aa2b743b443d915aa3af170c80451d589a605b28e9c13302d94746259842ca38b04548e24113826a044a262c4c50a51473e32e91cd886210bc25985110331472e80081550e8219743ab84b10861472632d8778a2a7454c7e951c78c4e194a8e2c33502c9470e0308246a383133c22051bf8692068a8dec4890a5212840ca8047081645f201ec03d032946ee85e8498a373011c1c351b79faa1d2a888c8430be6101424b80af222146d62a381290dfe20d446f8756a36710ac8488756a363049c060814f235f41a48ba51ad813602ea21dc473087546ae23e853b09ea15aa8d4c177027e469e1a281a2a34b0e3c0609175234743b41db51a1a1da0eca839c3b9076e124c839519f8a1e1d2a8a9c4fb09a2134c1ee91530e71467609f870b06920c128b8c4e90da6129c1b383b922e20eca8cdc52308454666020808ca32f1c2c1a48778a32b049c8c9c0c1115546463698736a31f21443eb518d896a1c728c5c4cf0e75462619288a8a30f0fa42cc5185868a22a28c1c707057e1b428c0c50f0ead45fe2898758a2fb027405d50979fc640047d3d0971f4d230e27688c28cd70fb43358438a2a31bd43a084b7106a236c46688bf22a1426e7f4909b1f5d))) (q (q (ReplayFast.packedGroup 6 0x21d215bc1b70056168c43a8215a076072a109c1c104a6164401142078b82074a0fdc5b703a507ce0fd8c5283af0bcc10a854f0aa2145425d81f3040e0b2416682cb20ba0634632834d05f60b846258c5318aa00d410981cb0fba40140eb805500ae304c9618c3a8427166c2d785ad0b5232d465b8047202d081e1798215031a31942668215031a0adc265854f0aa230cc1a6830704fe31d462e8c5904aa09646298c1f18d907ee62e825518b107ce17982b7042a132c25d818d0426307416482cd0e6e1ce497481fb03e60bec1038c96983b0adc10a818d05e63194619829b18b914762db804503a50bce15b82150996133419d8c8706120c140f082cb259e1474179831b031a318a28ec4cd097606340b442b78a96154428a84bb061a0b4c16a905d056e321c19292cf0536147452784c9149914762a7854b06822dd45b684c9a19a3eaa179c54f05e60d044eb42f38aa2264a15bc2b7042a063463242b785a208542a7854b0aa20d3419484c9056e0bcc3c28c851926095465142f38aa2153c1a682f30652132417082d505a60b1c13c827b194e313c6528cbd191a311c65d80f30d96015c2e682b91fea077a264c2d10992321465c826304ba328c1368c928993153c2a58784842b085461184c9183a1474620826104ca30f46228c47183f0b6c60f451d983a132461182150996133428e8c25195e4bd460f8c2b069e327c1338c7d05924bca615cc9504ca32b260fc4cb0a9e152c25d8c1e984b132c2a7854b0976325c1308265190232c465982db183f1e143c386af0e7130762648c23042a307c6158c29069e30bc28ecc1d05924b5a264c2150992132c26684bb0a3a307c13c8275185a31fc643451d8a3a308c2a6854b099a154425d8c2503664b7413c827504de05ac63f805d190e0344648800d04b6097c6408cb104663592612cc23042a132c2668c251886311c6438d0d25d130966128c9b1879308e10a8c2305a230c46218c3d183e321c6218325259e0a6c12d8c41187e09ac63f4c3198460b446188325064e30d4967829b18fe0a0413a8c76986b152c2a881b318c930c61688c230992132c26684bb190e30b4640825b04c232441378c9698470b4410a8c1d184609e461e4c23842a30746118c1f184b096c1368c3e9847085413c8c1c98431b2c15d4c1d983a308461e8c7d04ae0a0c63c4c2184c2096c6208283191d307660f8c29184609541418c24842b153c2a58215183a1e143c383290992132c2a784cd0aa212ec1a68c87185a0b446408261192e1adc1338cb0983b30e410a851d1842328c6188c1d004e30d416882d3058e0b546428c4f194a32f436580f30b5a4b0417082f3057232343e781f70fba072a960c54f0aa20d3261accb318720b446428c8718fe096c1358c929863152c2a892d09843085461c82d104c2321210ac4cb0a9e13342a88c31042a30846518c39258209846428c3506994b066518c3904ae324a610c2151862326c1368c211871326e1648c3298ef30a463e825b191d30d616492d8842b30c461a8c771936132c2a7854b09761e1439c82db042a4b0264dc4cb0a9e152c2a884bb0f0a1ce416d92c7069931de63b854f0a961e14306878698ef147461885510a9e30d464d818b186e0d342a587850e5231dc0f992c0986f16dc61b4c9b899a12ec64d818b02d5326e2a58551036530de11d803f03a508be11792ec986b30c497482cd1867132c2a784cd0aa24b4a618cc9b185e30ac1a78c29187230ac2a7854b0f0a1e1c96f8ca725d21c4434386ab0d7a30c461a82db186e30cc61185c70c4210a42d1820f0bda199443c888299374bbc64d8cb3195f328c1a78cae99374bbc97892f50996153c2a584bb0f0a1e1c39c86bb0c1a4b3c15380d719354bd626584cd059a4bce1828c86a5e34bbc64b92f105b6098464052f18996153c2a584bb0f0a1e1c39c86af04ca32c2977c4cb099a4bbc65392e9059a0b6c1828c871962099c64052ef9966132c2668c8718fe0c1413582c91843321412d8c928ca7161c329451d9842147428a819505b20b4c16e8c5318ea4ba41308c5ca5d3132c2a7854b09761e143c386bd0e714b7e2a7854b0d821e1a653c54f0a961adc3c34c178bb207ba103cca7040e3202109c54b0a9e4ba20fdc1f10a9e15441a68c97194e07ec1098c1683db162c0f680229917175c0f74c8980c201741484c878a9e154496f8c8725aa2cea643d2df15d531fe26584cd06160b1c1844c7785f60bcc16f41f383e6325463e81f5190d07ce0f98c77040e32220f9c1fb03e631fa60bcc8b182e4bb62eb92eb80c207ba974c78518e943e609390f8a5cf10a47db52e5a0764b22971c5ad0d961b7296fc55125be4b861a0833f14694b7e2a78afd0a9e154419e8a56a5bb152c2a892db822a06ca96cc27f060d4b3e2a78551259d4b5e265854f099a15441a68287060d4b561a18a44a5a70d34139830683bb01540ee52c38a9a154496152d182c206ca964c05725914b3e5508a23259b0d0455952cb80ae076a964c5cd03b54b1e1929224a58b172c0ed52c3813632727a1c3290dd63d0a91cc4d924714b062a685511446030455352bf83b64af62f78cab90d21fca64ec05d01a1085610a8cab192a082c63f4c8389f215b210ac215193a083c63e4215840e085464152bb8b7a195a95cc38f089610b2338c6710732) (ReplayFast.packedGroup 6 0x1012895c3c522554cae221921ea65307a418553278d3a228c3e5532589ba42c2564c07500e62b22991c4bf09820c12990c6cd0e914c7e060842ca63b01740454c7f8e8231fa98dca1506d227da98cd3151d6d4c5e2bf858f0ddd4c5671a814b19f54c4e09d870b1176008c0f48308a60f16fc0239008a5ff4c1c97f53118a6a101483a874aa61f1d045bd530d8a7e0b5c96f530b8e161dda984c6551dd131fe63f9142897712ec294409f8a9e02ac04f85290e8e094a983c5810b1e193a982c70b0ef21d1c85381e1000e0a3a5e4c4dd09ce2f228dfd1bf0e394c0e04f80baa60314fc96fcfef25bd4bfe2dc86ee9f4f1f547d3466d8cda1c6297ec53f0a51173e68a927a879f2d0c2f48aaa86d717a429883691f9d0336064843f019a008a1afc53f094d016e24383cf092a2184079836b00b6173c07f87bd06bd470e8e1824ca5f701d457652f990f6489a382c705247d470e8e1808c827705e409d52ef8db24bba97bc647016a10028d6c03b23594bd60ca809b1e514bbe3a092eea4fb13f483b45f580c2023a22bc45706d217d42ab51c7a38e49f432752f38c8e1d32978c1eb0b314bbe323874aa5db07ac83052e98db2117c94a52e18db24a5668a88430a6a191c94a52df9ffa129a96ec4f31bbd3f862f083de9fab13ac0a9871f00da17841254f7d9146207a699c6d91fa9225619e8afc8feb4b8452b47eda17e1d32333c4f508e234ca31dc7ed033d087675785671ef9086e1a088d5095a3f820dbcab108c2049c27580730bca488465a90f90f8a1f2c25886f70de63f8c0aa87f51146465410d821d0d3a1a6c0db85ad0c7a18ec333895710c6225296cc3e5018206648c7842ca5af1b4c36c8cb715514b5686c871ea4e749cc7bc52d39eb63a3a968d0bf06b548c67f1900124614b0619e8127063e32cc7d788b511823f8c41192c0a59f049c18f834111aa450c46d88df20d2201420c80d9033d4b0e1a087ef0a263f32408c127063e204440681d9100a206420c92c1833e03641ac52858a6a049c45a88b7117e3f8c4218d1503b21d2c20c851323fe034c0cc52739d32159c7b6521fa43e3ada8ffc50523fd235637a834106b242b440c851311a949261f280c1033203ac28392730f6148c61a08f5fa2d6144c87a4f5b9eb6159c7af521f9f16159c7c0514d9fc640040ce851322d5263e29d84ed131d3efe275831f0e3d229e3208fbf1f860f8c32d8401114e453287cc4eb21f147c623080b50c82101434e88a7908e229a8edc719237f0c0c3a551b7838242a404f8022a2f317e43019060a2e719dc1a38294a2cf1be437a8b0a9def045477b516586c6122c26a514d8c821a627e7c4dd1f9d194e0e485b10ca53dd68a68f750d623de28a6c6bb0d6a3dca7a9cc4509e644d46ef41138982044a79fc4b9098e059a77dcefb1e7e098c12a8f529e7f3ddc12e8f3ea20f36c42498d62a1e315fc2c38618a1cb04c407b50d38972131c0b450c5897e47c20f6c1ed03dd01ae09a806aa14f14642938194a13f070c0df830690bb12f442e503b80ba00ec0475027822a311429f84f31bbe16fc1c38d0920330b540b2501782f60454198909f02c93fde1538a988db705e40e182c50b2a3f4236ac56d0ad611f43c1457b8db61b5415d8fff0af51c6e38d84ab0e413f5629884dd0bc60da47e7d0a70e41307e26e8c1e91530d1c3858137065622a2794c0bb032903260648fc89e0b04d403f81669def02249064ddf822e3fb26b2c115066205a2687c6f506823392686c2a306a5342e27a84710ad532f63698cb78a7632da65dcfd5092932e625e856a996f13b4090905c8d0b0a841a942858b1a06fc0e085930d0a0a3a052c0a5050932d627590d2996713ac8b94cb189d6487a657c4eb22f11f363bd87cc995b070480c41ed837e07b2653c33f25a92ffe5068bfe994b13648a64ca389d643923cfc4eb22c90d7e1af879e87230d7c1c849838a9e260a24ec5bf0939327e3a08ff6993708a48834c978a723c1264ac4eb2509324e2a09166992304fc8df48918066224260ec4ed183919ce0d88672991f1974878875a98371d041a08c1a991b155423188710eeb228c34e47058e121c1483090430ee9321e24490268857112c1c7842a91931bd44648658983306ac60c48b991720fea642c3610a7e263e09084a09307122c1b184ff0e0213524c0c981130619044c749818c8e18fc4c04c81822a40aa63fc8d918fb34543a54c458a7e311263cc4ed0a6e415a63bc361188930fe3a48528930b136c2738984983f1b6460f42098bc620ea0ffc23303a507f60ff8c3f03fa3bdc1048d0e98cb0d841b184fd07b9318e9458fce98ab1d64627c4b50335311e2a7848b06c630c63858c30988b13cc6854c439b4a36ec12c8d9898830d941b19236987f07fc68f8f0d03ee3ca261ec36106c6492261dc2350a3930e629f84a0986b13c42504c3389fe122c1b18703186304dc26a4c2f8182377a616c13f061130ae18f92a09077113486e883b0d3930963bd91da9847471c32786290ee1307e29991b7093111ce2398fb4983b14dc250449d893a0e222e8c5d10c5e1662609c4f70efa1c0491890c48ea70a9443a474d8e9a14143a948758c7e1a62339c53b190519b62f092c68a2b1414289906c899b19cc336859889972b0455d86d915850bee0608b2e840f011410342f3836e)) (q (ReplayFast.packedGroup 6 0x229c57b51038e160d1c3bc47cb91b60c7c09384eb07e6440c3e58b41168a1b6431e922125822a8c8ed9105864a195490f47cb8a6a0c7c03a84190f8e1f2c2f988a3220a1b645b3863d055a45ce2f1869ca20b13ac9c090a116cd440e230845b1689236e29a81270a764e0c3bf856310be236c36c8b4116b243d603a80c1071e46bc20c48db90be4b0446d8aed1a671c2c1a3923e91b7049c275807508321f143e38fe302aa17cc8f190a116b1217e22d8449167d03361da88db063e14ec3888b6d0db203343c18b7b0c7a34cc5a584f5220615a2066c6d9063e03348df44738f6a03b2066c31f19b603e436c895f12ba14d409384eb08ea217c5a584f507264b0457e86790276033487a847307b2178403682718e4209c420c50f586ce01047e785e10ccd217e36c8535024e13ac1b4849510be1e9449dc0750831236e46d84cd0db224ea266c31f09d61bd41a090f4876b0c7c09384eb0a760fcc2448cb7131e13b409086d30dda1b9c1b08367076a4b04266837b270644148b9863d08c2488463e8aa715e20c941a3870b238e487a8b9c48909da32dc369898f06c20d9c09086ed0dce13341bd91050a764e0c89bc31f22e62d72882d2c1063e14d409391370c7a1184942871b0bc2199c036841923f61f1a266c6d325820c7c093836107e644d47fe91b9001600340078041099a476c3409104a3b72bb49c08af6a20b0c7c09384eb220a18f49c0846124424a14551871b03c20c942f08248a20b1c2c5a2807508b60d1c00187770ef2159c85344cd8a76065c3bf856301a2133457892fb01823382266d0430efe4de21daccb70da613b44c7831f024e14ec1f98711259e4b0457e83b5220a0fcc29d8127063e32dc4c784ed259e1b4c9608afd076a0dec090813b12ba0d8437386ed08fa133406691bf96c645ce224864718f903361c980cc876b1b4c89a8ffd00822d2c1da938115662dec157824583c20c94122514b8efe48fa89bc53b270625241f78af6a20b1e0c5bd88c30c7a440e230847118fa2d8a0ccc513033103a60748b38a1f3210c665c461016a190420047d3817a196c7e140e9824e14ec66580e921f24e0c5988b3522062cbc230863d016a4b8415287d32491440e665853b01d243e45989383166a229e2308535016a4b8415288a70f6202f407550f98a6a049c275853b16622cac36c807508b60da424a913710aa178c7f18155166a478c2b18b2e997743e488187ca8ac71dfc33a847524c6158c2b44c1f83c20abc8b940e999764dd40938b3b0dea2cc436c848709ea14d427585490c8e452c60f92ef016a46fc8ed83670296231c46885e110c21edc1c680e907ae11c45974cbb8a6a13ac5988b3b16561b6497783691975332e65b898f0dda441418c8ccaa6fb18f43a54ccb86ce0d8436984ed091214ec8a5892515d602d4665837b27060fbc59a8b2f08c20a94060929526231ec4075514b8c8e14d4093871126ea1d2c05a88c711a24c447f188470886116c22484030ad214441f18783033202f4595843b165d44164c78cb70dda44141b086d309d614ec32380b519964e0c59a8461252a31f445b8b2f22961c72665c4ed07e644d48dc8b2b1a1201d422d8ccb19a6159c6605105996e1b4c323937c983f4dd43238c1f16610fbe385853b0a9644141c98471028222ec2b48fd107de14a43b18438a7071dfc84952d986ce1b4c63c514b8a7613b4238856907260dec49284890a961bc437c8fdd15d6050445d8fd107de48143b1852898fb14d409384eb018231f425891bf0e3a144c8a588b498fb03041f2853525b210b42898c7d10994e0627580750bc6054c138871aa6ff183c363537da6ea14d427591bf0dea2cea9bdcb31166a34cc59553798e160d1c3bb537781b606629bac74116754dce0f3830680b301640b9817522f31e5c3df80fe98571be4189871c8c2716c430945cf8b9e273a407c31f10f641a44078ca31f5e30ac20c82eb05de1b2c0799178a6e30d0419e8b20a2f30aec7fa82f28b9f45e4599831f26ae173a9b7c12126c545e68bc8b33063e173a8bccb3322f22dca9b6c82326d70a6c1ad51798a6a0cec18f81270e224d644a289430e16191c85c873f0ea2234446981d9104610641ad806d05320a6c1518aab16de0c940f0917904954da636c92c0a6cf1b643a747f18a6a1fc22e7c12706aa1fbc5b9881b0a0e173a9b2c81b0a2641929b0c0f902424d845b947f186aa1fc43f753638dda3fb29b0ccdb16c942e63b990b90ef11fc640d85cf8a26173a3cdc79b0fe1236e18f812709d6152437a83410e821d647af88db11be22d43e288050e3a10640a886d921113d7e7f190011ebd4d7e81e836ea6bb1b4c7f7535b90a2216a9accb3306822dd29abc33d15e94c16157867726094d5620b81eea6a7162c2ca870f22c930fe2ca859106ca30fa9a8c5830b16184a9a7c5850b1a06fc0de8613048d4d3628783fca69708cc10349af80ee26ba8f8c5e306d20a948f85349809a475a9a3c38507063ff402085b504994d161b489cca68701d4551534180ea340299fc073267b0244680533b8c821a721cdc39b004548a6914834305d543d638e88b51fc640048bf90f4a6730f4c30d53378afe16043a45335a3860204126533382423fba998cf1704c236ea997c4ed20ce44d460e532d878e34241c344058c5a094a1ffc3ff0a06) (q (ReplayFast.packedGroup 6 0x250c4a28aab16ca18ec7f1880d01120dec08b8b5b033e0bbc17583930d06032405e81d5056601aa02dc12f0df2152426e85310e3a22d445b8fe3101a17cc02d819e80d701ac8728022836f0cac0598b33033206dc42ac6d325ba2fda0dbc2a726ae0d6440e887b10323f8c0db871b15ea17940978b6f033e02f40608ef116b50cae0cc8b3306560c7442a432b83320cac36992dd16ca2a641954855822a49b4555432b96661fb45b941b7854e0d64195881d095a12a40db432b854e0d6450a881d096a12c40dbc87b0c761c6c2f286770d062fd2059cb7501662ccc58e8b33181202ce195819907e604dc059830d10aa2d9405983f303320cac09b830d10aa2a640db4855822e4c420dbd35906562f245a18b6508b61bd42988369092a215442d8ff71fc640048a68fdf01a61d641d985130966066a059c32b033206dc36992dd064e2d0c5b28b3301660cac58a81990da64b741f9836905422aac5b782af268e3d6258acddf168506de37a935906562ccc0cc83f3162a2d0c15384e715561c7497788b716ca17cc0db484f89ce213a7fbc85510b64004422934d0eb1377e15385e90435302615088d5025e2bd2195c19909fa0cac3698ddf17ef2d9454cc6d916e50cae9ac8b3303320cac58e8a9916e92c761898af4953313f454c8b15095a12a415682a70c762dbc5558b5b0112496a195cb7526b22ccc0cc832b063a045493692d715bd0cae58a8299055a0a9c5b7832b15552c5637a88d5095a285254cd37124d213f454c8b1d0e3a022492d8b1496431c34886463b81820f9431d432b81120cac3079128963b4dc4934871d142a21ec1568b1d1f4e302258ac8b51fc62c545908bf7025e03040cf4b1590f622d47d3914d01822c5254ccff7063a0c4c54c4ff7a6e249a438e8a1510f60a9c7fb8fa715c14c9e32092d58df20aac2f2831725a9016e17782eb0182016a643c115190e3112988c53f09e63d4c684816aa16f22f46228fdf216d4bbe29f84f3022e3d4c6849288990f153c09b870b064e321c1de8fd2a5c316ec1c143b189ce0ec2944c137065605aa942c6f9251149ee0368164a4130d0437a92c306aa12b4904881ca4db04dc044832b1fa545e61a68ec6a20b345487cc53524f5173e09b832702d506660cc85ce909f0a8450a43fd8a1e332a059c2ad0bc6086a058c53109ba121c22483e50a920e3c1b48811109a213c42185f3096e0ff4936812b025a02cc05891789f970a9434e47d38dea40048a687d30eb932be23080b51f96332a63fc51121f122e627a84710ad121264118848833303340cc89d48c77067c8c7910488071c2c1a3914a8763125442d85f31fbe22dc1d84199819a06649428199195e033420189cd0c76272a453c5e50e35100e2018199117203344e688a713a12856545871c8807066465788b9019a14ec9c18c7f08062854505863b8182112405a82a125c24c42201c40325b2280a0ccccbd0331100e06083e506824b3c46e88df10a2201488284b3033d066631d80cd0806263c1b38535139627441f280c1089218f41fd8841108a3f8c0aa88cf220a1d2c2598198a33f0ab41ad44038c7622e465780cd0a764e0c4e589d707ca0d04201463b997a22e423888c30e2213d4642837b091232bc0668c7f0f0632dc09093630dce13d447189d107de19ec15689b71f860c4c19e812f017a18ea63fccaf0a6a31fc29d8563019a275a63fc64718fd22e665780cd1172467c4e352d98db24b5e29a8d0ea33f467c96b845b0a6a1b6450183e51022213442192f6a5af325429a89cd13960da4408935b0929467e8cf928524c62742967c3412285467e29d8563233e4a1636c89cca3f7034c1d9519f88b6191c64a853518fe285498d849510b6216442288cd233d22e606691fb138e0334323853508b6263c1b389cb07ca22e440851fb819a271c65791fb197a498e156845b0c7a178c924c69d113e34543a651fb819a274465e853b0ac647ea63fc34118fd47ee29a8d0f13ad476e46991c7904645861508356a26f03040755105889210b2201d14311b2210c29a80b50c8e31fc96c8402995f03344e2481188b60f948b043a3874648ca3f6c2a10fd91f56276906687234b0418f812709d6152437c833d101e1f2c40887d505de0bac7d6819f00ae1b2c28681730182036415d8419195e20243e285cb072221823f6c6470fda0d6a817c363205d436622d80eea1430a840774f8d8c721d327c1ceb91f06159c7c64fcb81d61ee44244c7d8f5e03b246dc4eb245a2c12021c4ed00864cba42fc0b51ba113360c68dd0876b1bd496141b78a624282074c53123e1033629d83f301d20c7c06683b50eaa13345bc82ad08c206dc3e58afb0c8244123e5c31f024e471a333c36916d5133609393830ac62d2442f90f516c10ed606680e9063e049c2758b810dea0d0446a8f5f099a22d43e288410da61c7c20c92a1196e17840368b6b0a62124c06f807501ca3f2c5a4866716c10336074831f024e0fcc1da80cd11b61f2c63e86d916ce1184156863d21b24b5c88291daa1b332d42f2932698fb0c7c1f991370c7a118486c92c118fa2bc48828aa6a1b30aa42f290d9196146e67698eb3064a186a3e5c8db063e049c3e5847123721b645b38683055a4814291910323b72bcc8e3c6f9067a203c8dfc81d06b146e623892c10d064814291910315e6) (ReplayFast.packedGroup 6 0x2d2c29986d904e22acc03a92c108322bf43e387a5064a17cc4608eb3092a0ea439049238542432a138c31f00f217a41384391874614e486b871107221e0c2b7844308da275c5a58bc916c50e4686b8923192a44f418f8127231a468436c8f8327020e445764f83a31a468436c8533024e14e486b870b1f0615ac7e784c124422a8c19281e120cd3e0e18f86d9024e4e042218127063e435c9108aa3064a07841a38f83059a0c028d0c31f21ae1c445a085e3245a119c8dc8af2a31b0c7c09390d7168a2d9c03a85330db210643e287c70f4a3f8c0aa85f31182125439083a1075246548d08b5ca27b248c86b89cd0db2274489e918d088611b44e389b717a2272a89ec923139a1b644e890d7227a46328f8c0bd03394636388918d138d44f64e890d7088611b43858533138e238c47289cb0bc60ab4060838f0f661e8c4d3865b064a0d1c88181e1061204948ba8859264a03e485380b7017222ea7e7c31f0e22178c7e78721117e076420c83ab227946e65e491b908da2d628d0c68319714346868835aa31b119c2f1913d9db2162476949238bba44f418f8922a27b17742768539227a0c34189898f024232141bf8411032a05ec4db88e322cf0d1c989513d8bba248e4c78cb70822103c16a82db1ae23adc1338e528fb30dfc68487d887470e8c4918b568747248c89e877f25064aa48b38c950a9227240938aef169a0e8c59e5167a2ce3aec4e48325267e2a9289ec923227a27248c68aef26d22d328c6ccb70da64b04577513d924644f48b3c31f139144f649189c9024e13ac5a89167169a1b6489e516796a213ac65b86d3227b488432a8aa50c7e0c9475b51298c7e1d32886d06510351f66930804e8ee31f640cd45638ac619d423a85170a3210e42678770a1eb1cfc3a850b78d02440a856c1e10e16419e1a38308a0331f3c15a4c0989c60d0437a8127246214544358c0902dd3fde2718bf6916f14e445b4f59882206525e0c373188922de641856b10af11ec3c1416d8db214cc1c784e7116e1c6c186816902da03e4036932510ae0eda45bc53309ce22dc45e85f31fbe4c9486e80f900da059a568c4c30a5120d627385e3071e121c41a4ac7958e2f042f48ad0958f17942f18ac69ea71cfc3a74ebf8c363afa65cc53908da32e484e4ec388da15aa1bec37d18f138b623292ae9bbf46844374d0f867a30ac537835498ff30ac45a88bf1fc641547d68c098a0e1562400c6f10e162bd4271880117ef14bc2ac4bf58cee440a3d1c69b0f4610c25e8c0c109ce1be419e812f2546067a5e4c12721e92c5657788a915492c1e86588c095331dfc92f4a1588aa119c4f64957895a46324a9c2a310e9249e32380b523fe43e2491c55305dd216e29a87510a1e0fea42ac8a3119d213e19d90b88fe30aa41ad479186764c1236ac6f9067a203a2bdc313063e270a1b5c33b06b10666271806b8626495a02dc19900d60dac02d43cfa55a23321b5c4f9022e06c41f98c450a7615ac833832b8b7e4cb480c405b80b62cc4177c19900d613e429d81b10ad60fcc08a82ef188a419c81383c720310bbe0cc806b215e016c579831300b601ac0cc90af15e604bc19e805b0fe22daa159c33d15ed02c66228f53022e01040b2405b833201ac27c853b036215ac33981450e220acc02d90af05de1e0c8b38475124e2cac597892301610c5e1a18aea80b70c5c159806b033242bc0cb81b10a760d3427c856b0ce61c4402d87830a621aec18983411d7e1c5c6878afa80b70c5c159806b033242bc0cb81b10a760d3408a84f90ad619cc38887830886051435d86c10d521ad4195812f06821bd402d8e2d1d7e3b0c76092290db2255c4a985c70c4203cc2bd432b868208747488331054e4b6454f4317856601ac0cc90af036214ec0cb834d09f215ac33987110f0622543608afd028a016c3c88e910db20cc41538ae885df066403581b10a760acc27c87110da906de1b481b6856701ac0cc86730efe14c426e84f90a7606c42b5844305de0acc18b86d9176e2c2419591f1171d0cae77b932715850c5e15982ef00d60664339877f09f214ec0d8856b08860dac195884f0fda2bac18b8b2b03620f3a427cb07062e2afc77b80b50c8e451c5c5432b976e2c243f6831706562e3a3f6c53106d2178c1d8436b85660bbc03581990ce61dfc27c853b036215ac221836b166a18f426e849115d64dec96a83cf9dee2a821b5c2ef16710cae77b8ac285df01ac0cc86730efe06c4177830d063a0c4c857836b0db20454195816486d7066403582ef063a42bc189830d0ce61dfc0d8811502ca0cac0cc806b03622a5457b8ef724c62bb2195c49107e62c8c54f8ef7010619541c28b110c8244f2177c06b033219cc3bf853105660bbc36c8afb16f20cf409782ad06b242b463f881a85df0acc0cc814500b61fb457d42b380d642bc0cc40b3954617945a2406b8166066403586d325ba2d92059ca9900d701ac59980b30df20c4c19e884f0fda2f4202dc33d06261be426e853124fe016a059caf503320acc0598b3305d70c7417542b3856602cc0cc82eb91522aaa159c06b033207c45a183cf08b6139c1b580770e4242dc5b2406b80d62ccc1958b1c836f1374298849480d7066442a806b05422cca035c199028a2ccc1cf832b26ae06dc57a805b025e1be40598a1506b242b4254881902e2))))) (q (q (q (ReplayFast.packedGroup 6 0xa843e54801816602c45c080b1215e20044ea80cd16aa435c5a4870b0e220d1c8a58eaf16f20c942f18ebe90030cec38580b113aa049c066914b16aa2de486b8b490546200440e835a900341a449d40b381622dcc05980b10f23066457d416d867a2bea059c0b1016605b45c043a388ca0eca0b6c0b102da0c74175432b9fca03b2175c8a9156105b60588711064e04dc385909f216a045483b84fd10022d245b589590e16213c853832b16aa47cc8fb40b381622e0405882eb016605b407c84e3016227545b5924d21a90e4614d8ab085d70484059c0b1016605b618f89d48167138c058871113aa02cc09383251d761e2c3c8925481672754558812724aa25544ac870b109e0cac5aa8fa126da21da058c39105d602c4059816d00b32c740a283a316ca016457a43a395ea0bbc62292dd169e0dcc3698b4309ce343a175c0b1016605b4388832705d61e1475d831d15c226244c38327022a016c09d816517c6020c03e880e85d702cc08a80b3016205b417583a2901f008c7e88824874702cc19381370e16427c058816d0e223aec3c582ef128a0e8c5a74801868e3aba058c0b3101e066457e811509c62fdc43b87b90a5e05b40588801061a0c741898165152a247c48d8af300da0224041807d0db22bb47e8845708ca2bbc2a08195015e4282400c16d0162138c5fb8877104621b468a852f02da1c440cc835515e60cec36c8f53100242e2058c4f311820c3418e831302ca05a454a891f123602240988135010614fc90980b0918313cc2718bf710ee208c4368d150a5e06641aa891f12360cec96e93630da61b9c3408f5310021de2407c0b3064e42d429784e302da1c44407878512ba257c5b68ebb022a41dc09d86d9063a059427e8ab3010601f45a58fd10046115c5ab88258a824842407c825063a138c5fb886d1a2a14bc0b68711101e1b647a988bb8e160d1c85c480fa16a203a412c4e317ee21dc4118327216a0d541ad833b21820b3475c86d90536203e4548aa885db117c49340b3816605b440789cf02da4d5c18f8af506aa0bb440e480f8f6606644db480d8f0a45e23d9c4e317ee1c8618f86d5924621da24fc2a106b50bb609386d4816702cc0b6871105da0c7c275849f17ee21dc41187210f0a3aec192936b15651c86275831f17ee21bc83490d501f221dc41181970e422fd428f83470cee075c8538cad016e0d6c14c828f052606fc0f483a301a211bc6204721863e13ac5fb886f20d2435407c8bf50e7e0d1c43b882310da3454297930506b61d44323829b1549127e18f816d05de250c4a28b75169e4d841d1cbf506570d1c385813b214e02dc05c93131176008c163932885db02cc0b689cf09c614bc5fb886d13ae0bb468a86d91ea62fd2176c877104627340908347260a269c09ec31d26d502ce0b687110f160cac059849f063e3aec09e86d905aa3bba09ec16d07460c7c27581270a9204f45fb886b10de3f8c40690692542106407c85410e421be419e82ed21111c86579929d0f662bb209ec4eb063e2d9457a813d245a2d0a1d1c4eb024e2bdc1d18b6e893f203c02c89b681671c440b6878b01661b64777872101661b6426e816d13a2273c5fb886d1a2a44a2059c32b0e2205b43c588c1063e049c2758ebb064a127c2a0882517ee21bc83492a101f202cc65a8aa881671c4494e87b30c3602cc77148258e222d9455581210bca4a74412449f96ce2dbc5568121253a14bc24f8b4491830cac0b6880f93a2273c4e68121253a271c3f7c5e30a5e18fc1518c8c87471be419e83a317ed1ece231911c8e430c7c16a8eba8e3703e4933432b8e2205b43c5832b09221b6477792ff1dd2191c2bac63f16a10cae0b6871b06562d444e4831f09d62bbc5a68b4f02421be463f85750da63fbc59e432b8e2205b43c5832b0a922d9c02d812109c62fdc71c886b10de3f8c83489d1063e049c0a98af7128e1be419e90888e371c440b6878b0e422d444e4831f09d63aec5a783250a5e2fdc552886f093e179443d8b3d0e361b4c9998b4c8e431c440b6878b0e420cac5b347218e2205b43c5832b0a6a016c09084e317ee21bc43d906913a20c7c09384191d760c949868aad1cc6127c1088b4526ba1c6a1d1c80f10dd0cae31e930884e31c5c3a6416d8aa609c40a284f906564b3c46c85f302da1f1c3908533264a016407c83a315351c8627c91330aa611f402d902716990cae13881450aa605b41958059215e2a6c54c8afc865705b413884f9226611ec195416d84e213e40a285530e42137402c90af15362bdc86b8539022a2bb42b585e308ce11b41568af1071e03040b687b3024a2a548ba833124f6456a390c32b04e213e429c856b08da110c86b90af0e422d045ac8bd115e51c86195827109f214e42b5846d21ae42bc08d8c77183a0dfc208840f0e420c4c19e812f032a05c43f7472189f2246c85492030e410cae13884f92266154c460827109f214dc08d8c1d0656417254dc2ef15dd23061778b4c91630ab41ab47c78a7211ec2b540598db214cc26e84870a921be4189833d025e30ac85e91bb116a0d7401b8fe3101a21847d6819f05da01623d2c7bb01fd1c861588721054618fc74c472195362c5c586829b1a090e8e19388b084e309c41c8d2cf11c2208c1a0916084e30e8c86b839108f6497c2ee877f192a275c18f812716da) (ReplayFast.packedGroup 6 0x11942348b8a9f1b108c20f83e709050aae39f88ba84e3138c13891b905562ce238cd0ed10f613cc90042ab84e24404297886f21da21ec13880bf2086138c2a98b3508ca0bec83c8aa1055622a459d42ab90d6400438887550dea1d043ab87850cb60aaa17dc6d30db24b7459842ab90de43b443d886d1a2a41e438c874b1542178431c82af0d8909c6821811509c609c45fb8fab171e4a745d5427184e221c445188770f72410c05f90b1064e04dc08a8541165611a49368fd3154201b415580ed223a0bea138c0bf20862ce44368f8d21622cc459a8b2b08f209c2858c327026e045409d80b7017224a44928b2b1fa601fc0114f8d822a4a745954ca587ce10f2138cd150db232941b38f8d083d02fe1388199017d343618984e3025e0cf44528d0c817f09c405f84e320862cd485884690ab942c659a90b10df204bc271854910d621bc43d8fcf15422cc4243886116723ec61c684e30db2329438c83670742178459584fd1f614406152852f0c7e408a858c11509c64a748588bf71a1e2e3a858d2dd0da6045494e86f910de21ec38c85e31655410e2a9819703652c5e18f89b6916722cc3a8491d8f7e20b2389c52b092909c627180bf15d62bdc234855d10e2228c43b882310da3454150835b15f618fc138869c8b9318fc3a8434f88d2114c58b417588a644da096c3e708de108205fc0bf0df22bec09686f90dea2bf42718bf710ee208c24f87130cee44ea096c6f915d502fe27180bf167201ae0358afa825715042449035188902fe0cb8553036646ec34383f309c615242978bf710d621b443788771fc617cc43d87b92202066448e891920862bcc8588ca50db200dc38e8719063a16842e4812d025603fc3dd87c30f1a20c40ba80bf06da06741d483ad069e03b2821c19909c62fdc4359001259e2bf448f891b022a13cc96e93630da61b9c821913b89c62fdc4359001259e2bf443b882305422b941ab873f231a0cec5788779099e415a880c4e317ee21bc876887b10d605547f181150d0e0fcc2a48aeb025e49148808b3b1662311496e929d06ce1b4c595871d08ca0c348f18b2f20ae0e3489d91d88b93138c5fb886f10f621b42f9886b0db217228e7c06d02d546ee2a98197028a06ca8dcc4650ab90f5e30783d6a3430f9c921466d83c219b4180510189c62fdc437887b10da17cc43586d92201463622980c122f305547f185130a1e47428b6c6d915c9440688085c98b921c62833cfab0aba419c603466d8da60b3c336511f88ca01d488f47d98182473a24bc0b90fb106262a080f9031248ec24b45c98a5e138c24390b1194a218401b85a10b920e842f7836d22d320a44425159818247328a5c2a5267504ee087813aa27b332c5aa512980ea456288ec3e708d6432c210865b22d93f2e31f8fcaa1cf196c3a950d58d06432e1f3846b2409428638581e1052a0294147508980ea03b2840c7d71fc6214443592a5085941b6229852d0aae21ac7f1815507ca03048e850678a82110c229846517fa2f741f38373253a062420e4bdf88a62f7a82bc3e708de48da6efc44b1bbe4ac2797c523220534f669e8f1f03ee3cba811c5e31919046619881189fcb131c09a90809fab12fc8ea4fcf8bca439a7d6c131021a059a7d3c31920f63e9a7c1c33b0ef13d4e01585a903953cd603683b69ddb40140ed49c186260c7c4e04ee391522bca24ec04b09393afe1338e989a1f118c2ae4d058b860e22621c8170fe51286250913520b93106907882097c74d144e4484f89c6213a5e8d0231f55213e40c8821200241544274bc9838606fc18548958682225258fc341169527ae02d89ea963b1b4c3ea4b0d84f21de2570c05b17312b7e1c7844507652a7e2a9805a953716ec2dc90569533184c2d8893a931316ec32849878c7e3ada49dc5870ca1230631680a8916f324c01148b58c72310c12f82651e692096297906c901f1af43c5480d8d6e19523fcc32521591f4e26e924a8af714d48fc4391a2d242a2177c65b0d2d086e2a081150662059408c807d1fa20654872916881671b6461540b18e2202c4059875504360e444068553054215ec19887d30ff20c4c17747f99d1e3aec15787828af715ec3fc480d872202cc1a087550e22065c40647f991aa1f16093812f13850e461c890af0f891f4e27c88b68f9700ac0e547c581660d0438887550f0a3b1c10d81f103c239dc1508e9f04da09ec13c8e8b1dda37bc04c862525921fac3fc824e87230e4418f80b113a90e4610d832501661d543888ebb0f061f141c882af1d1d1f1638880b30eaa086c192880e8ccf2d243338b5487230a64059821b064a02c40f089d50dea049c91888b50f8a3f5210dc0b107221f2c0588ab1104a0e44059834101620a9c1ac88d50436206409785e9229a2c443e980c116310bbe1778b12904b0e4405980b1104a0c7405880b3072220941a0829b06b2235440c8821095a04bc8009055163e213e93a916a904b2a7c9228ade872302c41c8831d15610e461c880b30eaa02c438888d5024e2754193880f9d7642bc3c2439181620e42400c7d113a91f2e18e8313153d0bae8f6841c816702c4059831305d62bea08cc08302320592175c0b3063e0c740588b8101620bac4ea40b3816620043e584f90aa602c457d853b00b615ac5aa844308ee11b45a48bd116c11f2e0588afb13aa)) (q (ReplayFast.packedGroup 6 0x415493a84ae9247179c64648a790d6156a3f7c63f0ee71d043a8474b80ea2b2a389c6d30cb11a6e3ae84b1191d198682a8bf68af7139418892568a9b3f1413e90ca87fb01cc1fe454988d23e7a1a1c4e5024e0d0c37f91230a2a141c0b7450b898e0c1a278d01b09f643f222ec4f120bd01c603880fd029d0ff618a815287471ce431f8d38873705547f180c1033e0674259913085f7049c0cf42ed8a9a0f9c2378ad1213909c607c8fee83330c7c18e89ac8187030c330912c83030da4890406b80d6154c0cb92da817f19e45fe406b832e154c0d980bf09c61c44035878b03020bb40cc8b550a5a156443888a304e222a4385834715621ddc5bc85e50552196c22f869a84e32de46868afa8333060417687110aa6138c5fb819910da21bc68a887b05f609c445d873f21f109c62718bf710da3454421819904e22bda17dcaef11521dcc5528b51169a1b6438c42ed89c60bb45aa852d0ab221ac436886f10ee400442190ed10460bec5c08b790dea0d048a6845f055a437c3ac8ab10a26143c936903725de1c4a17dc2fb248a343460642fb88be49e4271852d0ab221b44218b2916460d041fe925085db138c2978bf710d621c480088a3259e2d5c1768b7b08d20ab431e869d0bca0e8a176c4e317ee21ac80092cf10da34544218199164a09c622e892683031c442a984e303022cd44368d1504e22ce42978b2d05da18f445d82fb0e7e1d2a176c4e3030221bc43d886d1a2a210c4358b350a9214bc596845d0c7a0bec575874b0af604bc37c8fcf0a160d9c5508861188a3ec4598427189c606044368d1516720bec59693750a5e4df2035c1970aa606cc05f827105da01ac454877307362dac55887ef1f550e6e5fa873f09c62fdc43688771a2a208c87c839a8ee70c9c09b8c8726210e6e170813d162901ae271806b09c62fdc0cc886d0cd62bba176c4e307360bb45aa8b8116d614b422f86f5068249447d585130a1e21ac436886f20da40dc8a6884321da2d8405e86791de21c4e5aa845f0cce2d248fd8fa485db138c5fb886b10da40044218d15259e0bb45ab435986260cf41ac439b89c64b7427986d3073604dc193816b262202243898b8115620c74904471397ee35044368b570cd7210c68a82ec8737138c96e86d318fe2bec57e889522c509c60cb8553036602fc271818110da09c459c8b2d25d22cc2138c4e3030221b468a92dd0da62ce49798b2c83032fdc2ac852d173104ae2459240817f1c4405f812b208619ac19381370736154c3c5827109c61c4c5bc8bf1055a21dc41191610e160cec3bb83090d0609dc14481811c151c4e38880bf0256410c335839b0aa61e2c385827109c62fdc43b8823114e1b64572873f0ee61aa619d9160873702fc138812b032e154c0d989231f5621dc4119161017e09c409581970aa606cc4918fab10ee208c1cd86d9115204f4558439b817e09c409581970aa606cc49184e31f5621b42f9871306ce0cec43b87b91a2a1c2c2a08aa91f760e6c211841f0a461de43548772873702bc05b80b90736343e09b870b064e427c08a893922cd2aa686082bf0e1604dc1938309213e18e4325864d0e9a256497849238cd6229a465d1c710ed229e17084e316d63b8c5fb8aa90fdf21dc18e89228cd704dc3858327213e045409d854f0a82122496e84f3188a2f049b18c7702d60dfc465808f1fa2008c1f58529059a4dcc83043a396f60e8c1569022887721dc41188b08737114c060819b854203aa095c12b208609c405f839b09c6066c21d886f10f604545bd8b810cd61c643f783a28e330c74453419b8682138c37a900317e221ac7f1900122d6144c0cd84b30eba196c8a680bd10de43b408a83271a1e1c640c08b7907ce11042318f3523b1343e38c85e316f12fc67d5855d08d2300238cc341229a02f40c08fc516910e6e095827107361c643358b808e3304ac138839b1702138c21d886d1a2a17cc435854116da1c4c1b38ae50e9a463431c8fbb16c519ae36c8b6c88772fdc7d58c0687472d2c9368ab28737138c37a834120060e8c8dc83410dea0e6a1d1c4e30dea0d0480183a30ab23eac2ae85070a0a2f34229875917e2237c1f390b108750e8e1a084e30dea400c1cdc86b200245343ae80bd0cb646840c0c0c116c104ae05f904304e204ac622836725ba1b4c5e0811709e6138c0c0839b07462fdc6878c0c874713cc08b8bc125ba1b4c6228367030221bc5bd846325590e6e279811717824b743698c4506ce2d2c0c0c4e30dea0d0480181810aba11942348bd48303138c37a8341200604dc435886f1fc6400443d90ed22d61c74289830d033605ac259806d07462d22095d04304e202fc271910102562fdc833412b84e2410c5e092dd017e44045a584890a8204ac0c08b630a9a0f9c23784210c964c840c18528830331141b392dd0da6045c38c412b90de43b4138904317824b746228361017e44045a5837f09c6060405b8411223a2d8c2a6812b02761b9c3a48593073619aa38cc86f21da21ac27984e308960e3c38c83b30bd201b49448ae9231a2b9288ecc4506ce045c279813708960e3c1d98327239d4406622836725ba1b4c08b84f3026e138c1a091012372138c37a886b10de3f8c800887b21da45ac38e8513061a066c0b584b300da0e8a880c4e30dea0d048018bc1169142c640291f0a0f3) (ReplayFast.packedGroup 6 0x419c1fb8eda96433b9c1338e608c3b389412f8e348ae33a7c1308b208a3715c4148851b07a643c430e9181800e46028c6cd5f0f3a35ba2b8c4cf097e456c64185710a2e14e41e986bf088212028adc5d30ed21af48ad451b89a612fc2b8856b0ed2146c0d0834c8b1f134c3b492a7069a163c05481a0a317004c006808ea133070426985b10c5a094c054801f034242641a651819d3e37bc06a8d7ca2cf004c006808aa2b74a9c2c08614a2b30be41175153a63a017488a80d0a2a3058c1ea8090a27703cc08251378d960ae2898c5ad006a072a891c5a303953f3e1728fcea24307d40e5511d8a4e06a2888c31124dd44062da8618a11f13a484750fd827e033c86fc177035142c60b4920b02c9424616a92dca1134b7462285bf022e14fc27981b102ca4cb42ee507b868a44523cec0f309261b2c082879d0dc1419e082891d06e1410e07980fe9fa7007400780ba9fa319746864a29946228b431e8a289e233c440754807900e1f527e7d0050f9e07742bb82b89f6b16742e583af0d2217ba71dc5a105e60db441487ea8967114c82f44ad895a12cc1db414989d212cc0a483b69b1318d41294d618aa205dc0954d0f89c61572686c1552002200a627c4eb063e1c7258ec0f91639303627b853b0ad12f0627f87369643393c5908e5c806300c45e08d61006e36225e0c02f006638ea591c17703492c861328d66962b398471084931cad105e20b92188203449c080446b88d63ed2554c52d08be156a553d31b140122ae232908891271c2c3bc4803886210bc25891808ebf06b48d54433833e067425984b50a22144c21990910ebd12a60d68fa8884b009c2ce83f907470eb41b6439d80e64d0a128c33f2156327a0c4c65d1dc905d627b877d0ad9056e380877b23dd056615690cd24b1055e1a08b2280d3410c034815708a6313c5e08fab16b1055e43b882300d2114c8218d0d162a24dc49c87cd00d2114c83340ad9fc62aa2034d04302ae02b403488cb165d02b60349043165e2c54254870109fe154c2a0833b067a2bc45b088a9026e0cbc2518305061214bc55381e903d6156c153887710e21ee44518115015a05643bd923e815b22a455382a7065e04dc49b89390e0213fc7e9806d010a03b40778fd1017a02bc15f8d0f059a0fac056873904a218142cc4159967e120c03b80ef084a02bc60640699f9e410c0348157a472156c716852f16922f045b54069962a12a419d8157067a1c042a7904309fe150443588772102413c3dc865b0ef61de428f85230a4e056457d895912aa01a45bc41598a822c5482184a902ae1c04435904f10ee1ee419d90810cb61de443684a302b6136429385230a3e1dec2f981551fc603042a784ff0aa614bc0ac8175026e0cbc84f8c47164217ec83086e90e7105d619e891f15ee246c1568115066a17ec076806d22a505663bd833b09fe1504241818902ea04dc0ac885282eb0cf406084ff15da2bdc6a082ad066a0494401415b8a4e148c28f877b067a0cec380854f09fe24fc49e8af316ce01a609b832f06120ab4429841700d205d4830839d015e18141ba915708450566380854f09fe0cbc184816b00c2105c1ce4157a086055c91c8b3117822ce44498b2a82af410c492892901822c54254870109fe1504435886d1fc605541cd918d2102413c2f98d150676196c3bd8779166a2ce428f85230a4e14bc83d8bc1166213642fd815710a60e34455812f15d60cbc1d1415782b605640ab91528bf718142fd9060a0f71c0427f8b2b1a820494097885315d60cbc18481eb03d20e72254d043095241ec91c8b59178238b459f507b90ee208c2549067a06e419a606cb5d167e2fc42f38c0d0d392c8e8008fe31645419e8b08b2ea06f2cbc1a08b62912b2cec32e8b348953225491c8b150952128c5b6834116612256435839b06762c5482184ff112a04dc381832f060a40dc1668736a06f2c54821886b073622541978703067604dc18483050aa61e1c0f0903720f6419a840c1551fc6456281bc86b0736030481b507b89fe182c839c2cd0e7140de43b87b9206e4b34836c2a7247940de43b87b9206e2a82833cb1f1655225644a83171675417e297855aa09f03047f1815507360cec3bb865b239940de03b829d01d92c5681b904300d62d7c060845300d62cdc2a7855316fa14bc58a855b067a21dc57c87b9115204dc38588bb155e147c15380ed00da01dc5a384fd09aa045419391d8a06f01ac5bf8b3716be0d042298fcf873621ac25447f5912a1fd2782c4fd1e093f162a391509f7714c48884fb1863241ea7d2c4e920e53e7e29f91bc9f1b136c8ad4c1b8a5e306a79ac44f25453bc626e92329dc71dec8274e0b89ce47f26a0c44f23c520f6222883c9313262420e48938a5e224a69cc6d32305324e8e0877682230dcc1bd929d09de324c07c8111205e4a040a74d0d88d2114c5ae4c87897a462a63fc5070cb1313e2298465167d12a60608453162a15742838503095206748c7931e981b18e47c64bf5a38e23825f8d2b700820e242df8738964b114c1cd4b23833a067c28984ae962b114c2ad839b10d52b4639c86bb0d5e107a554c81922c12a968b0839b1031254e22980c109c2224c1c7886b21020554455445188a2254a4d6c60d0e751d767f190010eb61d742898c4e8d2b400434a48a58682206441088a52002))) (q (q (ReplayFast.packedGroup 6 0xfc727819d0ef21c240f7828f11823afa0cec33b0656067214ac1b118f603e429d8767032a05e40bd86730efe13e463680bd052a42bc5f085db19110a5663d80f903621d9c853867318da1dfc14a87790a76065429084f90a9e2f8484c8633210d0a5605e82948ecf06c433984f9007640ec047813500c601842a78c5b2066135214ac7690e161d9c14a510186963ea287ec05d0a76023c86b847125ea028e051817701a131ee0d881151c4d027e0d88ac918da19cc3bf84f90a762f8408a854f21fa065404f8c7b0782435c05d930301424404869917d22371d94883c763052531ee8c590b1011e02ec0ae82d100c6102463d510182ba0b4463dcc7b10a53cee12e8f3a813f43f429d81b1022a027c0ca50f188220f1c8138384813f316c74c809f21e143f627c81b10ce631b429d877f17c2153c29381872132176c84350f184ba39e2843d0871c9d32263b58291191207b22edc5270a420454857853b0a9e18cc05485db0b221f2a84cc115036213e40de82d103a605a42c1843497c304546848085008200fc01d861b214e065474b8be11c9d300612f8ef897c31494290854f2132108c74c826704ba36a46ca8633015236bc98b8689220e30043238be0a1332304843493b8afa24ea843ce7904b635b2826d31722a9176e27c867303622b242a782950ed213541e09086852b1de414a85db25d540ce3b4876705291f2e339854f0f9610d43b5900c8f9704c409a81b1086a46dc0df828c886b14ec0d88135086a42a22d6c5ad0f9540360df81c10521105620a8654886b04c47f243f18c6210d41f8484f83623772304c84f06ad073e30481cf0491377e3528dde845b08b464548138646204c89b500b8052167c1d6849306de45a42f84fff82aa400488d84b10ead3b6e09b83049d8714e476146618cc22342756c4e322c539de6208356994b11b46524e398a7606b42b64ddf8bee1d146124d83868e304a636c77d0ce52c861a59114959313e489949af826622b608a88a5866a40e244dc06b0161219640c88a511364004255917e8f1304fc2544731868a43f20a8c12906320542396c3111a851c9e37a831f1f991b8e09f87f88c3348bc3bc461586821d7487745d78c9a16622d7c4e1071e377a2c7cd090941123629b8d09265d0f261ae8864878b1c043bb43bf8b560efa1d5c5fb0ef10e2e56489af13dd07ee2da838883930fd41d5836c836b0f242c781fb05a206d40e483c507161234645826b0b5e3c1419c45af8c361af4731825d0a370b1c73d448d85e23944135848c87170e2c2eb872f0e6209ac63a806705e23944246c25d1cf50f161638e6885af0f141c141c985ae07221dfc493205a22b437142f7892640b445686de85af0bdc1c582d7058e31821c5c48f091a317c17882c485af1cc439785d705ae019a17bc2750bae41347548c6b18da37a417882f7045e0efc67d80db1da906d60fd82d1036a3884711851b1c6a0e2c826451b84d6097471241b58792163c0fd82d10a3616bc0da87890bae16cc30a86bd0e5906d62d781b504d61c9a1dfc6bf077e186a0dac5af0b4a1b2c3c482750bae03cc135861904ba316462b82f7036a39fc2498b2105c244dc404880b207a1cf4370d0150c8e1b82590cc5718b2175c0338e8b0d7a1e2c27c83388ffb1b2c079900c85ef130417b80668c33375c72686230c311e26397872d84d62c82393ce6104ba3a222d7c5af04ea03cc2d985b11dce37a4365826b04ee3a1477286250c330264127900b057516be2eb80f3206616bc30a86bd1dd116be13a8de918da31ac2eb872d0e623b9c03382e1226e3ffc13582770ffa3a1477286250132093a0e4ce730b5e16c4359893b0391146e1e4851b03f516be3978e7687171cbc71c42d785e23ab20fdc58f0792389c733838b03f60bc416b8e8c83f7175c0f7800b03f50b5e2db85d70b5e18641cf8c5d18b60b8417b81b51d2600dc07982d71d3a44dc2d5849326be20222d7c5d718ba316c398832900cd0e2e2d7872f1d3d019e1c581ef00ce13522d7ce271c9e00d473385d718ba316c2c783c90b5e07bc19c8067028a3c140da86190c36166c2d985b10e4e0b1c74647279c4e3a4c74e84931d3203cc74f90670d760fd474a45af8bae317462d82e105ee0bc40da8e8d1d2616bc16a8e9c8b5f16bc079803509261b2c89b8809101640f439e901506de1b841cf86470c3216c474c458f8b1e45641e482f90e4e12fc26981670671174e3f2849326bd163e1e48e670a370ac435e8e7683931acc0e4403184f209ec01843c9847e08b47334243879a44020b0d2e5039500c617a91590e4e174c121833902c2146c01886150f1215fc1e4826d23010f2615882908063090c393915905ea0ce40af816105a20b54163803107a60f342c782912066456c30e8243052240cc6c18e63006e0d741e485af1db63b9c7548e851ce63b946f486cb01e6015c2e68625013244b276dc25d1d15360e6c18e208b1f09b484c858f0d91360e1488e25206636d2018c2f50e4e090c16382d505a20ce40b0815f028a174c87886192202462c2c0859b0b621c3c3b480310076001c05d83f30c3a360c7128e3504ba38826c1c03716423b9c754849301e6419a590ce8b04ba398a30ece570ae33b3412e8e7e806300c46b98e5704ce3b32018cd7d006215c413686bf1b0618740798b210926) (ReplayFast.packedGroup 6 0x1c263848ef5040a34f2384c1c5042234f236dc1ab1fb119fe0ed8cab0bd918b6035805a8c370d2c06787790a46149c22084d1035110de29986d9214904c63a090ab22d50436098810d114910d68f4828302710f8e875855886a702ac3168ef282570ccc33f41198626350a04fc1190ce61dfc04f84f90362186a08ccc6d01922c84529812518da19cc3bf809f07c6032427c81b115922c841a98115215e14ec14c8443022607b423886db0ee204640b88f29025606521a9c115215e06c414c8ac9088613e423682b11aca0464901813103da242c486839083db044c1ab881907362d7a089c33d15f103a60d880b107c5032606483e3013e19cc3bf81b118da2c8405883531492045414c81b1159213e423682b11aca04640899203026201b407481ed086a243c488839083db07b44838390886b139c2f1843507220cc44814435920a0cc631f883a81d323fc47e83908193027c339877f03620fcc0648353204d032607481b1159210dc23886730aa6016c1f983e3013e110c3bf84f90a7631b48578115051e2c8421a83130db607c46b28119022608a4119833109a2134c32a86470d063c5c7968e451f0e3e2406485a3006a05847948e110a4e2c3236dc09f0ce61dfc15840e983622b2421b84710ce6154c02d877f164229cc54380e91519186e6b282b08bb305dc6484437836219cc3bf809f07e610da1a9c1b106a510de5648353090110d651d8a39148228f436c87ec87c70f8c08a90af013e19cc3bf81b118da0ac41988ef7022608a41478435038616142c9896112e225d449086510bc618fc7bd8f8705ca3cca21ac1b1013e19cc3bf82b1022601b427c8d650262134408a920302323bdc59083e3053231b45648553086a120434180c9004623e402d8966886b14ec0d88ac908da0e4463b897712e6258c4b589850c7e08221f1cc6d166d0d4e77b82b0851f186c11f824102c907b648480b11319027e04f86730efe06c4636854f022a0a3c85382a103d90ace02d8bb483db04540d884f903da0cc477b8d6502324d3c21a82a512e50a3e08a809f0ce61dfc27c81b118da0a3c7829203026a059c81d8fd903da0a9c1a982ad14590a3e27c81b10ce62b2429d877f013e0acc08a90af18da153c14883311dee359408c811321a64d3c09890f1004631142c185950b220d9437782c5000e0b7c0c382230a521d943b1828e86a706c415180b115c50ace0958ef705230a840f6c29d054a2afa095c09b016e05ec00f801d0036003408a854f090207b47e4876307e23f940958f3e83db0454268885d025735948c5409f8ce61dfc27c81b10a7631b4564809f03da04541988ef71aca046490190d309a204c4095846d202e0fc4794809b1f9104ae198934f0a9e120414880b70426008c0c3911b02550a4604d8b2101a107b604f86730efe31b40f682910112020c03e81f10a7606c40a290af022a0cc40ca934f0a4a1b6c85485830b2a16441b093510dde194416f8423044626047958f771c823dcc7ab8f5d01e61c5c14ac2e510250a46044808300fa06c427c8c85022e42a4198934e83db027c0d88113822a483204fc4f9036214ec564809f022a059c09a8133022606540bd81ed08da0a420f6c09f022606c427c811502ce04cc29d819502f604d4564854f0aa631b4339877f215e3eb48fa8f3f02ca0b4416a92dd03da11c4148c0d1109e08b66b680d319d907b632a861b03da013c1c1857d00ce07f41598aae83db186c10988c5144e0a5455781ed03f9044e04f81b1022a13e40b386730a9e044c3b2822d037a011421b8434845b153c0d8809f022a3cfc656854f0362027c08a8f3f0a7619cc0898765013a42bc27c816702661dac09a8fad0efe31b45648353045a186c645847105210d4e05c846d03da0a460688290845b06c4564809f09f204540b381350ce6044c3b5853b0266153c79f8765013a0594186885d0efe31b4116848101a24a2c63280470f9508b6221855308e2195411688c5052a289a159c767052a3a5a116caaf118a0cec0fe828708820f8c51483531036210c1168be5181614d497b422d8bce2d1a089c1b1013e13e408a8167026604d479f8165215e19cc3bf8c6d1592154c2a78415195a0b4416a92dd05663bec2658709037e07bc116858b0bb20a4c04d811301a202e423888c5144e0a54514cb8d0bce2ed2384cc6d036219cc04f811502ca0b5496e82b30a9e3cfc6568ac90efe10541688efb0996061c29d81fd0e12186a159c09f036204542a78f3f195a061c27c8167026a42bc29d86730efe31b456482b30c36322c384d0d707e20a3a159c09f036204542a78f3f195a2b2427c8673030e059c09981350a760acc23680b70812034488385288567027c0d8811502ca0b5496e82d10a9e3cfc6568ac909f219cc3bf8415030e059c0998135215e14ec63683f10526026c06884710e1223145138a290566346c1088f089453176c2f285e7067a2c3a462cf0d1e763dca384cefb15b6176c3848767944e28a47b94709867a2a521f8c54f0ec602741f885288bb73d8c7b386891ec910de2c181d2833b153c618409f83622b2463d80f9033a021487e90d70ce61dfc32a809e865704d4462429580b62b1a0cecc7b01f206c43b3853b032a05dc0b890a7159231b4339877f267201b42218d6d1d2e289c14a8ddd00ba028c04784372206)) (q (ReplayFast.packedGroup 6 0x166e62b825d18d50fde6da8e24870f3a0c12e8edc812f16d404ac047070e3fbc804402f83223892004c02f00120fdc12d80968013002401785ad0b7230dc11981ff05b618dc16c82c905a2166c04a825f1d1239fc019ce251cf639f424980330f1e224204acecd1dce38d475480950066167a2dcccfb04be33aa2d6c009005e16f40ff880d1a01167e24986cb01e622bc36f41ff807e07fa1fbc02f1c9a097c2cf4009805e00241fb825f04b6167e72e880d1cc50fde004802f1c9a025e1338e85101a3a2a013c3af1d01002604b80270b3e00bc16c800905a20b6c40685d30e69002616d825f1c6a4d2476680091dcd025e16c82d11cfa167c9a48e7f00da38940b2814b05b616e474440278b3e00bc2d68027269239fc3148e8300da0b6416882db1c4a059473e8e890926052c38b8a10804f00bc2d686290b3e4d2403682db004e3b3c76582d905a238bc0b28eb102961c5c04b4027805e16b42cf82d90c524d2403680271c6e0b44715861f1c660eb432a86b907b638c41fb8bc28c531acc11a86528c3f1c5c71985d38d66195204bc0b513f9009e004802680df4014179402781c23b6435c865480130d7404b81b9004e01b424980b5202a20c4168816513f201bc0a5800901e60b2475045ad8b3e4d2403682db05b20b440b285ad04be3b9c98c8ecd1c6a16e624980b513f116b603681651d0a38947448e7d1cfe052c1fc849313f1167e16d8121260106ee16c92de812b3b9c8f38edc805f02540f9820b005e00fc0dd825701be33aa187c7171d0506ee04a81f3041606ec16d8d7a837702540f9820b005e01340dd82ba8417082c6b582551acd082e13082571c9900be15d85bd03a607c404a82db05920b440178d711af635bc365830f1ffa475c1cf84910caa1a1c3078d770b3e1c5c1058572861f35ec0ddc2c91ade0b646af82d11ae235cc01b84930b561e3c80a902d08b635d432a86b51af900be15d85bd05b20b6c0e981f304ae3a2471292bb0c4e3a1c017849109261912017c2d103e6095c73e82c91cf60aec16c8e251d1203cc36581bb005e16f432a86570c3e0c3c7fe8e7f06ba16ac3c7901507ee041c74087bb0d62219c2e38e82861f1a1c0f8839f0c1e3a0c2cf85c70e2e082c2f741f3812a0aec73c8d6d04b6393c2de86550cae1a1c3138e9b05b63a740f98ffd0c6e01348eb839f0c1e07c42488e9705920b442cf85c71d1a3a3c2f786cb0e2e082e44288810dbd07ce12d8e4f05b2389c01782db1d3a0b241688e931d1a3a3c24985ab0f1e02d480a4095857602540f9820b0b5a064c0c3830f203916b662d825518a10c3e0c885ad0b760c3c72b82551d2516b671382551c410c3e2dc85b10b3600dc1878e9d1c9e3a5c3148ced042216b41d685d28c53124c01b803b0176004c314913103e2462c8b3839f028a40b43fbc91d021118a624980370fc61f943df903d021240b40a2839f01190c3e32a8255061e339c01d8628861f0394187462984aa195405d809b1bae0374187ce590d6a398a105c09503e60aec62b8e791c9a06440c981871c4a00d431586570b3616c42dc85bb1d063a2473f820b0926072c3f187e50f7e40f4084902d028a0e7c1d6916f19d5025615d8655012a011405d809b1bb639e415d80dd1d021ad4745409583220b6c15d85bd008a02ec32b86290c3e4c048eb809518ce31a481f4095812a064c1648c6118be027204ac0950fee0c3c6388c6f207d1fde050817b1892312c0c98528861f00dc0798493020e1eec127c7f7049d0aee5868adb061e202474282551cba06440228e3505b63b9c98082c923ae3aa476680f30d96124c01b81070f761f3c15d480984c6096472680450322389416d93011d1216941648e7b1012191c1688e7d23ae39fc24980372049202671293011d121ff4322d1d71cfd0c3e5868adb1cf23a6462e8c5b04ba393c02281910326389c8be8be1061e191416482db1d1a3a749808b0f0ffb124c01b87fc861f064402282c905a220245cc8e8d1d1e0b94188830f1cce27fc569822302c92f860c88e27008a191c32182c905b60b444048e8d1d3a4c0474782e505c603cc7338e911d3e1d9499b81d32012088c7498ced092600dc0a590669013389c16482db1d1a3a7498080f3226e202481e9015161f475c7494b0d961a099412f8e78961b3a1412b8e9895b735b46bc82591ad52b1e09384eb063e178c23380751976423a256c4ad211d22668f48898822f13cc08b90911831214631b84a4900704a47d8475d86821d723edc1b115911f5e3ed88e10fae2144060865d100528f627d8703065a487251cc53f032928b603984b5145312ac0a94a27a2ee023401d8194931b0d040984985816a191c1ff498187ca4bda46ec4e30896260495c815510a221ac46e85570a0a45aa4c0c4e30dea143c281925092e740ec0ca496b8db244ba4b1d28719251176375845c8ed70234001414f8c221daa0a4d17101f205340a787170291243644b866482d713fc19a816a9213139c36c92168ab73c442ad410f823a043c8f44907835626ba46ac127063e2352482c1211fd9240e18f849e8cd719ac43648ff9a2a249a47ed069237d232e18d936a918b232c2ac48a58ce6027c3c1472ba5ba1cac844485d8f6e2082427c4fb0e751fb62da87328f9702d46bc476b89f60f7a3b3c1c3037e0c021d1c5a10745) (q (ReplayFast.packedGroup 6 0x17c4002831901fd08de7278d6d046e0b6c74781911d3a08e471342958466359c8d68dd6851f339c6768cc1046233c416d819119fe338c11cc7170429085e2e583ad005a169c71d82f30c824af210ac0370b4e07e41df82f7207a18fc2bb888b0bd505a61018adc806b1c5c2d3802d043200d41b686470c821b748108572806b20b481e879911161b7431f8572805f00d473f85a7005e0e7c01381691c9907e601b902c82d307e416c80371c4900d6017839f004e39342e1863703e205a473e803519d630dc0ff82231d0639e4732859d0d26172c2f7888305b60b2480287cf1d1239ec36583e0806b05a473e80271c9a00d416d8e8882d3009c1688e4c806b009c726863703e200bc1cf80351cca087c1128e791d061a4c38b857305b222144458e250f7a1eb4014814b0ba500d60138e4d0c6e07c4017839f00aa00d47128029029601ec3d3816902c303cc7e74035804e0b64726402f804e39340178ceb006a05840f88235043e08c47418e651cfa085473f82d9042e3a2438b8e2502960b2473d80f30529085e02685c30712124424e82cf1c4a39ec014814b01e644ec7e787ba842b00d40138e4d02c208d4741802f0b3a33ac1d6802d03f30b6416d81f91c4905860178ceb004e393431b8e7f0b4e00b410a8e830b6e14740e98d6b00920b6c1fc8e251d12058480a4215804e393416c802f19d6009c72686371cfe0eb401685a71c4a08546b584250c6e39fc0b0c2db1d12124c0b042158c6e39fc2d3820703f33a24249902d02c30b241688e7b0f1e39f201ac02f19d6009c7268639161a39e456d80350a3a18dc7418e7f05b20b441d682171c4a39f40b2814b135500d631c8b0d15b606440f880271c9a18e45868adb008a0b6c74485a5005e33ac7128029006a39fc682849105920b4473d8e7d01e61b2c0a581050f761f0c7e7873d1cca1b7c112830e806b00a40138e4d1cf20b6c74485a5092600d481e888b02c239f43c78169859239ea0b0c1f1044208e47328e830b960eb434985ee806b00a40138e4d05b63a242d2902d202a0eb43238e83047239f4164814b0f3a39ea017c0271c9a18e401f8c371d0616740178b0d1cf22b6c34982db1d1200d40f88223046e399473e85cb0e2e17b44418885200a20a49658ddb00ba0aec04692dd03220fcc6828e25202a39fa01ac2db1d1218dc73f82c905b20b4473d8e251cfa00dc24980338f1e40541f982ba805f009c7268c371d06167401f81ff046617042e18e891cfe00bc6b582c905b20b44019402fa316024405d8145022a0fcc7129015006e124c3fb40278c72166c13185a904ba099c62c8e791ad6009c675803b005e08f4158820f02c2023c048903b00a2018c030815f02c6135473283f7006a00c41c381f90b9608540ed40318d4e00c20b0c03b1cf208f410782b10d0e31642cd839f02c202ec0c381910a9a05a40da8e651bb601f47419151020d083e02f815d011506d613c915282d308f401d81bf00c2326c0ae816326aa0bc417c90e522ca008a0b0c39f1cf208f4158868718b2166c009809b22ce376c0ae815f02c6041c1c3807d1cca0c9c9aa41078d4e0f0c0da84d503aa00c6018829680fb07e42e58057257d00be12e82671ad601f401a802e80fb09741338d6b005e07142dc825d004e33ac1338d6b04c639e42d4863901f205a43ee87e30fca1f9c80287bf207a21a40b08387041e01f41cf8107073e09740138ceb0b5218e4320869106da3a041e3857080fb00ec14782291cca172c03e808d00a2076a03ec2291cca172c01d814500fa0e8c04d92cb1bb50e8e82180ff1cf603c400281c3004644642ca82e105890a3e01d808f00a201849628e6482c316a412e82631cf2099c6b5802719d607142dc81690fca40f401d863904820e8c1ea808f207642c40308ddb09fe399414781f502c21a9c74343d584ba009c67585a9038a18e41cf83cd07a6187474083f506d90e8e01d809122ce0e7c1e680bb0c3a08be1f9836c82d300ec0e5912103e2083c7328e83045e018464d8137011e0f540b4422ba56e09041e692dd0121083602b867e804f071428d85b9041a18e4013861d005609741338d6b04c639e42d48f530fba1f8c3f287bf207a1eb40e48e810b3e0db41d1839f1d061afc01790151d1216cc1668e7b01e63f3c732822b2109167e106802b03220fdc0a580ff021200141b4807a8a3718e40e280270c3a09742d4826305aa0b4c163859f07ee187c73d913109261b2c3f187e50f3240f437041078bde172c2e38e6504ee3a1a013c25d04ce35ac13186390c52009c0c883f7029639f408382d51d11041e131825d0c72099c6b58629004e06441fb814b1cfa146c31c826304ba099c6b5862903220fdc89887e710d21f8c3cc87bf0fba1f3c013814b1cfa00ac73c80f3226e041c17084910ca64b8c31f8e8b0cae3a0c11f86bd0e5e2b8a32bc0470ae60e7c1d7838508223a02329c63904c609741338d6b0c5206441fb91310fba401473c8027029639f40a28711067208fc113838705e63992322c0f3184118a60c8861e804f09741338d6b005e09741338d6b0b5218e4023802b004e072a30fc211041a07dc74181b51cf9009e3f187e50f7e1eb42e9839f021212440fd8385070e104401345d380f6001407f45b99ca6097473e45ad905221a41b686410bdd167e744825d1dcd) (ReplayFast.packedGroup 6 0xac2016c03100da00140178027006a16e472d803702ca38840a582591c9e00b41ae80fb059a394407987a5020f041c6eb82751c9608047e740fb86ce2c54710814b04be359c07d82591c9e284c31f8033141d00de0138035005e097c01b410783720264029878c806b00c4002802f04be00d46bb819105b63b8475a802d1c66052c02882c91d4d014624985a700a100d6018802d0b4e00bc12f825905b2041c6b88d5f02960b6c1648d7b1ade124c8c680f30069041e16c802d0b4e147416d823505923a3c7138e9d1d1a052c249805181e61e7401ac64720cd00c6002802f04be0964013803100a200d46768cc1187633e201acc371d6a0b6c77082d9059238cc01a8ea680a3009c6738027000a396c01782591c9e09041588005004e396c01782591c9e00ce35e8e6280630b446288c531c9e359c6738e5b047a00ec1079151056206d40198091011e0184018832a80670b4c0834005805e097c12c8027000a0e7c1d683a900a200cc0b4c2d118a2314c7278d6719ce396411e803b056202448c5808f2076083c35681630176018403186db052e0cac2048413030e08da028c2d9006f06446b34033800a0eb41cf802f04be096401380331c42338c7158d5f1c4e08cc01f934b0122023c85882c91c6e4314030813509fe38a438b8e23060e080c1728a9c806700141d6839f06ce0d74017825f04b2009c01b80331c9e359c67385b90076014472882cd1cc22c5407d871703aa024404790b100c213fc0b48e4a83ab097c6b38ce700760964727803703e20b3c0ea8dd7052a01741f9808d202a05143fb41d58b96169c02b8fe70cfe1fac320882920290146673803b037203cc0ea9043028a024404681f1059e014402e85cb1bae3f9c04c879a83ab03cc673803b03721eec3df8101011e40ec0288dd701321e5a080d00503e20b3c2e582e50f8103ee0c984a6806700dc00283ad073e0d74017825f04b206e416d82c900663a7467f8eab1af608cc01f808f207603cc04880511bda051404c9127208500ce1648037000a0eb41cf835d005e097c12c81b9092600cc6788e8f1ae23a84119803f011e40ec079809100a237840a28099020100ce24982c9006e00141d6839f0b4e00bc12f803301f633046b782330f1e02441b881450c8e463207dc7170926011401a8cef0466023c04890b100c204d481c84f302d239a201ac493006e169c3c783710c8e1ff2019c493006e169c01782590c7200cc7464005805e096401380051c9e0b6c16c82d11d3a389c11c8e8e800b00140178623037203ec1188045040e074c16c82c905a215f401a81b503aa026413b82210b96015c0fc8e371d563ae401b82e504060aec0ef41f98b4e0d7410b803703f2085441387170f1a03cc75042179c5238ac3658717042d09de0308c9b03de023c09b90a2842f172c101915e806b03ec002823105a20b2416c8207042e33c401a8cfe842f03ec002823105a20b641038277042e088213bc00501f608c410382d905920b44147827304ee0bd47628eab05c63ae217ac00501f608c410382d905920b4414785a7006a07e475088270f9e1912147ce37006a38aa13bc00501f608c410382d905a209d40ea8053005e026413b802d0592169c1ae81b9051e3aac75c8eeb01e6086434485c722490a3e07d82d105920b642d3803503f23a8480c8826846300bc07d825f05b20b6c1688d5f1af608e46b840358e2e08546718e290d9600d2110ce6b1c4608e473a41d59bda374c11c8de081f70014017825f004e359c0ea8e4b01f609d46eb82771cbe08841fa8e59045f0ac43608e628443169c1b685c70d12188c413903d10f2222c3318fb70bd6398c3aa84290e221e0c3608e5883ab009c0ea8ce7042f081410b41d58442172c013802f04be359c00285e1045e394c0da8dd7056200ec10781d518a631442d38193030e06447ec8e2104620fcc1fa80bb1cb202848c586ad07a20f0414b84d5046f0bd43b6834c8463015c04c81d506ba06e41b68827200a1e347f380f3058e3c920dac03b013640ec13e81b5219602ea117c25f1ace00ec2e585e106ce0c3410182bb1fce375c04d903b00ba4c7405d84fd0322306423580d08443009c017825f1ace03ee01b83be800b00bc12f8027000a00b401b83c301f6097c12c8233051d03ee12f8259046e33b2002c02f04b2009c00285770b9603ec7278e670442088c16d8e8f19da00d474e40fb800a172c2bb8027059e03ec118821f1cd60b6c01a8e7481f7009c00285cb0b8e0bda002c1f1005e097c12c802701f600141178e4f1ada08dc733828f04420b6c7478e9d0e2e402c0c88e26845f03ec00281f10b4e00bc12f836f043e0bc46b48dd90be2011404d8885017620a4117436f804e03ec0028dd7061f09d472540fb83e20aec2d3835d005e097c12c81b9004e02647f3830f1106221444588290f5a0dbc1b683f3070e0b3c029807b0f1a03ec1d1821f0787359c1dfc1911c410e8e6b481911c450e1e017825903e50c3e0f885a70be217bc344830f1c9e399c11082db1d1e1c5c74e430f85e20bde72582771cbd0bc6118821f1cd61c5c16d8e74859f0b3c674821f19cd0b3e11482331c950aee2d387eb0b5a1fca002c1f1042e169c017825f04b2009c1478237046608f414a8d670b720fcc1b68191104e20b481e8e21200a1efc44581db0f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1b483e515be20dc2164221823642ca10fcbf70956450210bc0cf090108560948044841f3df434c420d855a0cfc08190c6840f1be418982ad211629bc1ac420387be0f6c1bb902e83ff033c8f241fb80ea178c233908b117a22fc7ef81d90959041e381832d020d07e6381860d065a1cea0f9c1290df2328c1d3879e83ab1dfc2b141b5823612920c9cd65005d05a60938fa682c3046c22e41098ef634ca083c4f70f0226b2080c4550201041637587d4820740040aa865d08aa1a6a080c34101e103fe223863d0e821dcc32e8fff118d03ee09986da81eb4ad445240f18cba1f5c06084328143137436c9284813b09f413d8b22813342ac3ad4097827e1c0c8c240959e6a12dc286921a80f713a4838406f86924c2a030c0c1089e0e3c09391af211d014e27480752349007600b801d01a24032026d007082d012e00c802102864592022c311006f23f4847403586d220f2019c04b070900c6094908e805f04cc0d58fd902ee25cc0b3402989ca009e09483fc803703048408c7c800b4c843a486cf05bd0006013802f04be00cc6b380051cae00c42dc82591c9e0004388803718a631440c98187032200b4710801b1cb616d401486cd0dde17744078e6280531c4402380971cc6203c86b87d503f5006e3888e590c461a4438b8e611cc60b342df86cd0dde39442ee878b0f0a1aac3aa87651cbe39542e382e3056a198c40b880a800300cc013802f04b2393c12f8d67006216e40028e57006e39640238c5318a20004728801b1cb616743488193030e06440168e2105be1b340228e5f0b8e00d41d7814b005202642f5404598a6314431887490ec6398a01acce70b8e01146eb81b503e200d2022c5c719ce01141678e4b25ce018444b808f110e0e7c2f540458b96080c106401b804e00bc01880330b72001472b82591c9e097c6b380011ca2011c0c882df0036339c1e68241256e024424d90b080373884079825f1ace011c12c8e4f00da052c014816520861eec08388ed11d618fc37587290e4623a480d81fa800300dc72c804706c2314c62881c305960b3471080011cb616d40c98187045600b467381650d9e052c2e88e5f0d16398c35e82b11432184425181fa800300dc72c8691059a39842d282cb1c42070c023836118a6314431181b90326061c01685230d9e006c0228001110605140a5900519ce326c72585cb1fce375c04d805d263a02ec011808d01ea435c1e583bd1cc6214c15787868037314c62881f10432080c6738e4b00c209dc64d808f03d613f416280f526a9000634885a51c420114442888910fe1ef440a832305c20b1400a801b01e202ec07f810307e6000401486490dae218c2e285cb059e07bc72540458ae617b41d785c50b96339c16782771c9500de0238c5318a2104489580bb1cb6064c0c8801b0142026c04e8e2100de375c1cf83c719ce052c014821900a601ec3d487ab0f7a205408490430922394498386cf1cc24124162403380620014017825f04b200dc7498d731d620b6c7678c3b1d961c5c0198ec9032238bc1648ea301e6011476886c1056207c41198813029633d2022c2e305ca3af41398e6c8067097c6b9819104b23a4c12f8d7318763b2c348804505b63b3c75887170b4a38bc01981d3059215f475186cb01e6013467a82771cda172c1018100809b086407d403384be35cc12c8e9318763b2c0f88233043e33d40198e6c806f00c4017825f04b2009c026863705b20b6c0f882c9006e35b47478e9d1c4e3a3407980951d2a05a474b823b044a33b4733814b0052058402a87a70f7601ec082839f092234120b4c0f30d9616940f886910e2e03ec67682231cce172c080c2e50bda0ae47f9888481f71c5c07d4095882207ca01bc5c3059218dc0f882db05b2097c0ff8235043e00dc0b48095198235c46bb8d7b1abe35bc0808d6882d33b4c7598ea51db2341c7188e6f02030b9438b814b01e6204a04ac411012900de31b821f046a170c0ff82c903e20b6c16c8623006e38cc7708ea719f23ad4738814b005203cc2d2816100aa0b9444787a70f76204c03d810508ce116c36c8648806f18dc10f85c303fe0b240f882db05b21a4401b82cf05e2388c7348e6b01f70ebc2b9814b0052026607988850f7a03fa01bc6910b3a07c42e5803319e233fc6778717006b04048ee4033806e3ed2018c005005e097c12c802705a200c42ce8c511c9e359c72b80470066396420880bb0326061c0c880a1013600d411781f1044e392c2e582f30fe621a4037839f0bde17c434386890e22398c72f83f10f0501be1c291350faa1284242847f097a1ab422040359cb2339c1e381688067011c6298c51006a339c11e820f0066392c0308c9b011e058c1de84d505f24d52019c23d036a375c1588047041e1a442218c5318a216742f086230c7201bc3dd888301320e7c048918b011e058c05d80630656064c0c38ac9081600cc36188530e4a1e1204cc0570b9602640ef87f3102e4b9c0198e5e8133172c2f58711047a06e41708339028a057c16a82c71c42398472886cb1cc61aac72f84291f6e225c7f58001208501be6eb8099049d00d6348859d075e036c6eb803504ea392c037827d1cbd01be2e385ef006f01bc4414035840a0c3a019c6ab1cc500b6023903522f900160178259004e0014016803185a2393c72d823f0066) (ReplayFast.packedGroup 6 0x3c3c61b81dd81c23482079c0f306c2097c77c8f39186e038468840f39b5e36546c8825d0b9a360461b82d9198e358c16482db05a2368c6d883ef05ca03cc365820103ba3fd415c43ef916a3d721f1c3e304c2099412b8f0287c70f846c682551b3d0f8612c82631afd0f7624492fc85d7150417543d99c7a345c0a58f4687af1c1c818420b8416421a1eac53b24b90f461c192150fd90f2e36c81b687870d04432418188b206021c3c533070d0546275815085d314d417443bf8b561ff2010c4e900410ef6276848c8393169c0e442f18a5a0bc2115c7010455030e32f80c287770c9433643b389ce44a21d4c4f507dd060626e8180874f0a94657439d80164cd21c3c4dd217901c626f807086df11848a540438a6e010a18bc341062d0d86133825b1e790d7e16d8850866f14f424b430f9e1609946c542f58afe003412942e98892260215acd97056a1a343478edc856b3a643448e96847729940f7ca5f0db2298a074c6830c3503261a58683019e258c30d87610c3102ce36c85e306bd00862279276803f24a406480b3032e008449c801f00320344074889b128903a6494819701d2239418f8061125e0bd44a684550162159c2af823b03dd03a627c855300b606c4074893512be1f1c080894c81930324059802112722514494867300b6239449a831f1f7a018449740c9804202cc03580b3032e24e400f8019070d02ce01080c911ca02cc4a288f502ee14ec0d68d610e7e24a418f82b51922256417c891f127e1be429982bb8db243fc3e942b591ea02cc15d894482e3122c61f40c991ea02cc01089450192162c01087110266154427c91650b2a1c3c0bb8133035e469a0a6c6f902522182059c8f50042138c49c836106c624a405988e5063e05340b8806d056a156443782e90da60c3c49f84ef07ba12942f0871a861f24a447289390042053417486d912b10ba601084e3056a1564437887b02e230ac627891f0dea04fc4af87f900e6245a0b8c171056b14bc4ac4171863e138c1b0855907c621bc07c887b20d215e420c893f096a1f4c4ac414d9252239418f892f08964abc437906921da21ec1c784e300ea447c1d9814d12ae124c49f853f029102ce47a89290042138c49c8361026605dc622911503561b6c49f833b017a14ac0b8892f25622374437895f10f632444ac80b3123d05c647a84fd0356008438891a906dd008601082b511e9012e42a8772804324a401089511272012c0b8895f05d204244a642e98efa152c61988e50e06030422a82ad209e1ebc076807300ea245c51e892e84770d841b285910b06194420d4171868200844a8804b0476049449c80ad818202b2025c04b123d03c622a80f08097008415a8951009625644af833d0a96122c64f88df100a14ec61f8171222d012e27b854b0e021df4339804a804300844a242b580420ad44a242e380023a62167c0b51b950ad61678950841b0c4410642399a1a229a010c02112722564297845320be21b442189811269035606a8f7083df160c2c8864f126a256447a894d018218f470b402f913a1d4a010c95112720d841b2848b0b06114c017894d066e24bc1ce886b10de3f8c0aa9069004223940f788f50182049c3ec921b12be24a40b885070a9e150415685290ab602bc446842283df139427d836106c608e448f81290052245c30883dd00da054c1888928804324e4017894d066e24bc1718453073a21ac27d85950b16008400f8019061e257c15a8c4701a223d4162891f03de03045928069185e0ba46ec430f82aa3f8c3ec8103061e23d21d1c65d0dfe1d5a1ced05f12b10cde2a9894d12720e7c241833711ca0e744358e2c873b0e3c2298155073a10c495c865d0a06257c49483c3074d0e76800815509fe030447a82b50472257c48f83a312510cde1cf8453002200640a280750ed500be49c89290a820ea4497836105420ef407c83bb073a239449f84ff0a560f0c47a8c19066e00ba1dec3bf09c2114c251893f0a560ef447284ff078623d415a91151ac208e44af833b0e7e49c448f43c3877e21ac060895302ae04944c1895e877b21ac0aa8fe3071e114c8ca83bd02ee23d21dfc4b312b10ef6270845324ee23d4437887720d21ee403d911111560494887891e87770ea44978541071e114c1b0848b01f20e7449f923910d63f8c0aa81d7232a23d40bb827b187d0ea623c8c3c874f0ad447a43a3867e323a1cec53d186902b6056819e870f03440608dee86e3138c22987210ab90dbe2a88133222a0d2c9a9436d8db20bda191c53727050bd61b0801106c6006427a82f508fa0c8a1afcf9d1f2e159c770435d9e4e374412d8f5486b302f47ec432b82420d7a0cec48b06c613cc0ce432381160f62187c33b22290aee2c8859505750be62768c8485ef1d3c68a90f685eb0d841b184f508fa0f5a179c349077604fc88e42f189b2115a171c0890c223192167c4f70aa2122c29d81771c721df461f42bb8e9214ec6b042b58266260a14ac4f70f0221ca04bc32d012d0a3e27d848284f71c043bd860084ef0c6c3f8423b8e0608ea127c31f0dea1f4a0dac6eb03690906271896a836b13cc0da423b8a9613dc8b242398e06154409f9164846f07841584235873a275a118cd851b3209746dd4053824e014a117c62b20b108ae27b877d0e65089606a8cc0806747cc01981948447)) (q (ReplayFast.packedGroup 6 0x1b644f242bb8e822cc415d8b368bdb2cc459b86d9167117ae54d84da8bcb179450d864713f5179631f864113fd175e2eb863f0c822e622ebcbb70c8e2e522eac6471ba1174e3a087d5100e1b4c97c88cc8ba301d40398ab48b9b1d045bf442d89d21bfc32e838f0859172e42a875083cf1c340f345c598122952181c5e11f7d05fe09f83490e1605fa15cc30312ad067631280550b9a076c621866282371d1c28c819d09e6046c15c45c386262c5a0fad0cf14e906be0d784f903e9170626e86d909311136226917285530aa42e041a786262a2c615417f834e05fa1d8c6d90bc6119c1d88367083618e492445c1863a2c1c38c45b98df20c4c2da45b78c1e2ba20fac5390f8e1e0c0fa45b5960e1c722d9c07500ee26d2209c07500ee269a07fc53501fd058e374816287c3104c13283e086bf0b641af40a5850602920f9c66f0cd219d400f8598829313ac0f940c589ce0522061c0c501850ece23383b2814314cc05043ab8e020eaa0a6c4eb029901f62d1807c888b01b43844435888a24220e0c1c10869014e2278052844b2b1c5a440d99a9608b406c82248443425416a82208b5f0c4c18f89908b5b02f406091a117f916ae275887b20d2489c58e924e8b534a7416e905a85cb10a417242438696090a2d3c2cb059a1f521bec6ed06f90cde16985a68247048c19b45a785aa1f5215cc2b90b31167e50f8311164d167619f87410d2a327a121c2430cf9166e0398cf082c30cd4375816089770d1c8818767097505868648160836b119c84141618dd6046c0da833502c205ac76f87348b2f1c0c1948738894b122454d8ff086f30de425244db8c561942111c4db088a088a2caca7f05fa29da2c8c6790ab5162e1a08a528b070cfc57a45798da62fc42bc457da56e15e638184ff15a20cba2bbc4930b5d15ce7fc841e8ae31c0c76d4563812e0a4215ec345060a0c2415e81e91131157e52383691491112e188844a8abb107c2108375230d0ff622a865d02060ff22adc46d2139126693584988a9b09cc124447388e6207a29ec36914e1147626c8e768a3711b4884430b8622434488841a7858e0c2a0bfc70b069230b209cc34b034e04e400f817e834f0d2c07480cf09a6069a286c78b0eed14266938bf68a07005c007808d1f8d12ee341801f0d0112163a684850d2d114639f91c908a112de85f88b083c7078c83044b38652360a255c075089e03b2073c31b00e60d6c42e80e6894f1b1c2b386c48943113c5ce449d8f1601ba24dce271c86159c71f4497903a12d4879442f8d32227444f81551a2a442c217448da1960e4c911867a8917179465a84b51f7d12163699138890712c48d140dd9b66357406e8dce88ff1c049598c22865f0cbc3818bc0887710ec92c446b81be3a3a22ec64b0bad116623c937e88af134c26083330c1a1ce2225c33f09ca0d5439685051881111e0708d34888314ec0d6856e805f472c32e802e8867068c0d082ad04f23a7a218c00901d50bfe18887e8854f0a9c18d807306ae3f3440e84b5095643ca17ec2e920ea43e2026c2fd05fe0132216d1b30a1246d2212c4f9035e04cc0b343658b261614809436184be34b2118c3611e8a08c412d8f1686c70d8c1b28439003d105e5f189c68587165c383802305861b42131c0011d6d05fe8f4817e84ab095413143f388b20da41ff429d853a33b21f1c3e307e5102e2058f1287e70fcc209c41304ce3002209cd8104ba3652131c2631e11102e7a0825b1b65098e7b2825d1e6d09561318f1d04aa3d22131c2592291098614c8d8f04c609846e844098e02213a1fec89d0d310fde29d856e87eb15ac2b784f70f050fce1f18f0f1e7a096c6d643f18a661d0418f82bb8dea0aea10fc357103220848009055043d0fbe0898a52870b0c4c583871e87070e0c1c28eff04be361a1c2c26704ba366a1c1cdc11e3a096c7a443618462097c1338efc8673062c7d4430f827e0d148f542f5a1a2054a170d01b09f60b5439942d7800235e4742825b1cb90ae6376905c84ff2ffc50684d909be285a121c7450e8e1a0494d41e783ce0c22100c453163107d60d78c8283bf04cc0d781a283a7262432a41c9835e26ba0e3c38505ea0e0a0b1c3332555057e2da82d682bb0f1c8ae40f38b621ac430b40e58fd61f7c8914057897212ea028c1f705c9009635d86af0d461af407980e5004a36b47b680d71c11009607286bd0d461abc35d80f3004a381c6d582671e1630dc0698792804b039435e86a30d5e1aec07980251aa6099c6fa8c3701c23362012c0e50d7a1a8c343802501ae36ba012c02501ae364413f8d9504ba360461b80db198d0096214862100ae17341728665112e1e5441581df05c2035c0f880510b6e30dc31b81d3198e36a401281c880a3309c61481f11b0207d40fb81c71b4a331c3978339028a058c0af815d058e0b542ea8d631b4636c412180511b51039635e86a30d5e1aec07982b90402098c072830f01ba3532072c6bb186e03946aa80d90f25039661b80dd01ca32fa172c5cd2592310c33242b98d7a1a8c35786bb01e6098413282b91bfa035c79042b98d7630dc35780df0006037466f42579aa2036c6ce42019b9603746ac40f385060a1c07983e3186e080412b8cc504b2333a12bc25704b203946ce425781ca372a100c0f304ca095c0718f4e81e703cc6d68f6d06c2) (ReplayFast.packedGroup 6 0x1440d6818d0a761f6c1b18fc307b60f7c1ca839701ee0a64001863704ba29fc4d0890b151e2a44224831b04a229dc1ad8a3f06ee0dcc33f84210aba206c54283eb05863454299871284bb0d7c12e8bfa86bf0d041ab881d20d2274c18d812705cb28a496140f787be0e541ed8fc300a2062c0c181ad031a14ec3ed83630532154c18e835b103a21ec834800301ee0b0454189a5122a112420c879f14f6255c521867f1a721572160c87b063a264c2d5824f949a093c52a40f7863a0d6c40e906900b6095c5ab8377040a10841f5839509a223bc2ae902f058203da12bc31d06b6206480087d1259e0d0430a8a0908524532102c1270831014629d87db0d0e46ac028856b09823f6412b8205000633f467d8cd50c420004172826b19d1095e0018cfd19f633542148bfb14fe00041a0826d19e508160018cfd19f2335421485e9178e27b43e88a6a80a3014421f41f799f6339c1338cc081cb2a8436087810efe1aac35b86bd00560e2c0fb8565000603945c68205089e46845d040e5800607dc0c581ad031a1f6c1b18257229e10fc1f6839901ca337406b8ccc81cb03942f48fed187225842df90c284af1f6c12b863706be107c07282191a8e10a466e41f78fb617740018cf901ca07dc102438b9f860f6c8d5875f031a000c31b82571742298c12ec0c119be335c1338cbe84af14ec3ed8257084202ac06d80d719be099c66b425784321124596421993ba29740668b92840b2e3422d8b9683ef46843e384f901ca2e342278ba081cb17a40ed832113b1036e6618ccf04ba331203ec00119f5014621e84bd0a2e15aa015c6c10d7a1adc35582990efe1e04028802b05b618dc1ed80db00fa07dc3ed820481b718dc1ed82d90fb6095c06d831d05a2039206dc7db04ae154c2f480db031a06b420f80730ca6104a06dc7db04ae1f541c5853b0ad612f4260843f1fb2036c10c8e1b1baa124c709425780e601dc4f942198bd201cc20980c113d9036e06d8de31ba6124c6f640e59efe036c707402b80a21b0435e86b70d560a643bf8781005603940fb818d0bdd07de8d581f701b6379a02ac33b086d00ae02886c10d6e1aac14c877f0f02015403e802b23560634345407d80fa1f6c0fb8205835a104c10282110e9626c2108c98d11aa26ca102c5b3159d07de29d87db0ad612f4260843f1fb2104c6f280c115aa2b5c4c68ad880fb0ebc5678acd15961f6c128898d152e41fc209402b8b8e1a1c1cf807d235606340fb802b0b464a3a0fbc69b1bf101f62e3868701b646ac0c680e11a9a35642d1825d00fa09ac12b405580aa084436086bd0efe111434982731e3608140fb82111cb1081636086b72356063434640558422081436086b70efe015406d8df104e637dc6eb81f78fb606b4314405581b637f46f8826b1be646ac0c6825f1a99014636086bd0efe1e0402882db05b218dc3ea83db03ee01545618ac1158a2aec55a84e70a660db202ac68100ee2e1c5c88055171907de0fb84cb156a0ebc1d68f9283ef01dc10c81db970e2e445c68b8f035f14cc36c84dd1191015629984dd06d9014636086bd0d6e1aac3bf878100aa039456180511c2a3e540d78647156d01463c0877f0d6e1af4360868f00aa1a1c02880db031a379a072c0e501b63e5478f844504ba09ac7a640e59bf6387c0fb825d1c0209ac70240558d0e1e043bf86ab0d6e1af4360868f00a2171c34a86910056198c3538e1704ba380c1358dff00aa03940ed46a7875e2ad47e18ab908922adc0c690d68cc72b0c06d81af156e06343238ed4835f468455c80c1144a06bc3af86628d231e043bf86b70d7a1b04347868700a21a9c3c0877f0d6e1af4360868f0d0e1a44028469584221a54353c18d1bad1a56108869181b6063472c405180a217be2f7869101b6355c1338e1e8d233e541338dc88bdf37ec06d8f1e80a3171c34a869104ae09ac35385a300a201f470b82671aa901f61d780e10bde353c44180551dd9014656180db01a6372c6c986210c8e014403e8ab701820e7c51281af0cc51a9e3538df901c23532353c0db0d37034c6c546918d22096c12e8d5901b6372a34ac211040a1a4434980db1be609ac6f846939e0209ac22246918d1a036c6a6825f1bf91a366c5825f1e411a2e345868c8d1f1b04355868f0d1a06346f5468f8d561b0434580db031a3b5a346ce1901c2356a345c0db01a6373212bc25701a6038470146898026491a340c077171d19fe28c900e8cfb14648cd42e785ce24822fac03b0be90a5e07d834d052d19ee94584808ceb40dc52e466fa28a3f62336c36913e119a62ad8665897a325a2efc4bd097e177c91542238182088a032c06501a1198e2e889a883d307a409d80228cbf1bd42da46578c8e18c22c1c58316e90ed6093805b063e0ed45ab465393d627ca328c99908b6265a325c9d300b6272229eca770a7a2a122afc55f14990ace1598b948c93276c02d89e48c8b29ec544836914e918d64cc899d06d2265a318c5350ee518a631484138826291a314c629259a2c7c1a0807913ad18a62e889c48c4b29445bd83411669106e5ab841b1491188e1a08b3888370d0459643898c7e191c5f441bb85b606ea003c0ab0836108402383890afe001a30ec61d18f1187e60e861d881e17722c0c5811ff5186e31a874886db1bd43a0836c8c33382c466460193be))) (q (q (ReplayFast.packedGroup 6 0x12f403a85910006113c52e42b9804e23e447b847b0a7600543c08565031a060c0c582b914b201d4001844f14ba0f9c33c812d0ce20bb422e86cd0faa08ec1c342b989d629943a0929d14be08ec07b8377049e051c15c424588f6009c00a8781048a46ac3e385dd097a16441cb836393ce2e3c5d1807506c5091623d86f50a76009c00a87810aca062c59c838b072e241416d89c5024e05a459590fb15d609145504397992a271409385ed16622cac243853300ea0db47e283a500050e2e94e89c509d6049c2f68377166105be09387410dea3d7c0b788c718fd0e1e0018d2301c633421bbc6f50a8e14cc8bd85e106d90d8e2278cf6833f2044426802b90860ba2013c02700561dfc3c08b7e805700ac0138781033e0d8c3ed847b08ea029c17ac74105ea16521b1c19f004e00543c091ab13a608b45a3419f8056009c00a87810ace06b40cf836194a60bd63a0834116a60b0e8ed90f8833f06b40c681b113a6067c52942c19ec2369c0708d1a833f0d041608127168e0a848b08075103234746638fe301ae067a160c12704230d0415091610c2a206432d8fe32196067c0608b5e8057009c3c08b7c804f00ac01380a7004e05dc01591ab002a1dfc16082c30422010c4eb82f506bf256c0734211a35611ec2ee821104ae0a0c19d89d7063e0d5440d8d1505ea1b64000874c85eb08b45e742c38582009c0bb802b23560054161847b08ea010c17a83f1045a2d02021c53b00850bd63a082f513920d7c21b833b0f12170a17ac74113920bd41afc2fd14050bd637a8417070d0b0e12b833b2286238441186a904ad0b0601591ab002a0b02021c12100860652160c2a113aa33b403a8b48849b41fc57d4027805646ac00a877f004e1f6c27c811520ee3eb423d84750d6a059c0b28f3f069a1fd4813801f026a0b4412a81c78a9632b40e3804f236d009e015877f002a02c48d58027134a29d4116c2a120f9009e015877f002a009c05891ab0a7609742ee84ed0242241423d84750d764cbc02182db05aa002c0ca824d01460a84209822d19b109764c983f11499009e05f8a21063e009a05fca55054223544ea4027a356154c5108a9317ba0ed423d8061017e009a07ec535169900ae2b387db005503de26e86d90a661262015c1ad0055039e18f849f103a41a443d881b1a2a17cc27586d90a66336c3e9824f12ae1d34979849501fa1bdc3798743211e190c1e4402b805602f40c585650ace1dfc073825d14ae02f407380f702230a840728b8081cf039c03e89d681cf28844d182a106820b0c877402b8056159c00a877f01ce097452b80f7863e154c1da812709d60a8424f80511036207403980750be641a44ae8ab31696183c1ed811106ce03dc5b6425d8316159415080e481cf06342a9807d134a016c1508b5723ca282c060825d19b101f6150898d132500ae0c5818d0aca159c00a877f0aa601f4015869f01ce0a840728a9300a20ed42d6825d9c0e03846a940e591aa0392073ca2113460a8402d834113fe0d5c8d0881914120304161407d8bc2275418f82a106b6207443d90691f7e12d437a908f196a16dc5ee402b8316129c32d802b05422e0418f835b10321d74072402b9442268c1508614802b1e0400a8b3700561b04073807c846b27a44f3843713bd0816533805b173507d6324899481b714ec65c818d0a3501f600a802b0d6e1dfc13782af040a01f406d8b3a80fb46ac2e8807c81b7081400a82af005609bc13c86c10d6e1dfc2b2818d16722a8419080730dea07d416a82d1120a0e0c06d80b50836107c1b38387166107d60fa8cc8840b1b0400a82038fb62712053c4f9084a0b4c8e9401580561b043bf8781002a029c073c27904ad034618382c90491029e3ed80bd05320abc5bf80a70e820344073831b155d039e068835b103220747f190690b16039a0fac3611a25039e17d8fcd145a28ba068c9a106820d5c40c8fe3200212bc0cf40a795ce2a3c50f80730581009e5ee8a2100ea33dc227845b17fa32e45ab40158efe0a6435e86c100560abc13c82570d6e02f43ed825d040a14ec00a8a33134a245418e807301ce13ac1ad8003015e02d440e8a7b20d2146c210802703ea029c52184f50276080a00ac77f05321af4360802b055e09e412b86b70fb60974102853b0aa602c402d8565031a2d5c28d8421014e034400a80170406275c11a8050840b1f6c09883410dea08144c9831d09d60fc42da82e5997a293212ec25d15d22a4c510807300a10b0e1a0914c84bb08144008a5484af14ec0d684a9098215aa015c2af0055093e2999366842314ec0d6913f0ad503de36c85330929039637a84eb063e16d41ad86d3103a21ec7f6824e80a313ac18f812705e900ae36086bd0d6e1aac14c877f0f0200ac07287db00a215940d680f7155e08165118211156503de3ed8051000606b414c855301ee081412b8ca505860974538845b14ed097612e82c186360b02161cbdb08b62fb2160c12706820d5c40e906905c90976329845b13f9095e001825706be29fc2278a7084af2f6c2278bfa840b01440d687db0532154c18e835b0006206440d881d2002345443d906903ea3294102865111ae29d4539865714d1081602d83b516ae4b3c4ff41f5863a0d6c40e90ed0fb6081416081f51505081618e835b103a41a48768257040a282c86789f681ef) (ReplayFast.packedGroup 6 0xe640e289c887331954135863d055a118469f8e4724e6052c1588333243d09ae5a6853316ae1d040af88b1103634542e4415f8682292207fc655094614ec8e283f504d6057c32a839902ee14ec156907f07d6105c68589d701fe09444df441793ee09444dd43eb8c7a0e7c01984171d990e6650082a304a241fc4de4359908e26120afc4f7055a057c685835913ad057e4e4863d0886105c76683eb02be485440d85970fea0d5a16bc0d31bd109ae135863d0a760fd4221865505460e6498a81910f9509ae32a82ad08262cf431f8e9905620ccc308931903220b64124826b05ad104e03a863f19f51046156807519da0e5c678438b8efa00b400a838b035a10021c5d30f094614ec8e283f508860e2c50789fb21f20bf44688a05108e342c33689848717100420883110715104698786550822191c87c88d310463adc1ad8333052110465f48d430715100631283ffa2c24c3c40d8d1521f22d421f6c4552325008603a802119f603e420a819487d7210c68a885a87972d1c94e8b68879328745eb82a10252434484743bf933e02c450c433f87ce11b47618cb907ea1d8c02b42ff993e0cfc17f43bb8cba11543a943af8c7a18c21d6c1b11f710e96150825086df2bbc07f8af086b3272c07f89c884d32724458863d1036345431841a78fea069c521402d805a06c400a91c5114909361aa8819212e2bea10ac4551fa104d62c5810316bd00b613489d5005a04d41b7824c815f06b42ec859f06aa207c3da8b270a760ab410a8bd909ea15ac22181ad069612a45918eaf1d22134c05e827d01d61de416980af214d093600a853b035a0fd4221878309ee0ab4126835917fa342c7618bdd17de01d4676880d0c8233ea1acc35906220e921acc2ad035a0d6c40e881f20d21ed41d690d717ba12ac1ac908e875b0ab429d81ad07ea110c1cc8bee874b41fc59443998c82195490f9273072f0ccc158424d872e0c441264397835a14ec1068b611a160ab41ad881d103e41a43da8b4900ea423c0768359824a0d62106c20d073220641cb88b08733040c1cbc33b0f122bea1c5d07f15ed09a6016826906df1df45be432d80ea33ea176c4c3213909a65c0801513aa04d429d826907ea0b3e1568a55024e0d04080877111622d842838511103611b4421913c84d300543c189d5026a00de2b3818d030600dc5aa81c588c2195416740378a76152c27b82a3006e0c4418d8a5515f62ac408086150e06058c5b0865b2212427426184da806f295409383410202185401b8b610cb6432c5a44135802a2de206dc4f701b627fc32a85e513460d0450d82a308c202d41ab92731032206c40f82b1212e1ffc45189c304d20dbc19681c50bc2481a06dc9a314360a8c29d854b02021854504865b08da0f9c761855b01b60634261862b03a500b600a81350caa091438887830a96154c5bc89d505da0ddc0bb802d05f213b40908f9f14720e163b28fd3253100b62ec8177063e13ac151853b005a0d6c40d881d21da41a40a68bc516222f3423086410b720c2c2498fba805b17640bb831f09d60a8c29d854b09ea342c2b5844306b6206c40f88430f6a0e1c37c83850616178407c8195015e03ac05e81a11646131c945876500590e1e5898b191636190405a83e50a6210021bbc31f054629e42308641016a0d6c90f881b058e0b5416988431d523b9c71a83bf07fd09162a98567031a06b412282ed14f20c0e23082cf8c820b3a176c05b16a90916546805b17cd08964ff805b1345053618f8244826b005409a8121131e16a40b381ad02ee17742088a38826b04d429c8015029a06b486b8c9513aa0c7c5bc82a306b620748769069044a09162f1807508ce12b2112c5d916f20a8c0bb897d16220c2c07c8195017204e20a6c015029a435c0b3c16713a9053609a8539002a152c2b38565031a060c4ea82a102ce0c7c1ad881d20d221ec40c81551fc6071c1128a8d121e2444543848b090e28c40a68a8122121604246414d9222243c2a2814d14821fe4192834703c2131c2689063039e0f7c15f84db0bfe1572112cb7921aa2d8422a9194838f0e34258830307bd06de09287f882cf2de41128a54826b00543888782814f264c4e881011395009e0538b90802b1e040138b37004e1dfc00a8b3a814f0f2c42c88cd26ea093a00ac027002a1e040db87db036211ec23a86b5014e06c407a90270aa608d400f81b109f203d408a8fad1662059c0b28f3f0db204d416a82d1038e3bea11acae114c906de01382450efe08d417684eb02ee1d7c0d6837700861d045958b3123521b6412788d1119a212c43d81b71f5e2c021bbc027171e2e6403a845b016a000c23a8ba3006a010c5d540358a6200d2176c9e713b6191c31888c711a24004423914305d20cec4ee847504ad08d60d6847b04ae177419d823508f6095c19d81ad0f8e12f42ee875f05da1d048a188d91a2a093c5c3807508f61644250800285db2e3c03a847b0b22000c2278ba2848b009c3c08553048a07d41768a6514b6191c31888c711a223348008847109621ec8a182e90676297423a8ca7146e0ddc8d585dd14b20f2c52f4377804e299437a853509d600543c0856503160ddc48285d307760c84512437794ca13ac37a8a5f047603dc1e587d314b2051c1bb42ed8aa60ae602d8b2c848b11ec0138245132a0ae48d587c714b2)) (q (ReplayFast.packedGroup 6 0x9b413c8fd9098e134c2498262809b002459d8049069a00543c18009009a159c0c1818d0a76128c381833b054a128413682b1028218e42eb8231087a0b6c8234141854a13dc2a584a707fa19542228493045a119c261814f17090136024834d002a1e0c29d800907ea01341d6853b028229944f380d10caa175c0b181912631050631f814082c7065425683cf04da3d720a0c4430e0613dc21f82730562058c0a084151d6d050629d854b032a487c165850b09b5013600a853b07ea01241a687830012061438183ad09ee128c0268a6513ce034432a85d72631034686b846d171e01845d1404d8a42110c19d854b0c7e4cac32a840f21ae11b402682a5087e07341fe82b102822e7406885e108990736236801f02f2061c0c282a5087e0ff41588969039a0e42024c53b001200542a5821d035a05dc0ef825709522c8c2b084c709a61e0c2498049035a064404d83eb12ee25d44f39145263202e42eb43eb835a261a024c257088606b459184a907d625dc0d6853b018e0124137843e809305dc0ca8231037a01248a2446b99e211ac6b844ad832a0b641184445995234ac6dc822f09b6034c2de8e0d04ea092210ec0150f0611140c1818d0aca159c29d8009095a087469480e11b6d12b62a582a509420ac418b863f094e12b4257c2a9167512b6381918902c6131c26d4317862e2efa253cf811a5a03846dd44a19a323d6c0708da4893309bc1184493845e455c26d444580122cec00a8783094600543c1844500123abc246c53b07ea110c27b829905522cc418b863f0a661dcc46788a30d3a17842cb82cd046e0c02226c63f0a66012c7e54449891217aa18bc62314c90aa618b82a8888b14ec00a843f07e90f3e0c883ce887f110c15292d2887b15cc118442d8a8a20d220dd0630592481a1f6c5a916550fae31f921e879f0b6499843b18caa187c16e861c874301d453842a9994e28da0f6caeb165610b459741c78a660ec2097c33d025e010e31f82a311621dc42839364805b0c6c2cd4021869a3b02004c02d002a00843c180430012159c2b281c7030606b40c688a513a618fc156853b0aa6264c325822d139611540e789cd09ba1b642dc874d055226dc46789a711461fe4226869d09a23f844e341cf931e32dc2d483670da6271c1e7874c838f06d40c58183035a063431f81cf063e467c40d8d150e9a1b4c3ea863f063e467c40d8d150e9a1b6440e887b103205547f181ad0a76107c52681c70c5a049c5a6822d07da2d620e7c63f055a06d429d854b14a62d1c1f58b690a660e841168b5f08aa030400181ed085e01cc32d8aaf064a1fe40f09103098e073c26d867e874319541d043eb89124dbc2d48ff107430c0c5a94009808600b400a802100120e163c183a1114a18fc1f5841a85f305dc29d854b05f213b40908f9f070a06521f5c1771922152c47288e3136e170c05083eb1399106e45289d287432294075c9d30162264a004c043074200b400a80210f0614ec2a5863f0012435c20d841f02ee01d40da8c1119f6105426d81950b0a047409c4009855a195474c834b04ae2c8c22180bd04de00246bc80eb03221ed498a881f233d105e090861f08210e86021802d002a008420b841b074110a616982cb20c510965388a6d11f6039a1d0c63f21ae107c03a8cfb1276184c8268cf919fe178c5298b69036a01d4274844308da103c67a83a116be124c8d8441f96822d1c49580e68837048430f863f0821105e29d86550c7e33ec03a8411082e110c230856b09ea2cf220bc417016223c40738a4c882f2d1c5298b531a162d7c17482fd018245e44204411824232dc16a93188087005401088a5008627421f5c4ed02423e7c3b29298808700b400a80210f06154c02185670aca06340d6818301fe0e2c1e4cb77128e039c5b3438b8a7608b400f854b091232dc9b784db05aa1b9c16d84210cfe02ac118831f0622262c85b8af681ff2ddc5a8805b14a1010e016801500421e0c07f817719222bdc09483110086435c176849f103a41a48478bd3179625ec07342ed8a7604844c78f590bb9010e0bb8c9115ee0c4432a804305da110c1a5825685db127c40d88431a2a249c5f28b4d12fe039a021c53b024232dc021837b032a0b549818001263103fe00a802101332ddc0588a50804314ec01680150a961df425180ff013200842b381b1031a06b40c1822d00ca0e640da8b4b02e225745b18455000601cc559833320a6053c1ba84cf09860e5482284db0dca1572116c54b07ce146c0e9862705da18aa010c4f70a760fd486b8ec3004208b48e284a30716275a125c177034212a4143827904950e2e3a089cd139618fc1c5422da0fe08b45a58afd06221042116c7410e5a2bc457692fb0cba08b404e8cfc804347140108065814e275a010c4a307320ab452b8b4b16c613a403a8411045a18fc41d80c1061a0c4415880210bc2335457e81e102f6019438180d087331d0431f82fb149a292c1c5c5330b960eea17dc741055a0d0409387711162141c886409981fe1df40168015071606c44e8838b035a18949878b7b035a0a841ab80991032196c7f18a5105f602f40608ca516b90e2e27b91c521ae3b0c4e8853b07ea110c98781c520fe2bdc188872d0791071631282a106ae20645ae839b14a103fe251877d005a00541c580ff0ace06c40c681ad0316) (q (ReplayFast.packedGroup 6 0x2e54530805b176a1df45dc87410c62231c4689001108e3fa41748af7173e0eb468589e3065a2e2a010c015009a195400485d700424a5c158855300121df400a85d700460c3404f81f52632015c1a3842880cf08d45dd4057966e0c645754021809a14ec0118009002a0fd43c180571a16471425186550bae00840698067171e0cb44f340d397220cb44f440678caa175c18680d326324a5c0c882cb0562019c83140d393b2276c4ef80b5075e41d41f94021895e008202bc6550bae0c342408057138a4a5c158830d2632034c7608429095d015e32a85d702ca3f5494b82b1208a18443d08c62809b01343be80230012005427b8ec321ae015c59a91a916720a948e289c502ee14ec1fa844309ee0c342a593750c7e07b45c88b0b174a01d4274831510762b142f0824b098e134c249873905ba4c62070c177003e13dc29d830d0a9612a459184c709a6124c98c9297021e02744bc818912d1015e59a91c509ee3b0c86b80e1138a0a9402b833b017302e431f8b3b07fa2cba069c33b061a4c6494b81910399015e15287030a760fd4221830d01a60c5c31f80f1252e015c27b853b0a96316c24d8185092503c6251848d16750386257834d138a034e6798075165502e65df8a6501e22e8a026c023061a00543c1804d01720df41768cb70a4e1b9c25d40b9802a0134452800901c2435c011830d01722edc4f18ba717160c8436c8075157e33fc16d8589240d02e600a88a501c2435c3c1804d0bb20024011830d0172034c49d8613209a058c1a3817c82c70a940b1417d88360ac20b1ce9d0e2e3a5a069c009002a435c0708783009a17640b1863f00460d1c0694163971e29942f181b500a611b45d140d3861a4c641658301046e4a5a026c01500120384011804d002a002401180e1114a034c3c190d70a7605dc024833f192a271418c8b0915fe2c0c31f82a50bc601d441d404d914a034c86b8163138a0c64026863f1611058e45280d30172058c18c904d16122c1457f86d924c9034e06989e282c702e418c8b0908262bfa05cc9e7054a18fc05c414f8cb6006a070c009166d034e18c8af681a34bb418040cb826e42b2050c4f923a5015e0a58cec809b0ec42084023801200540118b34809305dc0d680a0804701340bb81ad0046028400482a50046027c02489e7009a06b42ec8b0902521df45dd86f902ee14ec00a854b1756032c32a85d700ad032e86b833f171e10b45d14049809a05dc0d680230092028617682f880930024152863f009a008c0d685d902ee027c3be853b002a152c05080490caa015e0658195252e0b4c16c849901a5012600480230efa027c02681ad0bb218fc05082a502ee14ec00a854b21ae0cfc00f8049019605dc0d6853b082a103412b856b0eca015a050c9e513be02844dc404982ee0654169811d08d6034c158827503820122026c047002a0024011877d013e01340c6818701c214ec2a98bbb14ca279c11a90d701a20cfc1b140e1801201340c3818d0046027c3be80150aa618fc07082ed076210440fa40e1801218fc152804d031a008c04f877d002a152c05c80cb0caa105486b81b51655032e0c8818d26320b446358e9919f632b41588227047e01cc0ee404d80461df40048015009a159c2b28b39054a062c31f80cb0caa129c0b1830305aa0ac45cb87d5064a2cc40508b008197027c0c189c5036a062c29d822d01960ac429d822d003e18fc2a58b2b253a2cdc07082d5058e08fc192901f07b60f7c1ba84c3072a136c2ae896d01422482070c63f094e41342228455173a1b646de80e11a5d032e31f82a50a96077c250816305aa112426d822f0b760f6c5c68b85170e115436c8f6e809b008c3be8009002a027c2a9804d01962eec53289e7046a435c06881b5171d032e29d82d3032a0b543ea82d1054a18fc05c80cb21ae195494b82b1047e089c0f8814e819718fc16880cb05620c940a08aeb01422cda0a0cba911b62e1a065c2a502823a6205cc55313ca07d430090d70e9a276446784670bc61dd2026c09f0aa611ac069827d009a2eec53289e7046a435c0688cb906c5013604f846b01a609bc29d863f138a013432a84ad030a4c62026c46b01a609bc20b8263209a17b475c4049830a0b642568a990491008e01180478012005459a4023802a013410e80490e5e00241188397035a14ec1fa8415032205dc2a58333058e0b440b8829102fa008c1488fd9098e32b41714023835a14ec1fa80cf00460cec14381fd15862b1455c863f07f9008e06780cb013612a414280230172011c33d4231809a06b429d804902ee0b4c0ca421d802a1e0a102c205177907de52d82b9172d077e64c8c1501c2309a0eec001029d0736760806799f635e413c82d6809b012400a8783001201340c6853b07ea1054033414f9cba33ec76e82b71ce5019e29d83f5054a4714199806705623a62026c009054a012400a87830e5e1c940268567029e0ca419982b1095e0b020b1cf6d03ba36b2026c04d029f0ca41a6404d8a76013419982d105a60ac40ca81419182082a026c53b0a9613dc152804c815307dc16b8d7880cf175c31f8a6501a2279a026c32906660b4416982b107c606548538521015218cc2c385db00ce0aa40fe8ac480930054024804d0f0614ec0d6814107e9034e6788d7101a637820a0c1ad09ee05dc29d854b087e) (ReplayFast.packedGroup 6 0x1b45b6853301e211b4238865522ba04343238ecd154e19141b48127163e010c5eb409d8a760fd4221871100160e7c86b83c707a619541c482a100733b3476e92730b420ac4119809d03e2397477280390b8e072c94685f0823b00dc04787830946005c08e817b8a662db208ec183035a06342b38037011e1e0c25180170a76000c03680f1045a043432a830316f504361358be881e3295c5bd8b63055a18fc05dc0c108aa008c3d787b122f24192047c77f0f02005c04781b109f21f1c5ab800300321f6c0ae86b508ea03d4036805d215e02ec1a680f1180a02c454440f18fea03c47c78bda81e3137436c80b10542069a05dcc0f17ba301c0788bfc816f14ec0d6875f0015023e00180170f021dfc02e8a5716fe1dfc03689d705420142041cb7f06be275a01bcb81002f1d5401b811d002e02dc002c54b000614ec27c81b10f06342c83b834d0fea3b0c4568115021a0cd432a84c709a2134c02f8005032a05ec04d83830426020c158808e81370b6c0c2408f811e0a8401f8da71eca099c7844005807602ec8be809b1f9218bc9908005030b30dc39c40b7806e045401b87db0006005c05b848107a601fc0428089003e1d543c1811d036240ac3fa834d001306c427c88ad021a0cd432a82b109a646dc0048738816f1d5400b811d006e028e0d890d7003e1e0c27c853b0006152c45690af022a128c0868335098e134c02f834d17e2028c01d8187016e32b41c88c9d0b1a06fc7eb829681471e0c456805f021a045400f81950a4a05ec0518423080a16041628185056208a410d8365052d061600f828505260a3410d8c16802f005c08e8781006e4ad43ed847b08ea1d5400c800300da0bd40b1ca8f17b22fac5fc82231805042e099848f021613543928c18823b00dc3aa811d0eaa1e0402e411d920e1e0a053c47306ad00de08e8163006e06143aa878313260d0427b853b014e27441348ec308da06460c68183045906163aa81630f06128c01b84f7023a14ec00181850ad6064c1a080ad08da06420c9ca51073218fc2368d0b0caa05742af8ecc830b1d540b18783094600dc08e853b0ace06340c18185068202b4116819187fe0bec31e826a815b049c1a08399015a2d720c2ca51073208b432a8303149105f65b0810114a900de0b187550f06275427b811d0a762de401b82cf0ad500de08e81630eaa1e0c4ea803716f1058e08e81630f02005c4e980170f0214ec001817d030a11d42b584bd0b220d820c2d1ab03090626060844f1bc905f600b87810a76000c2b3818d02fa06441b0806387ce062420e8063233106460be818d002e1e0429d839306c2062628d869f0ab505f600180170f0205f40c2c7410b1645845af88191fc6055480087590de212d40c2898f017246620c2c41f1a82294a0bec2f50e82162c8b0881920021d6425a821114a5058e3c0801716f9047608e80030a7606b400591ab1a16435c0be87550f06058c2f28c9f0946236468a801482fb04743a080030a7606b400591ab1a16435c3968163a3520dbc57b411d835a14ec001800b2356342c4ea8b79041a2d82015d105103500663ed84f90a76000c96e8c451a120f1c42b9134802f005c0d887db09f200643888755000601b4857878301ea1fd43e38475204e04740589143086e236453e802b169904763aa87f50aa6043c02d824d06262c4a087ca8714e629e454080f189ba02d401a4017802e1d5438887830032028405f80b104b9005e3aa853b0a96060c0b8818b031a15942b38019000602fc070936f1a1200640708cb70dce0b6c36985a7066e263c3a081190dea1c443aa853b000603c48a181311f9a1c9c67288d9053214d468a874d0c72043c048808d077a470c00b80b908424a9c1f483d6821f16a41e68199258e26f2078c33b0fea0c04831876722ce07a2070c0cf01a70a8409840cf8682097205cc05f00c63f72054c341086d0066388875500b9002e0bb800b0032289a02ec177035a14ec001854b0f0605c48d5800b09f204cc08a8192801705dc51386890016005c02e866e80af438402b40a189da17743e38537037613b40018d0908fa1b0435d83bd01220b4c8e1405786aa125c7e640478546118405a835710ba03ba011c45510f900863a685e308ce186200ac74121f2033a004c2db04a9000e0238021031606b40c681b10ace008c004801500ae1df4001855303ea19542eb830301422e5c22a80a9063208641c98b010d063cbc21c400380ae1df401085670046002400a81b1138a06d459c83ed036206340c1853b045a27140c5863f017241342f68b2f08aa000c0a58e488173028422a8b2e815311842338b82814334fc0a58e4680af015c00a8021031a159c004865506062cb202bc0150f0600840c58183035a06340d885650ace14ec0118009045a14ec2a580570e062714186804d062e18fc33a84550006052c62684931c8d015e257804d854a02e2010c02300120054026802100ae0c3405085d70caa27140549319023a02d44b28138819f1dcc2998b4c80af0024011830d00420284026801500ae2e544f180b501530c342eb8655263206446bc40578012008c18680210142013400a85d70caa1e0c4e2931903220b6402b80cf0151015e2eb8655252e0ac4186931905b214ec1fa848101c218442a640218012013429d80150aa6175c32a8021176e))))) (q (q (q (ReplayFast.packedGroup 6 0x22024c01f01f64454085828b04f247a42c2859312e2193c15a4039804a1f6c45286b501ea000c011815d000a154c02e90af00ce0d342578b3116563e3c5964025804200144e24023800a0084011809f1389008e012819700460014010878309ee017c05189c4804b008c0108005000600e404f8115114a04140124039811e2652012c023000a0084001878309ee017c012804b120e023a012c9e703922992011c005004211ec10140218042009401c80050a76000c03685530caa175c040848909da128c0908cb7131e34246428783077a1b4c1e380490e9a177446888cd0f6e028415982a5015e008c5cb89651726200c1d48b008143001453080af14b5020601c8025000a0084001806d01021df49ba85d7010e1d4446887b7165a02d459a82a508c203ba043c53301f9020601c8025000a008400185530f06020415c8005166d02060a2806d010e02045d340878bae195403682a5010e296c11d8461016a4a543d880ee810f14ec0d685d900163a64158823d0452021c1a58eb71ce604e41738ec081032ed45308ef1035a176457b40218006051404780250072001403680210efa13dc251805f0096013659a801b854a013433a8455112a006a025ca6114ce297c52e863f0a66012c1dd405f81323b0a010c005004a051429d800300da1e0c01084ed024232dc04e86d30e162cdc6598aea8043001459b808108da159c2218003028a00840508091007200943c18005011e14ec036854b0176131c02f8a27233202342928527030e05e401f842306a6050c49d904d0c26082c59582992206196c00d8b9f01662e72040c003028a00840508091007200943c180050a7601b4040856b098202ee05d8ba70ff2050205dc4eb024e1b64778806311a223340ec883f10f6054c18680bb076642b457f40bba15a2bda040c005004a00e4001806d0101028600280250072000c03690d70103026459886d900c623443db8b35165e0a9401140638e9a18fc59a4021800a000c0a2808f004a00e45308a630c7e018c65b898f0b521b4c1b3802114b1018e53184eb11f223dc11d8a5f0e9a14cc46888cd107e212c43d849507663ebc658836714b228dc51284770276020404388b6804b000c0a280b70f0200142a9802503ee291402d8b36804b00140018145016e1dfc01c853b00da018c65b898f01420cdc2d385a90da60b6c8cc818d01222cec2768781004a2cdc0b4816f20de2baa012c781028a298c6598a37055e418c012839c80c711ec3bf8039000a4dd40018145016e1e0459d806323561f1c0488689097a12fc260859101ee32740a380bb1661051e5c68189174102ee0d786d9063205bc575833b2311018e00280390f021dfc0018145016e11ec59d93750a7615940c680bb00c6049608e80f78a8e298c52c8a5f14ba13ac37a80f7035e093c243838f028e20ca05dd37501760476598810da6ea137c2998b370bda0aec84d816f06da0c341908aeb067617845509063055e078416482468177151c531823b14be13ac37a848701ee06bc299824f028e0bdc46388d110c217844258fb2817329945df8ba30cba0a9400d40af8ace0634181409988da14ec0c8408f8a7606b486b800a80732ce4002c553000a1df404f8039015e02e405d8099011e0e1432a8567031a0c0c4e440bb844a287a05cc0b9015e02641568039000a1df4001806d01762d4c23080b501de1ec442188fe81770ab418f8051233e207443d9069083212d44ab87d305c902e6002877d16fa023c057865501320ab401c800300da01441228376815f02bc002809f0efa274c0478099000a1df404f89d5070a063429d8567030608b4156800300da02e44e584550182008c31f87af0f62073c8bc8d15049e273205cc005013e00e44c940af81320ab401c8005013e1df4047853b000601b405790d7012202e405d863f021a294c0938043083e0cec1f784670e160c940f287f9144e13042938ec31126053c5af410d8072001404f877d011e14ec00184ed02420ec404e87690e160fbc76040bb81620c7c8cf881d10f643b4834814d0832255c65e84248173059c5be40af81320ab401c8005013e1df4047853b000601b42b38565031a060c0c5822d015e02e431f80ff11620fbc385809d14a62da45af8533017503fe156881f0f6a294c0118b5e81730ab418f8051233e207443d90690f3e122c20c8125096a255c3e986d3196e28ec3fc8a2a815f2df4156831f00a2467c40e887b20d21e7c2458419148206dc518409d9a124a7405c808c8133023c01c80050efa154c07f809d007200143be808f013102760478005013e27440c1818d0aca159c0478005013e1df41c58036807302740d680030a76001404f800b073e0a8c04790d70caa012427a856b07a60f1c2218d0b0efa02bc31f838524e600e4158831f047a487a057c1ad0bb205dc04f877d021a02bc50f8a131412270c4ff853107ca0c4c66588490d0902be04f81ad02ee1764086877d000601b445880af1036207442190690f3e0e1a086c33b034a02f45b08b5516d60f9429883a6813b023c002809f0efa012401bcb790792274200bc21701f5001604780030f06005c3ed81b1120e42bc08a8005115a1fd41a6801f00be00dc2408089010a0f4c0044037811e1e0c00b8907000a028a00bc003002e023c3c18037023a027429d83f50946) (ReplayFast.packedGroup 6 0x26844cb899f133611ec92f8873089e230c0c68dcf133a1b647cd82d5059a0b6c7c28f23054216bc12d8f71264609b47a8402380721102010c01b000600940108c0d052a110c2368a1d133e28141a08aa48043000c00d802f004611b446180211436287450c80a9141d008e00d80030046230c01cc47b13a1008e00d802f0046281c5048a0b0152280a011c01b005e000c0128023006e11ec50d8a1d1432189421b8a0e806f113c060853900063ef42b7805f1c3a063403b929104ea09bc13c827d1e623d447c88f99033a02144ea402f800600944d089a3134a267c23d88c304b900962208e39035a05dc23d84c109da13dc0d18a1b143a283c02a8a188047000c7de89f713e20a5423d89f3118611044f78997068210dc4fa401b800600e4606846d004600dc0128fbd005e006c380807509d213dc001805d0bc20a9401d806f165d00ee52e833114c9006e0018fbd004a00dc0118039181a11b401780750886006c05c402f800630342218a59171e2e140178b910e02413c44e8003181a110c02e85e11f9500be060802e8073009401b8023007201d42338041007a019c27486870a72000c7de854b054a18fc024804d09124aa4276837d0246048401d818309b61d1c6a4809d1e2a0232026c46700ea2cdc00c85e3173a3f2c7c688a08093298c1048a5c808314e40018fbd08da0f9c2b788c31a8a063420e804105d500f60128037004600e459c807500371a1c31f803d0036012a01ec5390006152c24492a906fa32dc01d818d0306136c37382db0c360d7201cc0031f7a2caa011c0031c7213040bb81ad034606840478025007201d413c80228073000c71c84c102ee06b40d080bd034611042368037004a3ef45c2803906962e4201cc215113a0eec5c74037807200dc012803d00a61c040018c0d08da0ab4030812700920134186801f16c224dc609833b008501860018c0d08da295402e85e1149601d427482ad0661017638084f7000608ac16a873a80a701d40018c0d08da014c34384a300ba02b40bd80f080bb05f45c040538006303423684a314aa0e6452b403d8072009401b803d0006303423684431f7a014c09382ad09462d245a08b3f0c7e010c29980c1067610bc32d83c480a7000c7de8a46807b000c606846d1f7a000c60684a316960e641674039807200dc01e8024809b01d427490e9233d00f6004846700ea0ab4001803d16fe005c07f88b107de1c2c0268a52807b0ab42c58357014e206405e81350cca3f6a004c07509d20c7c00440398072009201dc0030a96230c95484ed0306062c1ee8407187100e6343853900063ef42a5803d16922d1c18f848925520df419b863f0306136c7c54037804a000c71c84c102ee06b4219402580063ef40128039007600dc5c58a61002e2e7c030801900a60c345da85e109ee477a00bc003002d00de01d8039004a00dc0018c0d08da3ef402e406f80c24144029405d8e02000c5a28a51054201245ae4045824e0cf40224037807614e4001854b006e1224954837d066e32dc0c6818309b60b6c5bb831f1b7e3e2c1338f188077000c0128039052a11ec92f818d1f7a21cc25f80031186075401d805d165601d4033805f17422e7477884031605017e060844f1a8a38743448c9c80bb297411d8a59089e3e6c03a8dcf1a8a4c5c16d868904a63c8c12d8f508077230c0ea803b007a0a84026c07500a22d7c024c0c1089e413c02e403d883e2d2201dc8c3007601d4525844f1b9e35140488689193a387415780d4807710945394039800600e4606846d08860a540128fbd038a2e2c5308075009900e6012803916f6009401c8625166a0a845bc813116ed00e60018fbd24be21cc01e84bd0b2200e41a681830a72152c0b8847b118600ec03a8049169500ee001925f031a11ec7de803b04f20abc0488ce11a8a035c669403b800621cc26084bf0972497c0c6847b11863ef42a5803b012207841928307213e0afc16492250bf2180c95b882f0b3101263a0841f01ee04345c340398072019c024806e80bb1ebc255403d80ba000c92f818d08f6230c7de803d00be01fc04a8081011201d459d8d450106113c5f940959f22111c6e1403d80ba000c92f818d08f6230c7de8021007a022459d808316d902263a08125010b033c2c5403d807a370a040c08501022e42042cb1f148d020608e8a5880ff14e433486a10a3501be5498c0f00322ff2033cbbb17460064532405d80063ef401c807500ba017c69a831700922e0202fc2af012101760018873098212fc92f818d08f63ef4010803b01221a2464e80dd007a0c5c8c487f4809302fc5be403d9f22038c7b4403b9a8a334c0718d2480732e3c5ee80bf17b100960018fbd035a023c220847b1c7213b427b84c102ee06840d1800305063404745807503722e2c5e98bd501ce2f2a011c2a51a4900860018c97097a164200cc38f089e151427581270182018402991750e2a025200bc6830cd10026233919f03f6178c241881c800b01bc179828902fd000e0118021000a14ec001855300121df404f81f511ce06b40bb8139007600f2004c023004a00243958018801300943ed81b109f2008c00280390f02002400b9077095e0d3432a85d71d8100262a58003000a008c01284f90fb606c401c87810112021429d8d0b07a60f04024801f00fe42bc08a834d095e)) (q (ReplayFast.packedGroup 6 0x12200cc9a314ca29cc547831f016a423200ac1ad000614ec849800b03aa19cc00b8019088601140238b61002a0122025c16300ea287a024c06713cd005640880c121b60052022c9a314e62a3c03a810e80330634001853b2126002c0ea8673002e15a425f804500922d840258a130032300a025c3e508b614c41b4804b07f6413c420404b8c7219dc36487770d8641046e2825f04da3d2a024c0450a76000c84980478c5a2f62022c1ad14a9010605a8434807b00bc0054039841e0d6a013c00b002e000c01380390a7605d41ea8673007a01045c1403d81622f0c01e89fc805f14ec017856c8073000c29d856d0982002c00b8b550072440452d40398a7615b426081750ce64aa45a69101120229dc073899880430c7c01040278072002c00b8003004e19cc0208017165a005c4e4800b002e24d449982a1008a12cc57740418ce601044ed8b9700322e4c0ea8683172a4de494f8b00808319cc4e4803d80ea0a840288b5280771f242fb82d5058e407a01cc017001600e402e80030ce6303427b803b12ce25945c189db1bbe18441e9847f0bae2adc14882b100e6348201dcb5509ee2cf4305861108fe0a8415885751ef100e60058017000600e45a6853703760cdc3398183031a272459688c3088614dc276854b16a62cf418f83231b7e3c642528267243d00e600b80030ce627245aa8b53165a24c40734027802e06b4524401d81820e6c3d7801480371afc352801c802b02d40cd400b804e006c01e8003001613dc29d856d031a19cc00b80151442195401d4015807a00e400a80408073000c00584f70a7615b40c6801700710056001800b09ee30342218e390ce6005c023834109460052023c99f055a0ebc31e8251119e234c4c888a310461c0c34e905106b50106001800b09ee14ec2b681831c7219cc50d89a313ce0d0406d806d008d00f6001800b181a13dc29d856d031a19cc01e89e90066288201ec003181a11d429d909309ee110c71c8673007a01044ec8995033e2772020c003181a14ec27b856d031a00ca01ec9a313ce27d4504834101820e6c1c787af0c7641b43e281071365005632391db0029009e013801a807319540244033816a0a8401d86b91b65009e001800b09ee14ec2b6818d1c72303400b84a30066009c32a803c804f05148498027172200e45d6403380660102024c5d710bd010600b8655000600f601b803b816a175201bc0b51ba219045bc40338006002c27b9093006602d401b81f905520d346e14037828a174492940338016005c0018027804e0d343fa80b51b85009e27b870306520f4439d82a10bc21afc7ba8db307f23daa00dc01700362d34251800a80371244013801b001613dc00b80030ce638e44e48b57165a057c59e80870e8201d48b080571032206c18690011a2a1d6432c86f12321009e001801b004e005c00584f7000638e4019826b165900ce2008b94804f14ec849401b802e2d52005c0030ce6006c59b801b138a006c01980170006154c00588c32552110c0d6818b046a1f5460e93750a6a1b4c1b3874f06b22342005c01b0066033400b80030aa6002c01b8205177e38e427a8026801714ec52f8e39035a13d40059341170d00de00d8033019a005c0018531007600e45c78a59006e191c0d69308807714ec27a9093117238e40258b3880730da403a80b5004a45bc8f98d3a806f14ec8498b8f03b629642e0814b035a02dc6804033802e2cb2012c07506d2334c8ae8dc68037006c01289d2805701d486c402580362dfc00d801700060094015836116f900ae29d8e39035a13047d4800b0676340403a8bd91786173416140258a76005c00184f5117238e417a8b7c8037006c29d80170006154c0128b5700b6269471c81ad02ee13b427a8033154e3b42012c00313aa01f471c84c1054212a419d813080430a8471c802109821ed4254881f06d500862208e39035a110c26084a91fb202f41418430803714ec00b80030036230c95484ed131e4dbc0908337031a06b4996831f002e000c2a983b51b7e34c452b80df01c9006e001801700420c7c00b80030aa60ed4012801b005600dc48980e7151100de29d8003035a002c75d8d0105aa01d477786d9179d00ae29d8a9317ba06b4005934080370c7c0158741003500ae29d80bf0cce06b40bb80331da100962a98017076a000c27a83d51c72062c08880e114ad00862a98b57076a2d5452483f11c7213b45a6401b8056127a00bc0030ce6005c00d89c4802f005c00d8021004a000c606846d08860ab401b8701003e272c471904f10320d6c1ab830d0676304a01bc00309ee38e44c94025800613dc71c8c0d08da264c4e5810113ad005e00d89d300063ef400d8021004a005c4e38a15006e272c10385e3055a0e3c06087a30cb64de44db40379326000c71c81ad005f05dc26090e2804b008415686870036000c7de8025005e00dc01c803d0076281a01ec539000611b404c856e807728244c68a0a807314e44d089a3133611b41f388c3038e267201bc9f713ea265c4c689f2805f1a1c2138064804b008400d8003088238e40d6817708da130427681a3067600945038a09141610dc501402586760ab41ab833b1032040c4eb402383c6177a010c01b00420a544e840218042006c4e880030046005c7de8025138e11ec4618037139500960018fbd1346) (ReplayFast.packedGroup 6 0x14006401b80160014150800d13aa138c18f835b103220847f190551f5615646878fa11c5a141c00d812726ee014200dca8714f216a4539400d80062dca005cb39000b0034590800d000a176401b800b00062dc44e98af909ca0c4436a8bf6801b009c01b80050016000c006811514a600d45a9803110ee208c8b0802b0225003601380370a5e0014005800301d6294c949857b006a21b457c8b531a2a0aac3a886390c7e00040068b76800b009c29780370036063c0c6818b0356002c150803b129e25444e9803109ca21dc46288230f720cec24f830d06220c6c57c8aaf027e46740f390df057e02f4002845d11562d1c23c855c800b000c3c580048077009c01a800b16a500761a4813f21be05fc001801d0512127201bc00b166d00ce03a857700f5006e0058003031606340c7801b166e009c529803516a600c443b8823093e45841868113026e00ca01ac66b155100ce3858951129e01a401888771046458419d830903d622ec34190610a1a193409640319f5638b41e540278016003a00dc0030365003e0018b708017002c5908031003602c4007800b006e138c0198ff6803700dc00581150062003c522803512522494598801b09e64b746228b2d05aa0b341b9837f004d00d67fb886d1a2a1b6412780630a261cfc5758677246a1be419d80350ef100de0058031000600aa01acff710de21ec12087d301f20c348624031801606ac0078ff709c6002c0358a45006200ce437887b006a293496e86d3006500d6437887b0db200ce6158a348063002c007852f1fee21b468a8a4510ee208c00188bb064e0d1c454873f0fc24d9c16692dd027a28aa007c00b1642003a017c53f044100ae08a88bb20ee1c2c09b8327068e22a485384fd02ca17d41844027843642c2007c00b000600840078059149d003e005800311760d1c45490c10e7e0b3496e8aab16ca0a8418e853325a24d9a005c00f004e000c1a5800b1f522c8c26980a521721cfc29780010029002e007800b1fee21dc411802b005b170c24f402b831a003c2978027000622ec015873f002900ae0bb80c9003e0d2c00188bb0e1604ec09f817f179206a414081eb04ea47a483081d107c1003e01381770016000c1a580c9003e003c4e789411286047c0738b64801f009c0bb80c90016000c00789cf12822d6c18f80e7093e2d9440d881d108641a41748b4f003a16a457a80311685003e0c5802702ee032400f800b00061e2c00289cf1282250c5b78af509d6090c15180e7001216e45b28b430da6003a013c00b000606cc05880251fee21dc41180270b5e127a013c00b000606cc05880251fee21dc411802b004e21b468a852f0a9e22ec38585190a3e1cfc293824f002a000465680a51b12065460f812105a6459c515802d133900ae7fb887710460a8c1ad831f01d5009e48183be804b000c527401b9fee21b4421852f0049002e01080270a82006c4e28ff710da21bc68a887b20d2002c015801d82ee032400f834b0e1604fc5e4801c8037009c2a080211fee21b44378d1510f641a452289c5024e32d4550800b0cee0abc00d802b95d641ac3fd8faf02a22cac59886d304e1002e0318b350bda002c1f64013800202ac31c854118e632b46be842304ca099c74f8e63055e18da006c0ab0a82153c00188bb0e1634cc28f8d89014a32b4009800d183e108404586c101b1009e010852f1fee21b44218b2d004b191c05a845f23fe0052010c003166500760bb8003117604ec2ec817f061e1d140c681eb08ba41841c0867c80370d1c850401980ea119406240178c7e00564598ff6801f13bc1bc400b88ce01d443d90ed20d203141d94003804e003c0058647002e19540018ee9016a002c32380170caa000c266400b8a76000c339800b002e005495483d502ea00645db85d713ce2eac5c78bbb016a01d41f988390301006629d800b002a05d45be8003002a0f5400b867302ce19cc01089d4802b063400b8655000600da007c0030a76009c007856d09ae002c0ba92a9212607543398017003214d400d801517522e845c689e506d201d405a883c802b191c001800f07ee110c29d800b02ea4aa48498553016a0054595805b03de451c52f401b8a7605d484981d50ce6006c058802a803714d429d909303aa006c29d856d09ae05d49548673016a00bc29e8a71134229fc1d0883c80370fdc221853b02ea4aa48498673006645bc017801b268218d44ce86d90039006e21289968033000c013800f0a76002c0ba92a9212607543398017002a011454f804b17b10056001803d001f002c0ea801f000606b400784f700ba303400d803a801f006400a818b0016075400f80030a76424c3398017004a230c276936f131e4cbc2218367001e1c1419d80350c5a00ae0158b46806b2614420839b165d009600c818d000614ec849800b03aa19cc00b862d168e02d40158ba9004a2792015c0b50542274c01587af02aa20445af4019802a000c00c88c3196e263c22186d306ce00763238985108a233c3a64019800619cc29d9093035a0054523818d0016075400c801d134229fc54280b5074213a401a401d8066297c0208a5c8033000c29d9093035a291c0c680b508b6373a00ac18d031606b400581d5003e000c29d90930ce6005c00a88c309da0cdc9b7858f265e110c0078705067600640238b61003a))) (q (q (ReplayFast.packedGroup 6 0x2be2008c00516f60014005852f15fa0a8c00889d7003a2dfc251890716da1fd428e401d8a5e0c4c0ac401189ca0c44006d0cd17ed002e59a800500162cec3a0800d0a5e2bac31f8773118e40047f48a44801b2cec59a89070a5e18fc3b988d120aa3e8c4e2400b801600145228b3b166e4914575400b800a14bc59d8b3726ea2bac59a863f0dfe138c3b988c711a2400482a83a30eae15542ab8b2f0cb62cac2218fc0800b0014001802316e5001600287010046002c00180110ef6128c4a1894516ca1f344e784df04f600345278aab0536042400189cf15560c6c0938af5006e0cf40258b428023002c01180050006004400e89cf128a2dbc52784ff022a04bc57a8c810b9e063409b833509fe014a00ec0110016008c00280030946250c4a28b6f149e2d9409384df025e2bd400e80471556012418d8277008a2d0a008c0050046000c0088907139d00460018023000a128c5b2853300162dbc31f82a30e0203a41a5803b16b62bd422a831106b600e440d865b1a2a43d43bc400d8ef61c04199815b001a1834028901b05b6004415791c28047002c0028701094600c4013877b008225545b58a5512b2008c26c87cd1562275414d831b024e024c1a8881d20d2054c03c8037169101463bd870106661834011901b0a05012e1a8804580f243a2020c77b09461c042978041066a2f0480d86d320961cfc02684d909c22d02020c041008a238c4e688e509b23eac0118877134e208c14d8e7706b60cec1868ee2808b15ec949887710460114465810915290116084891f1236008a020c8f511e629343e689931f5621dc4118023007b232c51140238ef61c04199800d0c1a412c37491e10e0a1dbc01140278062001425187010016009c5bc895516d629544ac82a309b214ac73b8fab067605b443b8329104600741ad8ab10636275427f8115026e41dc02085ce804f00c4002800b0a5e128c3808027054200f45288949129a2d9c4e884d909fe0cd408a8e7706760cf457b813720ee173c00e80418612063411b804a807b14bc01382a109461c042a7863f00aa011401e84ff066a04540208c33026e41dc2e7818d00a10106097863f0a5e2bcc26c801b1f5639dc39f887106761de445186830cb60d3c34c403d8e02273447289a709b2248c73b89c7067a13ec4db8329008200f2022c4a300aa14bc022893f127a10ec19e801d15e5011619981f10a5e13647d58e7710da21c419e8d151146011202ac63f0a5e1c04526899309b2006c7d584ff066a39dc39f886d10e20cec3bc8d151146196c24240278a5e13945fb886d10ee21c468a88231146009c73b835b061a0c4418d80451292253457b801d1559011619d852f0e0218fc3a8874d0e7e1b4c3bc865b0d2e1a642f084630e7213ec5518aed125e24b400e402785460a6c5288949129a2ab42bd8af7003b009c2fe860720c20072018c00504f600c45bc803100160a8c0028907094627545b58fab10ee208c1ad827706222ac43718afa8063002c00284a3120e00c401dc6e3008900c60188af7054227445b38311099100c638080e906960a8c0188af31f5621c44518af108a2006a018c03b062227344e5801b08a61cfc8e48030807714bc0ac400b8076002c002892512521f3201dc00b007604dc193854f022a001427f8c33115a05ac0c6805381960146158804b8e16026c1a3804706121ce40f580410c2e462c2bf85b104a60f8a01ec0470e7100ee0018b33000a1c0401d84a315d62ce459a8a45166211a4152801b0062144c39f865b1f0648d201dcb210015006e295863f11663eaa005c00b000600ec0258bb10212000c025896f00162ec401d801b008e012401e404b80760014084804a809b14bc284404b800a00ec00d8045148a2ce44e28aa1124a24a459a852f252618fc14f886d10e2248c68a88a31656018c3a884fb0da614542cb833b0bc20bbc1d5404989f601042cb404786520d1c3b386e9059a034400e404186520d1c3b38040808b0014194870b0a9e000c1a4813f02fe17648ce817721be0ac40c7818d05920a0414483e3232e147c29187470926074c074828e808318142fd801d8652007201dc00300762cca01ec2b1175e2af414f8bb30c7e27845c480790bce02440da8d211a3e24ec079403b938a0014380801b007a00ec3bd8037000617440d9933c807700ec59c403d800a006c13d84a300762b0c5848bab176e14ac2a4403b95d614bc59a8549154100de30582e0806348e468188748057070c0de82de804f0c9438587f9068e418c2609072803b12ec37291828037008459c89c5000a0ccc2518b3100361b4c37286e9003a2494297860d0ef607cc6128409190e1cfc595874f05e22344596905520ae4ac4597401d89ca1984031401b8a5e1c041999045001a2cac59a863f0aaa21b468a87510a26143c39f852f0aaa21c4451886b02aa118c00d8a45104a0cec3bc865b0d0610ac597401b8696439c3bc400d8ef604aa005c71100150016005800516f9002e00d8b21001a0014005801b054200743c88a54803b000c385802b026e0c9c45488bb068e0c240358bc914621d140f5831d02360d6c5e88a86803700144ea800d000a002c00d82a1063e138c2a1817701920d6c40c881d104221ec83490551f56156468785010a5a2f7c00e8201061616e40a480f90da62dac7f78b48801b) (ReplayFast.packedGroup 6 0x2514005802506820a9c0038aaa80270004010400d804200543968af48003001400c800114ae004c006889b16fd00360068335000a00640008a57002614bc004895f12ba128c5b684d9006a23145ab833b0fea15046408571031a01a415f846f07ce19c422e9108801b000400c800513ae295c0068b7f1136004e000801a801b0004002801914ae13940048b3b17ee15ec43b8afd1046232c55980078c1a00ac15782db258d00060038001003214bc004800d0e82004c5298ae50da61b6496e8a4c802704543a0833509fe128c52684d91f560134435886d0da6400468a8c9f21f228d452490770b9e165c0c6857c800f00043a08019001229140038b3700d62b9401790b50bd9001e3a084a3166213647d59011009a21b44378aeb0da634548768030800300042978007001b0d041e19160800f000400c87410a5e264c272872d05422fdc462804d146a003443b86d30b16208c015803c8003006400187410a5e00240028a45036627141a1929309ca2bac436804d1a2a1b4c3b986390c8e0004596854100261e1438184a3065200ac8898007154202442e886c10539006600c852f000a00744eb8027120e44545bf833b0542138c73b40278032006a00ec00500320024272801b17ee21dc41187b9093e4584150830d063e0c4419d8b7f15fa04fc38190df060a02f416688ab22262d2a00dc0051675006600c801d222a0cec00d401d80321d042a8852f00120014001817700521e14019853f02e20074272872d17ee013443688770da634544118773004e00b457c402789ca2fdc43b8823004d00760bb874111c6274c01a8ae51d5a04644e486d3067626dc195813f02760072019c0290e8214bc001827f17ee0134435886d10ee1b4c8008d151046327c3b98033004e2bcc57c891901cd009e0bb813f027646a439883450672063c0c6801f068a04fc0d488cb004e097c12c800d1b660abc5574033939a1b644e9402982ee1d04297802909ca1cb45fb804d10da21dc3698d1510461ee43b98639006600d415088c511962bbc19d8a9503fe115c1578af10352114c05e823901da196c22c92fa80671cc400f800a805323941508251001626da00cc029022e00cc59b80290e8227147fb8ae510de1b4c8769069024214fc7f78019165500ce25180298e8200a4598916d166d00a63a0852f0012241c59889c509b23eac026886b10da21bc8008d1520d21dcc31c8647165a00dc57586ff025200a43ab8aa10cb607fc1578459165e00cc59540379252241c005403189b213fc19a852f00061c0c197859709e2178430686a30d762cac550846500ee0ee486e83b706d22cbc1c6909d165900be002834d00061e142578ec68057002415783250e0600aa009cc75002500ae0f0860d244a115c1648306804f18e40638551004e0b44130802b015609bc6c48ca10a5100ae6d082671e0d009e0638345027e1544015802f004e47a2017c0ab050236242628308804f36841ec8267007e3c1a011c37f0655002e09f834521be46a40c6818b09461c0c1948097213e0c2418282bd050207ac13a82cd05920afc88983e301221174970804e8013000c0058b7300160014001800916e900761bf91ea8013002c004800316dd002600180090016009400e8021054626345b8401d801618fc0048003000a1e1c00e80250e820584010834116ca14cc25b8750803b002c00480250006001400a812716664d6402140158006273a004c0090266002c48381ab00234454017833b00062d9421b8b708013002c0018b6f000600143c3817700162ccc4e78943128a0a8c17f8af5027600545b883f116ca0c3c1bd80091685002e002800b170200440058b3916f20a8c52a862306ae005e40c83c31fc64004283850518a9004600580051702002c5bc800b0022241c88a8b3905422df419d86088023002c59c89d5054613942258afb00222df418f835b21762082008c00b1672000c002878709462dac2958e770676004200ac345002305dc09f8703065246a404b81a906120c140c6829105620a04164840a80170014001800b002200543c38017003a00c488a833b004d005e00180050f0e002c00a8011002e008a018c625004f3ab45bb4023966a27443d98b7680370a8410f40178e8214bc38184a30652005c3128b351a6e1b4c39b84d709f62fdc801886b10da21bc25a86fb0dfa400468a90690eb61dcc31085a513a229444a3894b16ce2d1460d81571fd601c40b980c31219005e19484a30e0604fc00b801b06760c141848fa921be0b241408237031a0a84205401b8ac6087a00bc7030e82278c5d384e51f56013443786d321da41a439b873509f617845c5907900ea3e9200ac0110e82002c00280030f0e006c00b801d20f61d04297863f054600542c5821e803b0c9c19786d3059a34dc19d857080371d04297801b09ca2fdc4368d150fdd006e297863f003600544e684a313a5005e297863f0036005459884a3166d00460028b7b001614bc00280030f0e2cec008870309460ca45b6863f0546136400b89d7026e0cbc1668e7706760c1200bc52f1f5621b443b8d1510461d3413b86d315661cd482385e1191a2d2a008c52f16fe18fc151889b2046003452b8b4b13ae06ac93e400d89c60c7c006400b8016004400b83a515ed005e3a080170946167400d8af2802f1d04297859d002e)) (q (ReplayFast.packedGroup 3 0x5c40058b7d06e22d82007c00113a9003659c8001800a000c0008b7500220014001800d0002008400780d326b2293a008c001001a004c0d581330021004e0028003001a1d040008013001e1bd400a89c10b063f3200ac001001a004c0078177027e04ec1a287310352007c00c87410006250c00a8b5b23d213ac18f82fd0542197c5a786d300450066001801507e22d92006c0010006003400c890700422bd46538bf5193d0066000800d09fe0cd43a08009000a000c3818f43120e009408a8c8100422d949ac85cf031a14cc8b0881b1a2a43e432c84f10af22d3a006c7410002000c0068741000200240018013002a) (q (ReplayFast.packedGroup 2 0xd040049160800f003400380050006241c07d911503561e1413c82a11d3d00261a08016800f0004006800f08962bec005800f0002003400385c516f9001e005800d001e0004251800714aa2dac5588341063640a2003c0070011002e006800f0896000457d8177001a003c00081d7001200148d4818f0e62) (ReplayFast.packedGroup 0 0x100062dcc000800517020004006800714aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32884 : (runProg 6 (evenMask 217) (s32884,get4 s32884 0) p32884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h78 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32884 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,Z5035,Z997,Z997⟩,⟨Z1967,(R Z5858 u126 126),Z1967,Z1967⟩,⟨Z2665,Z7090,Z2665,Z2665⟩⟩,⟨⟨Z177,Z3773,Z177,Z177⟩,⟨(R u87 Z1186 87),(R Z5296 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2098 u72 72),Z6320,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2831 87),(R Z7326 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z481 u14 14),Z4221,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1407,(R Z5664 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3031 107),Z7417,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4636,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1776,(R (R (R Z5752 u29 29) u93 93) u126 126),Z1776,Z1776⟩,⟨(R u113 Z2508 113),Z6934,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3307,Z7755,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R Z5056 u126 126),Z1017,Z1017⟩,⟨Z1993,(R Z6040 u16 16),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z7173 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R (R Z5363 u29 29) u93 93) u96 96),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2203,(R Z6490 u64 64),Z2203,Z2203⟩,⟨Z2870,(R Z7343 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4474 u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1433,Z5701,Z1433,Z1433⟩,⟨(R u109 Z2324 109),Z6825,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),Z7475,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z772,Z4934,Z772,Z772⟩,⟨Z1840,(R Z5771 u96 96),Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z6970 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,(R Z5256 u126 126),Z1034,Z1034⟩,⟨Z2048,Z6124,Z2048,Z2048⟩,⟨(R u22 Z2750 22),Z7234,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u8 Z309 8),Z3864,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1290 90),(R Z5379 u96 96),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2230 107),(R Z6715 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,(R Z7373 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4533 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,(R (R Z5719 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6871,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3108 45),(R Z7577 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,Z5792,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z7012,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1107 22),(R Z5273 u96 96),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u8 Z2065 8),(R Z6252 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2804,(R Z7305 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z6747 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2971 u26 26),(R Z7390 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z608,(R Z4554 u96 96),Z608,Z608⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5736 u29 29) u93 93) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,Z6902,Z2478,Z2478⟩,⟨Z3238,Z7661,Z3238,Z3238⟩⟩,⟨⟨(R u87 Z967 87),(R Z5016 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1889,Z5824,Z1889,Z1889⟩,⟨Z2628,(R Z7058 u16 16),Z2628,Z2628⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z5040 u126 126),Z1001,Z1001⟩,⟨Z1973,Z5865,Z1973,Z1973⟩,⟨Z2670,Z7114,Z2670,Z2670⟩⟩,⟨⟨Z187,Z3797,Z187,Z187⟩,⟨(R u87 Z1193 87),Z5302,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6364,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R Z7330 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4240,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,(R (R Z5670 u96 96) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6788,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),Z7426,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4708,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1781,(R Z5756 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6939,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u96 96),Z7763,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,Z5200,Z1021,Z1021⟩,⟨Z2006,Z6056,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z7177 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,(R (R Z5367 u29 29) u93 93),Z1219,Z1219⟩,⟨(R u43 Z2212 43),Z6546,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,(R Z7349 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4516 u29 29) u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1443 90),(R Z5707 u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2328 109),Z6840,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3089,Z7507,Z3089,Z3089⟩⟩,⟨⟨Z776,(R Z4942 u96 96),Z776,Z776⟩,⟨Z1849,(R Z5776 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z6975,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,(R (R Z5260 u29 29) u93 93),Z1039,Z1039⟩,⟨(R u8 Z2053 8),(R Z6170 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2755,Z7281,Z2755,Z2755⟩⟩,⟨⟨(R u87 Z342 87),Z3874,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5384,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2235 107),Z6721,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2890,(R Z7377 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z573,(R (R Z4538 u29 29) u93 93),Z573,Z573⟩,⟨Z1617,(R (R (R Z5723 u29 29) u93 93) u126 126),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7608,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u22 Z896 22),(R (R Z5004 u29 29) u93 93),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1877,Z5802,Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z7022,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 Z1121 22) u30 30),Z5277,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u8 Z2069 8),(R Z6268 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2815,(R Z7309 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4107,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1371,(R Z5417 u126 126),Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R Z6765 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2987 90),(R (R Z7394 u16 16) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z614,(R Z4562 u96 96),Z614,Z614⟩,⟨Z1742,(R (R Z5740 u29 29) u93 93),Z1742,Z1742⟩,⟨Z2482,(R Z6918 u16 16),Z2482,Z2482⟩,⟨Z3244,(R Z7666 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z979 87),(R Z5020 u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1924 109),Z5834,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R Z7064 u16 16),Z2648,Z2648⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z5044,Z1005,Z1005⟩,⟨Z1982,(R Z5966 u16 16),Z1982,Z1982⟩,⟨Z2674,Z7133,Z2674,Z2674⟩⟩,⟨⟨(R Z192 u72 72),Z3811,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1197 87),Z5311,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,Z6420,Z2155,Z2155⟩,⟨Z2852,(R Z7335 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R Z4248 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,(R Z5678 u126 126),Z1419,Z1419⟩,⟨(R u45 Z2310 45),Z6806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4925,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1807,(R Z5760 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2516 113),Z6947,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,(R Z7807 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,(R Z5206 u126 126),Z1026,Z1026⟩,⟨Z2021,Z6080,Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R Z7182 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3849,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z5371 u29 29) u93 93) u126 126),(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨(R u43 Z2222 43),Z6616,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,(R Z7355 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4521 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1453 90),(R (R (R Z5711 u29 29) u93 93) u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2334 45),(R Z6847 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,(R Z7556 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z816 78),Z4949,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1858,(R Z5780 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6980,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R u87 Z1084 87),(R (R Z5264 u29 29) u93 93),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2057,(R Z6234 u16 16),Z2057,Z2057⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7296 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u72 72),Z3878,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5393,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2239 107),Z6729,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R Z7382 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4544 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5728 u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6888,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7622 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z5008 u29 29) u93 93),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1881,(R Z5809 u126 126),Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R Z7033 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,⟨(R u87 Z1178 87),Z5282,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2080,(R Z6288 u16 16),Z2080,Z2080⟩,⟨Z2819,(R Z7315 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z406,(R (R Z4209 u29 29) u93 93),Z406,Z406⟩,⟨Z1388,(R (R Z5656 u29 29) u93 93),Z1388,Z1388⟩,⟨(R u107 Z2271 107),(R Z6769 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4574 u96 96),Z618,Z618⟩,⟨Z1756,(R (R Z5744 u29 29) u93 93),Z1756,Z1756⟩,⟨Z2486,(R Z6922 u16 16),Z2486,Z2486⟩,⟨Z3258,(R Z7677 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z989,Z5025,Z989,Z989⟩,⟨Z1939,(R Z5841 u126 126),Z1939,Z1939⟩,⟨Z2652,Z7068,Z2652,Z2652⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5051,Z1009,Z1009⟩,⟨Z1989,Z6006,Z1989,Z1989⟩,⟨Z2678,Z7160,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z5358,Z1201,Z1201⟩,⟨Z2178,Z6470,Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R Z7339 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4469 u29 29) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R Z5691 u126 126),Z1423,Z1423⟩,⟨(R u109 Z2316 109),Z6819,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R Z7452 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4929,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5766 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6961,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R Z7841 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,Z5249,Z1030,Z1030⟩,⟨Z2043,(R Z6100 u64 64),Z2043,Z2043⟩,⟨Z2734,(R (R Z7187 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z291 78),Z3860,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1278 u26 26),(R Z5375 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2226 107),(R Z6700 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,(R Z7360 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4528 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1464 u96 96),(R (R (R (R Z5715 u29 29) u93 93) u96 96) u126 126),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2357 109),Z6867,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3102,Z7572,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4992 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z5785 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1099 22),(R Z5268 u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2061,(R Z6244 u16 16),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7301 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z3882,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5402,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u43 Z2243 43),Z6736,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R Z7386 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z596,(R (R (R Z4548 u29 29) u93 93) u126 126),Z596,Z596⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5732 u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6897,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z7645,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z5012 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1885,(R Z5814 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z7054 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨(R u87 Z1182 87),(R Z5290 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2087,Z6300,Z2087,Z2087⟩,⟨(R u87 Z2823 87),(R Z7320 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z459,(R Z4216 u96 96),Z459,Z459⟩,⟨Z1395,(R (R Z5660 u29 29) u93 93),Z1395,Z1395⟩,⟨(R u107 Z2275 107),(R Z6774 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),Z7411,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4586 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1771,(R (R (R Z5748 u29 29) u93 93) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2500 49),(R Z6928 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3263,(R Z7684 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z993,Z5030,Z993,Z993⟩,⟨Z1962,(R Z5850 u126 126),Z1962,Z1962⟩,⟨Z2661,Z7076,Z2661,Z2661⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3555,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,Z5036,Z998,Z998⟩,⟨Z1968,(R Z5860 u126 126),Z1968,Z1968⟩,⟨Z2667,Z7101,Z2667,Z2667⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R u87 Z1188 87),Z5297,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2100 u72 72),Z6332,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7327 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4226,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1408,(R Z5665 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6779,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),Z7419,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4644 u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1778,(R Z5753 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6935,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7757,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5197 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1994,Z6044,Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R Z7174 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1216 22),(R (R Z5364 u29 29) u93 93),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2204,(R Z6492 u64 64),Z2204,Z2204⟩,⟨Z2871,(R Z7346 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4513 u29 29) u93 93) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1437 u26 26),(R Z5703 u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2325 109),Z6827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z7478 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z773,(R Z4935 u126 126),Z773,Z773⟩,⟨Z1841,(R (R Z5772 u96 96) u126 126),Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z6971,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5257,Z1035,Z1035⟩,⟨Z2049,Z6140,Z2049,Z2049⟩,⟨(R u22 Z2752 22),(R Z7237 u64 64),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨Z1296,(R (R Z5380 u96 96) u126 126),Z1296,Z1296⟩,⟨(R u107 Z2232 107),Z6716,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,(R Z7374 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z559,(R (R Z4534 u29 29) u93 93),Z559,Z559⟩,⟨Z1591,(R (R Z5720 u29 29) u93 93),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6872,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3113 45),Z7584,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,Z5793,Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R Z7015 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1108 22),(R Z5274 u96 96),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2066,(R Z6256 u16 16),Z2066,Z2066⟩,⟨(R Z2809 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4078 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1361,Z5412,Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R Z6748 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2972 u26 26),(R (R Z7391 u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z611,(R Z4556 u96 96),Z611,Z611⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5737 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z6905,Z2479,Z2479⟩,⟨Z3239,Z7662,Z3239,Z3239⟩⟩,⟨⟨(R u87 Z969 87),(R Z5017 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1890,Z5831,Z1890,Z1890⟩,⟨Z2645,(R Z7061 u16 16),Z2645,Z2645⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z5041,Z1002,Z1002⟩,⟨Z1976,(R Z5869 u126 126),Z1976,Z1976⟩,⟨Z2671,(R Z7117 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1194 87),Z5307,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6372,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R (R Z7331 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),Z4242,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R Z5671 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6794,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3044 107),Z7428,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4710,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1782,(R Z5757 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6940,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7765 u64 64),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,Z5202,Z1022,Z1022⟩,⟨Z2017,Z6064,Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z7178 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1220 8),(R (R Z5368 u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2213 43),Z6552,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,(R Z7351 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4517 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1447,(R (R (R Z5708 u29 29) u93 93) u96 96),Z1447,Z1447⟩,⟨(R u45 Z2330 45),Z6842,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3091,Z7508,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z804 78),Z4943,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1850,(R (R Z5777 u96 96) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6976,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,(R (R Z5261 u29 29) u93 93),Z1040,Z1040⟩,⟨Z2054,(R Z6172 u16 16),Z2054,Z2054⟩,⟨Z2763,(R Z7293 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z343 87),Z3875,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z5387,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2236 107),Z6725,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R Z7378 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,(R (R Z4539 u29 29) u93 93),Z579,Z579⟩,⟨(R u87 Z1618 87),(R (R Z5724 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3179 u64 64),Z7612,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5005 u29 29) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1878,Z5803,Z1878,Z1878⟩,⟨(R u49 Z2579 49),Z7023,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R u87 Z1175 87),Z5278,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,(R Z6278 u16 16),Z2076,Z2076⟩,⟨Z2816,(R Z7310 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4111,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1383,(R (R (R Z5653 u29 29) u93 93) u96 96),Z1383,Z1383⟩,⟨(R u43 Z2252 43),(R Z6766 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2988 90),(R Z7395 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z615,(R Z4564 u96 96),Z615,Z615⟩,⟨Z1749,(R (R (R Z5741 u29 29) u93 93) u126 126),Z1749,Z1749⟩,⟨Z2483,(R Z6919 u16 16),Z2483,Z2483⟩,⟨Z3246,(R Z7672 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z980 87),Z5021,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1925 109),(R Z5835 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2649,(R Z7065 u16 16),Z2649,Z2649⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5045 u126 126),Z1006,Z1006⟩,⟨Z1984,(R Z5968 u16 16),Z1984,Z1984⟩,⟨Z2675,Z7152,Z2675,Z2675⟩⟩,⟨⟨(R Z193 u72 72),Z3818,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1198 87),(R Z5312 u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R Z6448 u64 64),Z2175,Z2175⟩,⟨Z2853,(R Z7336 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),Z4249,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,(R Z5685 u126 126),Z1420,Z1420⟩,⟨(R u45 Z2311 45),Z6808,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3056,(R Z7433 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (R Z4926 u29 29) u93 93),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u107 Z1815 107),(R Z5761 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z6953,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7821,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z5207,Z1027,Z1027⟩,⟨Z2022,Z6084,Z2022,Z2022⟩,⟨(R u113 Z2720 113),(R Z7183 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3854,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1254,(R (R Z5372 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R Z6628 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,(R Z7356 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4522 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1454 90),(R (R (R Z5712 u29 29) u93 93) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2335 45),Z6857,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3099,Z7557,Z3099,Z3099⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4950 u126 126),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1859,(R (R Z5781 u96 96) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6981 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5265 u29 29) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u8 Z2058 8),(R Z6236 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2783 u86 86),(R Z7297 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z354 8),Z3879,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5395 u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2240 107),(R Z6730 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z7383 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4545 u29 29) u93 93) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5729 u29 29) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2435,Z6889,Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),Z7628,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z5009 u29 29) u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1882,Z5811,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z7037 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3762,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1179 87),(R Z5283 u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2081,(R (R Z6290 u16 16) u64 64),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R Z7316 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4210 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,(R (R Z5657 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u107 Z2272 107),(R Z6771 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3002 43),Z7399,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4576 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R (R (R Z5745 u29 29) u93 93) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z6925 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z7678,Z3260,Z3260⟩⟩,⟨⟨Z990,Z5026,Z990,Z990⟩,⟨Z1943,Z5842,Z1943,Z1943⟩,⟨Z2653,Z7069,Z2653,Z2653⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1014,(R Z5052 u126 126),Z1014,Z1014⟩,⟨Z1990,Z6008,Z1990,Z1990⟩,⟨Z2679,Z7161,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1212 22),Z5359,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2195,Z6472,Z2195,Z2195⟩,⟨(R Z2865 u64 64),(R Z7340 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4470 u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,(R Z5696 u126 126),Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z6821,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),Z7462,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4930,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5767 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6963,Z2522,Z2522⟩,⟨Z3325,(R Z7842 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5252,Z1031,Z1031⟩,⟨Z2044,(R Z6108 u16 16),Z2044,Z2044⟩,⟨Z2737,Z7195,Z2737,Z2737⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3861,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5376 u96 96),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2227 107),(R Z6708 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R (R Z7361 u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4529 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R (R (R Z5716 u29 29) u93 93) u96 96),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6868 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3103,Z7573,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4993,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R (R Z5786 u96 96) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6997,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1101 22),(R Z5269 u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u8 Z2062 8),(R Z6246 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R Z7302 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),Z3883,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5404,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 Z2244 43),Z6742,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R (R Z7387 u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨Z597,(R (R Z4549 u29 29) u93 93),Z597,Z597⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5733 u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6898,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z7646,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5013 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,Z5815,Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z7055 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩⟩,⟨⟨⟨Z165,Z3767,Z165,Z165⟩,⟨(R u87 Z1183 87),Z5291,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2089,Z6302,Z2089,Z2089⟩,⟨Z2827,(R Z7321 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z463,Z4217,Z463,Z463⟩,⟨Z1397,(R (R (R Z5661 u29 29) u93 93) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2276 107),(R Z6775 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),Z7412,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4605,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1772,(R (R Z5749 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z6930 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3295,Z7723,Z3295,Z3295⟩⟩,⟨⟨Z994,Z5032,Z994,Z994⟩,⟨Z1964,Z5851,Z1964,Z1964⟩,⟨Z2662,Z7077,Z2662,Z2662⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z5038,Z999,Z999⟩,⟨Z1969,Z5861,Z1969,Z1969⟩,⟨Z2668,Z7102,Z2668,Z2668⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨(R u87 Z1190 87),Z5300,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2101 u72 72),(R Z6348 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R Z7328 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z483 u26 26),Z4228,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1409,(R Z5666 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6781,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7421,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4684,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1779,(R Z5754 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6936,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3313 u96 96) u126 126),(R Z7758 u64 64),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1019,(R Z5198 u96 96),Z1019,Z1019⟩,⟨Z1995,Z6052,Z1995,Z1995⟩,⟨(R u49 Z2694 49),(R Z7175 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5365 u29 29) u93 93),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2205,(R Z6532 u64 64),Z2205,Z2205⟩,⟨Z2872,(R Z7347 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z512,(R (R (R Z4514 u29 29) u93 93) u96 96),Z512,Z512⟩,⟨(R u90 Z1441 90),Z5704,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2326 109),(R Z6828 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3085,Z7484,Z3085,Z3085⟩⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨Z1843,(R Z5773 u96 96),Z1843,Z1843⟩,⟨(R u49 Z2527 49),Z6972,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,(R (R (R Z5258 u29 29) u93 93) u96 96),Z1036,Z1036⟩,⟨Z2050,Z6156,Z2050,Z2050⟩,⟨(R u22 Z2753 22),Z7253,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨(R Z1306 u93 93),(R Z5381 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2233 107),Z6718,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2888,(R Z7375 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z565,(R (R Z4536 u29 29) u93 93),Z565,Z565⟩,⟨(R u87 Z1615 87),(R (R Z5721 u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),Z7593,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z883,(R (R (R Z5002 u29 29) u93 93) u96 96),Z883,Z883⟩,⟨Z1875,(R Z5794 u126 126),Z1875,Z1875⟩,⟨Z2575,Z7016,Z2575,Z2575⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1111 22),(R (R Z5275 u96 96) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u8 Z2067 8),(R Z6264 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2810 u23 23),(R Z7307 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4080 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1362,(R Z5413 u126 126),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z6758,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2976 90),(R Z7392 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z612,(R Z4558 u96 96),Z612,Z612⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5738 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,Z6910,Z2480,Z2480⟩,⟨Z3241,Z7663,Z3241,Z3241⟩⟩,⟨⟨Z970,(R Z5018 u96 96),Z970,Z970⟩,⟨(R u45 Z1892 45),Z5832,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,(R Z7062 u16 16),Z2646,Z2646⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z5042,Z1003,Z1003⟩,⟨Z1979,(R Z5871 u126 126),Z1979,Z1979⟩,⟨Z2672,Z7131,Z2672,Z2672⟩⟩,⟨⟨(R Z189 u72 72),Z3800,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1195 87),(R Z5308 u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,(R Z7332 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u90 Z488 90),Z4244,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,Z5676,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z6800,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),Z7429,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4712,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1784,(R Z5758 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6942,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R Z7768 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,Z5204,Z1024,Z1024⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z7180 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R u8 Z1221 8),(R (R Z5369 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2214 43),Z6556,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R (R Z7352 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4518 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1448,(R (R (R Z5709 u29 29) u93 93) u96 96),Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z6844,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,Z7527,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z807 78),Z4944,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,(R Z5778 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6978,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z5262 u29 29) u93 93),Z1041,Z1041⟩,⟨Z2055,Z6210,Z2055,Z2055⟩,⟨Z2772,(R Z7294 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z345 87),Z3876,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5388 u126 126),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2237 107),Z6726,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R Z7379 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4540 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5726 u29 29) u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6886,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7618,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z5006 u29 29) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1879,(R Z5805 u126 126),Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z7024,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u87 Z1176 87),Z5279,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2077,(R Z6280 u16 16),Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R Z7313 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4115 u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1384,(R (R Z5654 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u107 Z2269 107),(R Z6767 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2992 90),(R (R Z7396 u16 16) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z616,(R Z4566 u96 96),Z616,Z616⟩,⟨Z1754,(R (R Z5742 u29 29) u93 93),Z1754,Z1754⟩,⟨Z2484,(R Z6920 u16 16),Z2484,Z2484⟩,⟨Z3250,Z7674,Z3250,Z3250⟩⟩,⟨⟨(R u87 Z981 87),Z5022,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1930 109),Z5836,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2650,(R Z7066 u16 16),Z2650,Z2650⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,Z5046,Z1007,Z1007⟩,⟨Z1985,Z5982,Z1985,Z1985⟩,⟨Z2676,Z7158,Z2676,Z2676⟩⟩,⟨⟨Z194,Z3820,Z194,Z194⟩,⟨(R u87 Z1199 87),(R (R Z5352 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,Z6456,Z2176,Z2176⟩,⟨Z2856,(R Z7337 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4250,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1421,Z5688,Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z6812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,Z7440,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z719 78),(R Z4927 u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u107 Z1818 107),(R Z5764 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6959,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,Z7833,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,(R (R Z5247 u29 29) u93 93),Z1028,Z1028⟩,⟨Z2025,Z6088,Z2025,Z2025⟩,⟨(R u113 Z2725 113),(R Z7184 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3858,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5373 u96 96),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2224 43),Z6648,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,(R Z7357 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4524 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1455 90),(R (R (R Z5713 u29 29) u93 93) u96 96),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2337 45),(R Z6862 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3100,Z7568,Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4951,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,(R Z5783 u96 96),Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6988,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),(R (R (R Z5266 u29 29) u93 93) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u8 Z2059 8),(R Z6240 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7299 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z356 8),Z3880,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5400,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2241 107),(R Z6732 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R Z7384 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4546 u29 29) u93 93) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5730 u29 29) u93 93) u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6895,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R Z7629 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z936,(R (R (R Z5010 u29 29) u93 93) u126 126),Z936,Z936⟩,⟨Z1883,(R Z5812 u126 126),Z1883,Z1883⟩,⟨(R u113 Z2604 113),Z7047,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3763,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1180 87),Z5284,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2083,(R (R Z6292 u16 16) u64 64),Z2083,Z2083⟩,⟨Z2821,(R Z7318 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4212 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5658 u29 29) u93 93),Z1393,Z1393⟩,⟨(R u107 Z2273 107),(R Z6772 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),Z7405,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4582 u96 96) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1769,(R (R Z5746 u29 29) u93 93),Z1769,Z1769⟩,⟨(R u49 Z2495 49),(R Z6926 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,(R Z7681 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z991,(R Z5027 u126 126),Z991,Z991⟩,⟨Z1955,Z5843,Z1955,Z1955⟩,⟨Z2654,Z7070,Z2654,Z2654⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z5053,Z1015,Z1015⟩,⟨Z1991,(R Z6028 u64 64),Z1991,Z1991⟩,⟨Z2680,(R Z7162 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5360,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2201,Z6476,Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R Z7341 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4471 u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1431,Z5698,Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),Z7464,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R Z5768 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6965,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z7848 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5254,Z1032,Z1032⟩,⟨Z2046,Z6112,Z2046,Z2046⟩,⟨Z2748,(R Z7226 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R u90 Z1283 90),(R Z5377 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2228 107),(R Z6712 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,(R Z7370 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4530 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R (R Z5717 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z6869,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3104,Z7574,Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4994,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R Z5787 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6999,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1102 22),(R Z5270 u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2063,(R Z6248 u16 16),Z2063,Z2063⟩,⟨Z2795,(R Z7303 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z363 8),Z3884,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5405,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 Z2245 43),Z6743,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2968 u26 26),(R Z7388 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z599,(R (R Z4550 u29 29) u93 93),Z599,Z599⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5734 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6900 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7648,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,(R Z5014 u96 96),Z960,Z960⟩,⟨Z1887,(R Z5816 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z7056 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩⟩,⟨⟨⟨Z175,Z3769,Z175,Z175⟩,⟨(R u87 Z1184 87),Z5292,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,Z6304,Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R Z7322 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z474,Z4218,Z474,Z474⟩,⟨Z1403,(R (R Z5662 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u107 Z2277 107),(R Z6776 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3016 43),Z7413,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4614 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,(R (R (R Z5750 u29 29) u93 93) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3296,Z7742,Z3296,Z3296⟩⟩,⟨⟨Z995,Z5033,Z995,Z995⟩,⟨Z1965,(R Z5852 u126 126),Z1965,Z1965⟩,⟨Z2663,Z7078,Z2663,Z2663⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z5039,Z1000,Z1000⟩,⟨Z1970,(R Z5862 u126 126),Z1970,Z1970⟩,⟨Z2669,Z7112,Z2669,Z2669⟩⟩,⟨⟨Z183,Z3795,Z183,Z183⟩,⟨(R u87 Z1191 87),(R Z5301 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6356,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7329 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4238,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(R Z5668 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6787,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R Z7422 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4706,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1780,(R Z5755 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6938,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7759,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1020,Z5199,Z1020,Z1020⟩,⟨Z1996,Z6054,Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z7176 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1218 8),(R (R Z5366 u29 29) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2206,Z6540,Z2206,Z2206⟩,⟨Z2873,(R Z7348 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4515 u29 29) u93 93) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1442 90),(R Z5705 u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2327 109),Z6833,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3087,(R Z7485 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z775,(R (R Z4941 u29 29) u93 93),Z775,Z775⟩,⟨Z1847,(R Z5775 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6974,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,(R (R Z5259 u29 29) u93 93),Z1037,Z1037⟩,⟨Z2052,(R Z6168 u64 64),Z2052,Z2052⟩,⟨(R u22 Z2754 22),Z7279,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u87 Z340 87),Z3873,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z5382,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2234 107),Z6719,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,(R (R Z7376 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨Z568,(R (R Z4537 u29 29) u93 93),Z568,Z568⟩,⟨(R u87 Z1616 87),(R (R Z5722 u29 29) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6875,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7596 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z5003 u29 29) u93 93),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1876,Z5801,Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z7021 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),(R Z5276 u96 96),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2068 8),(R Z6266 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2813 u23 23),(R Z7308 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4082 u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1365,(R Z5415 u126 126),Z1365,Z1365⟩,⟨(R u43 Z2250 43),(R Z6764 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2982 90),(R Z7393 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z613,(R Z4560 u96 96),Z613,Z613⟩,⟨Z1731,(R (R Z5739 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2481,(R Z6917 u16 16),Z2481,Z2481⟩,⟨Z3242,Z7664,Z3242,Z3242⟩⟩,⟨⟨Z971,(R (R Z5019 u96 96) u126 126),Z971,Z971⟩,⟨(R u109 Z1918 109),(R Z5833 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R Z7063 u16 16),Z2647,Z2647⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5043,Z1004,Z1004⟩,⟨Z1981,(R Z5872 u126 126),Z1981,Z1981⟩,⟨Z2673,Z7132,Z2673,Z2673⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1196 87),(R Z5310 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6404,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,(R Z7333 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4246 u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1418,Z5677,Z1418,Z1418⟩,⟨(R u45 Z2309 45),Z6801,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,Z7430,Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4716 u126 126),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u43 Z1789 43),(R (R Z5759 u96 96) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6945 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z7799,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z5205,Z1025,Z1025⟩,⟨Z2020,Z6072,Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z7181 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R u87 Z1234 87),(R (R Z5370 u29 29) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2221 43),(R Z6568 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,(R Z7354 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4520 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1449,(R (R (R Z5710 u29 29) u93 93) u96 96),Z1449,Z1449⟩,⟨(R u45 Z2332 45),Z6846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3096,Z7552,Z3096,Z3096⟩⟩,⟨⟨Z810,Z4946,Z810,Z810⟩,⟨Z1856,(R Z5779 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6979,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩⟩,⟨⟨⟨Z87,Z3683,Z87,Z87⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5263 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u8 Z2056 8),(R Z6232 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2781 u126 126),(R Z7295 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z3877,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1342 90),Z5389,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2238 107),Z6727,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R Z7381 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4542 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R (R Z5727 u29 29) u93 93),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6887,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7619,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z5007 u29 29) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1880,Z5806,Z1880,Z1880⟩,⟨(R u49 Z2591 49),(R Z7026 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3760,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1177 87),Z5281,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2078,(R Z6286 u16 16),Z2078,Z2078⟩,⟨Z2818,(R Z7314 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4118,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1385,(R (R Z5655 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u107 Z2270 107),(R Z6768 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2993 u126 126),(R (R Z7397 u16 16) u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z617,(R Z4572 u96 96),Z617,Z617⟩,⟨Z1755,(R (R Z5743 u29 29) u93 93),Z1755,Z1755⟩,⟨Z2485,(R Z6921 u16 16),Z2485,Z2485⟩,⟨Z3252,Z7676,Z3252,Z3252⟩⟩,⟨⟨Z986,Z5023,Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z5837 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,(R (R Z7067 u16 16) u64 64),Z2651,Z2651⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z5048,Z1008,Z1008⟩,⟨Z1988,Z6000,Z1988,Z1988⟩,⟨Z2677,Z7159,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1200 87),Z5354,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,Z6464,Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R Z7338 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4272 u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1422,Z5689,Z1422,Z1422⟩,⟨(R u109 Z2315 109),(R Z6817 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,Z7449,Z3067,Z3067⟩⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨(R u107 Z1819 107),(R Z5765 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z6960,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,Z7835,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R Z5248 u96 96),Z1029,Z1029⟩,⟨Z2032,Z6092,Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z7186 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3859,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5374 u96 96),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2225 43),Z6696,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,(R Z7358 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4526 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1459,(R (R (R Z5714 u29 29) u93 93) u96 96),Z1459,Z1459⟩,⟨(R u109 Z2356 109),Z6863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3101,Z7570,Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4991 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R (R Z5784 u96 96) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6993,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1098 22),(R (R Z5267 u29 29) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2060,(R Z6242 u16 16),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7300 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1348 90),(R Z5401 u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨Z2952,(R Z7385 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z592,(R (R (R Z4547 u29 29) u93 93) u126 126),Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5731 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6896,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),Z7639,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z5011 u29 29) u93 93),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1884,Z5813,Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z7053 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3764,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1181 87),Z5289,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2086,Z6296,Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R (R Z7319 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z455,(R Z4214 u96 96),Z455,Z455⟩,⟨Z1394,(R (R Z5659 u29 29) u93 93),Z1394,Z1394⟩,⟨(R u107 Z2274 107),(R Z6773 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3007 43),Z7406,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4584 u96 96) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1770,(R (R Z5747 u29 29) u93 93),Z1770,Z1770⟩,⟨(R u49 Z2496 49),(R Z6927 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3262,Z7683,Z3262,Z3262⟩⟩,⟨⟨Z992,Z5028,Z992,Z992⟩,⟨Z1956,Z5846,Z1956,Z1956⟩,⟨Z2659,Z7074,Z2659,Z2659⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,(R Z5054 u126 126),Z1016,Z1016⟩,⟨Z1992,Z6032,Z1992,Z1992⟩,⟨Z2681,Z7163,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1214 22),(R Z5361 u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2202,Z6480,Z2202,Z2202⟩,⟨Z2868,(R (R Z7342 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4472 u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1432,(R Z5700 u126 126),Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),Z7474,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4933,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R Z5770 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6967,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1033,Z5255,Z1033,Z1033⟩,⟨Z2047,Z6120,Z2047,Z2047⟩,⟨(R u22 Z2749 22),Z7232,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u8 Z302 8),Z3863,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1284 90),(R Z5378 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2229 107),Z6713,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R Z7372 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4532 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5718 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6870,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3105,Z7576,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4995,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R (R Z5788 u96 96) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z7000 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1105 22),(R Z5271 u96 96),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2064 8),(R Z6250 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2801,(R Z7304 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z365 8),Z3885,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1357 90),(R Z5410 u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2246 43),Z6744,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u26 26),(R Z7389 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z605,(R (R Z4552 u29 29) u93 93),Z605,Z605⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5735 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2477,(R Z6901 u16 16),Z2477,Z2477⟩,⟨Z3237,(R Z7651 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z962 u23 23),(R Z5015 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1888,(R Z5821 u126 126),Z1888,Z1888⟩,⟨Z2626,(R Z7057 u16 16),Z2626,Z2626⟩,Z3489⟩⟩,⟨⟨⟨Z176,Z3771,Z176,Z176⟩,⟨(R u87 Z1185 87),Z5295,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2097 u72 72),Z6312,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R Z7325 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4220,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1404,(R Z5663 u96 96),Z1404,Z1404⟩,⟨(R u107 Z2278 107),(R Z6777 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3018 43),Z7415,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4633,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1775,(R (R Z5751 u29 29) u93 93),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6933,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3298,Z7754,Z3298,Z3298⟩⟩,⟨⟨Z996,(R Z5034 u126 126),Z996,Z996⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨Z2664,Z7089,Z2664,Z2664⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32884 ok32884)
