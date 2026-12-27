import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s11456 : Store4 := (node (node (node (node (node (lf 57349) (lf 11584834533905444192282) (lf 3162371) (lf 134151559610406)) (node (lf 112159850840196) (lf 100949364644900102929432590) (lf 3424585) (lf 112159850840196)) (node (lf 352291) (lf 6510321749) (lf 10201563160) (lf 352291)) (node (lf 34637770743847) (lf 1117020816129196200) (lf 136353267253326) (lf 34637770743847))) (node (node (lf 2483101701) (lf 581699) (lf 3375377) (lf 134152230699056)) (node (lf 10035389090457605750792) (lf 123709085573265) (lf 3490145) (lf 10035389090457605750792)) (node (lf 819747502366670982) (lf 1892581) (lf 9150539916047970631720) (lf 819747502366670982)) (node (lf 1450152) (lf 1957999) (lf 91268592222216) (lf 1450152))) (node (node (lf 11208302727) (lf 57729796874309) (lf 3260709) (lf 134154378182736)) (node (lf 10182981044251920580612) (lf 581655) (lf 3342703) (lf 10182981044251920580612)) (node (lf 97318121824421) (lf 15638241445) (lf 123153624596526) (lf 97318121824421)) (node (lf 2007225) (lf 16712114419) (lf 134149948997646) (lf 2007225))) (node (node (lf 110511187370119) (lf 8560262142083443753096) (lf 3277113) (lf 110511187370119)) (node (lf 101165338640520) (lf 15101272277) (lf 15033983072) (lf 101165338640520)) (node (lf 128105521225897) (lf 66527500755017) (lf 13422362688) (lf 128105521225897)) (node (lf 1515577) (lf 1121531563521933496) (lf 97867541135396) (lf 1515577)))) (node (node (node (lf 77978150488493595035746308) (lf 35738356244535) (lf 3293443) (lf 104465013653546)) (node (lf 43433863553039) (lf 1071970524325265550) (lf 3440975) (lf 43433863553039)) (node (lf 1400995) (lf 794719) (lf 1008893184392560670) (lf 1400995)) (node (lf 61026049810447) (lf 16040960235) (lf 14228095060) (lf 61026049810447))) (node (node (lf 1122437) (lf 97926681079912863791333380) (lf 3178773) (lf 127555295051826)) (node (lf 14026940559) (lf 1008921229187940496) (lf 3195235) (lf 14026940559)) (node (lf 1035927981061849222) (lf 7315726437) (lf 15033172012) (lf 1035927981061849222)) (node (lf 1466419) (lf 16040943823) (lf 101164197019656) (lf 1466419))) (node (node (lf 1122313) (lf 99135754527527676485877828) (lf 3309863) (lf 6494019617145101828134)) (node (lf 3691192343) (lf 1777815) (lf 3309941) (lf 3691192343)) (node (lf 101716705222823) (lf 1892455) (lf 9150485880549023481910) (lf 101716705222823)) (node (lf 1499191) (lf 7986896951) (lf 11408850964) (lf 1499191))) (node (node (lf 7379382255801213173892) (lf 59928551710789) (lf 3440961) (lf 7379382255801213173892)) (node (lf 118759605084296) (lf 15101272265) (lf 116557896908816) (lf 118759605084296)) (node (lf 32438747504683) (lf 108807751456828358694338600) (lf 14227767360) (lf 32438747504683)) (node (lf 66524279136281) (lf 8389615675) (lf 114360215797796) (lf 66524279136281)))) (node (node (node (lf 1138823) (lf 35738356146207) (lf 3178761) (lf 129753781469226)) (node (lf 87420906365063) (lf 53331750412305) (lf 3391829) (lf 87420906365063)) (node (lf 10773348923200854310916) (lf 15101264080) (lf 123155906297886) (lf 10773348923200854310916)) (node (lf 35737416622125) (lf 16846250155) (lf 16644014200) (lf 35737416622125))) (node (node (lf 1613957) (lf 7822338331541218279556) (lf 3326229) (lf 114361557975096)) (node (lf 1204243) (lf 1745107) (lf 3260777) (lf 1204243)) (node (lf 31338833174537) (lf 7315693637) (lf 524334) (lf 31338833174537)) (node (lf 11289920815357025861650) (lf 16846332147) (lf 129751499767816) (lf 11289920815357025861650))) (node (node (lf 79790579942186610048679940) (lf 114912455598217) (lf 3359023) (lf 79790579942186610048679940)) (node (lf 12282175639) (lf 1777753) (lf 3187075) (lf 12282175639)) (node (lf 128104447402121) (lf 16040927463) (lf 123151745286202) (lf 128104447402121)) (node (lf 105015777091751) (lf 2039929) (lf 13153894420) (lf 105015777091751))) (node (node (lf 2885804043) (lf 13758980293) (lf 3178821) (lf 2885804043)) (node (lf 10551960982613777399830) (lf 14564270233) (lf 7379454317788934766616) (lf 10551960982613777399830)) (node (lf 11476942986) (lf 136904835915945) (lf 16643981376) (lf 11476942986)) (node (lf 12416639145) (lf 16846282943) (lf 134151425392676) (lf 12416639145)))) (node (node (node (lf 1204363) (lf 12819284126) (lf 3293449) (lf 107763951239216)) (node (lf 1187857) (lf 53331750363153) (lf 3359067) (lf 1187857)) (node (lf 88859811120685952419553314) (lf 15101264080) (lf 9150404808059149271080) (lf 88859811120685952419553314)) (node (lf 26941055115281) (lf 13429788191944845590604) (lf 14161362986) (lf 26941055115281))) (node (node (lf 2617319431) (lf 5302198343) (lf 3408159) (lf 127556503011396)) (node (lf 46730922074131) (lf 102762974726248130400632900) (lf 3195245) (lf 46730922074131)) (node (lf 57728185999397) (lf 6778560549) (lf 13422362670) (lf 57728185999397)) (node (lf 1466533) (lf 68727597867093) (lf 91268994875406) (lf 1466533))) (node (node (lf 79791760605869320014209030) (lf 128107668906121) (lf 3227955) (lf 79791760605869320014209030)) (node (lf 1253401) (lf 6510288969) (lf 10201096216) (lf 1253401)) (node (lf 101716168319113) (lf 16040911015) (lf 15033172026) (lf 101716168319113)) (node (lf 9076653869361651925142) (lf 8121032761) (lf 16375513108) (lf 9076653869361651925142))) (node (node (lf 11476787339) (lf 44535523106831) (lf 3293509) (lf 11476787339)) (node (lf 12751986838) (lf 1007643) (lf 918817895189413912) (lf 12751986838)) (node (lf 59926672416811) (lf 1117020816129425608) (lf 13422788680) (lf 59926672416811)) (node (lf 16711622825) (lf 8389599329) (lf 101166210285606) (lf 16711622825))))) (node (node (node (node (lf 155653) (lf 11585104751532957909034) (lf 3187075) (lf 96768432144426)) (node (lf 1171471) (lf 131405666967695) (lf 3375437) (lf 1171471)) (node (lf 417827) (lf 6510321741) (lf 1116976278794076184) (lf 417827)) (node (lf 25841409253391) (lf 1117020815994978472) (lf 13825441870) (lf 25841409253391))) (node (node (lf 4630585349) (lf 1614019) (lf 3457297) (lf 101167015591986)) (node (lf 1225023082331250696) (lf 123709085556937) (lf 3514795) (lf 1225023082331250696)) (node (lf 1035927981128999074) (lf 1925349) (lf 123156577386536) (lf 1035927981128999074)) (node (lf 1450128) (lf 1648378493627318350) (lf 93467615510536) (lf 1450128))) (node (node (lf 11208351879) (lf 44535120437257) (lf 3309861) (lf 129757942218856)) (node (lf 1243039678052057092) (lf 103367511432038938879508502) (lf 3482023) (lf 1243039678052057092)) (node (lf 101716168335525) (lf 16443547845) (lf 1015854) (lf 101716168335525)) (node (lf 16443187365) (lf 16712114405) (lf 6494019603950962294798) (lf 16443187365))) (node (node (lf 84122371432581) (lf 5302231115) (lf 3391803) (lf 84122371432581)) (node (lf 118757524684936) (lf 14564368585) (lf 1335420) (lf 118757524684936)) (node (lf 128104984289417) (lf 13282196222757368004680) (lf 13690830912) (lf 128104984289417)) (node (lf 35737953558569) (lf 1121531563521802424) (lf 101166076067876) (lf 35737953558569)))) (node (node (node (lf 1106053) (lf 35738356244527) (lf 3318163) (lf 107763548586026)) (node (lf 43433863667727) (lf 1712209) (lf 3457359) (lf 43433863667727)) (node (lf 1466531) (lf 778319) (lf 10603724830) (lf 1466531)) (node (lf 91276186993368266130636814) (lf 16846282987) (lf 1117009264142909524) (lf 91276186993368266130636814))) (node (node (lf 11074084997) (lf 97926681115941660810297348) (lf 3195157) (lf 129754318340146)) (node (lf 11879456905) (lf 696403) (lf 3178857) (lf 11879456905)) (node (lf 1384489) (lf 7852597349) (lf 16643981356) (lf 1384489)) (node (lf 63225610002451) (lf 16040911055) (lf 107761266884616) (lf 63225610002451))) (node (node (lf 22541666230281) (lf 99135754527527676485877768) (lf 3326247) (lf 6789194546121779052586)) (node (lf 10268893331) (lf 2023623) (lf 3342709) (lf 10268893331)) (node (lf 97318121824393) (lf 7449944167) (lf 123157516910646) (lf 97318121824393)) (node (lf 31339772796967) (lf 2040055) (lf 11811553300) (lf 31339772796967))) (node (node (lf 7379454313395251101828) (lf 59928820162629) (lf 3473729) (lf 7379454313395251101828)) (node (lf 3959676955) (lf 16711950553) (lf 123154966773776) (lf 3959676955)) (node (lf 25841543503883) (lf 13282196222757367775272) (lf 15033172032) (lf 25841543503883)) (node (lf 35737953443865) (lf 2056435) (lf 127554355527716) (lf 35737953443865)))) (node (node (node (lf 1204359) (lf 34638576148527) (lf 3211529) (lf 134151828045866)) (node (lf 927820697673220230) (lf 53331750395977) (lf 3473749) (lf 927820697673220230)) (node (lf 1026913085091496068) (lf 15101264080) (lf 136350046027806) (lf 1026913085091496068)) (node (lf 26941189365777) (lf 1941613) (lf 11006533668) (lf 26941189365777))) (node (node (lf 13221798021) (lf 8412634141899923931268) (lf 3375385) (lf 127555697705016)) (node (lf 3422724115) (lf 1728659) (lf 3309929) (lf 3422724115)) (node (lf 57728185999399) (lf 7315693605) (lf 136347495432238) (lf 57728185999399)) (node (lf 92487031319406406267060242) (lf 16846315699) (lf 134149546344456) (lf 92487031319406406267060242))) (node (node (lf 79791760533807327459983364) (lf 128107668906181) (lf 3408175) (lf 79791760533807327459983364)) (node (lf 10671546515) (lf 6510288981) (lf 3219847) (lf 10671546515)) (node (lf 101716705222821) (lf 16577798375) (lf 524346) (lf 101716705222821)) (node (lf 101717107859607) (lf 8121131113) (lf 13959299092) (lf 101717107859607))) (node (node (lf 1171595) (lf 14027432133) (lf 3195205) (lf 1171595)) (node (lf 10551960982613777399822) (lf 16711884953) (lf 1008889885857677336) (lf 10551960982613777399822)) (node (lf 15704875170) (lf 136904835899593) (lf 1015872) (lf 15704875170)) (node (lf 16711622839) (lf 16779231470) (lf 93469628776486) (lf 16711622839)))) (node (node (node (lf 1335435) (lf 4362592313) (lf 3326217) (lf 114361021104176)) (node (lf 26939175854089) (lf 12396644407632502292552) (lf 3318163) (lf 26939175854089)) (node (lf 88859811084653856798556166) (lf 843877) (lf 11274813480) (lf 88859811084653856798556166)) (node (lf 35737416605713) (lf 15906717924) (lf 14161412144) (lf 35737416605713))) (node (node (lf 2617368583) (lf 98531217785703672605851654) (lf 3440927) (lf 129755526299716)) (node (lf 1243006692703223812) (lf 134704738771141) (lf 3309933) (lf 1243006692703223812)) (node (lf 57727112224777) (lf 15906709733) (lf 13825065006) (lf 57727112224777)) (node (lf 2007219) (lf 13724936103172250681444) (lf 93468018163726) (lf 2007219))) (node (node (lf 79791760605869320014209028) (lf 7969930299079227113608) (lf 3309875) (lf 79791760605869320014209028)) (node (lf 31337759285257) (lf 6510288921) (lf 1335360) (lf 31337759285257)) (node (lf 128105521160357) (lf 15503777959) (lf 16643981370) (lf 128105521160357)) (node (lf 9076626847213796245654) (lf 136905775456441) (lf 91270471270436) (lf 9076626847213796245654))) (node (node (lf 1187979) (lf 61028331806735) (lf 3342661) (lf 1187979)) (node (lf 104464276177038) (lf 104576584825608356753915930) (lf 954846692208443416) (lf 104464276177038)) (node (lf 59926403964965) (lf 1117020816129425576) (lf 1117002667073142856) (lf 59926403964965)) (node (lf 16711622809) (lf 8389599297) (lf 107763280150566) (lf 16711622809))))) (node (node (node (node (lf 548869) (lf 11585104751532957843482) (lf 3260675) (lf 97867943788586)) (node (lf 25840603766799) (lf 1071971074416656582) (lf 3457357) (lf 25840603766799)) (node (lf 1351843) (lf 6241820749) (lf 10603577374) (lf 1351843)) (node (lf 61026049810471) (lf 7315742763) (lf 123159530176596) (lf 61026049810471))) (node (node (lf 2483200005) (lf 1613893) (lf 3522833) (lf 107764085456946)) (node (lf 9731956873) (lf 123709085556881) (lf 3539297) (lf 9731956873)) (node (lf 1035920284480454790) (lf 1990851) (lf 11275305000) (lf 1035920284480454790)) (node (lf 11879645328) (lf 1648378493627318318) (lf 96766150443016) (lf 11879645328))) (node (node (lf 11208417415) (lf 57729259970569) (lf 3326245) (lf 134155988795496)) (node (lf 1243039678253408260) (lf 1777863) (lf 3195253) (lf 1243039678253408260)) (node (lf 92919941079177) (lf 16443547813) (lf 136347764326446) (lf 92919941079177)) (node (lf 2007205) (lf 16712114389) (lf 11006148628) (lf 2007205))) (node (node (lf 92919001391241) (lf 13893214411) (lf 3350935) (lf 92919001391241)) (node (lf 118759605084310) (lf 16711885013) (lf 1597564) (lf 118759605084310)) (node (lf 8560118009301034123428) (lf 13282196222757368004648) (lf 112158508154944) (lf 8560118009301034123428)) (node (lf 35737953558553) (lf 1121531562716496056) (lf 104464611000356) (lf 35737953558553)))) (node (node (node (lf 1138821) (lf 35738356244511) (lf 3326211) (lf 114360618450986)) (node (lf 81604190059559036492267526) (lf 44535523156041) (lf 3244369) (lf 81604190059559036492267526)) (node (lf 1351717) (lf 778271) (lf 109961766567966) (lf 1351717)) (node (lf 91277957943850287122137102) (lf 16040943819) (lf 136354475212896) (lf 91277957943850287122137102))) (node (node (lf 13221568645) (lf 97926681115943859833552900) (lf 3277077) (lf 134152364916786)) (node (lf 14026940553) (lf 942163) (lf 3211625) (lf 14026940553)) (node (lf 31338833174565) (lf 7047258181) (lf 1015852) (lf 31338833174565)) (node (lf 11289668611578869858322) (lf 131407344877774) (lf 114358336749576) (lf 11289668611578869858322))) (node (node (lf 40133852274697) (lf 128106595147973) (lf 3244331) (lf 40133852274697)) (node (lf 10671562903) (lf 2023575) (lf 3252619) (lf 10671562903)) (node (lf 128104984289447) (lf 7986815079) (lf 136351656640566) (lf 128104984289447)) (node (lf 34638441930791) (lf 16712130743) (lf 11945787412) (lf 34638441930791))) (node (node (lf 7379454317793767399558) (lf 100344827939109294114947140) (lf 3506497) (lf 7379454317793767399558)) (node (lf 34636696838159) (lf 15101272217) (lf 136349106503696) (lf 34636696838159)) (node (lf 58827831877675) (lf 13282196222757233557544) (lf 1117015860944044096) (lf 58827831877675)) (node (lf 66524816023577) (lf 2056427) (lf 129753378816036) (lf 66524816023577)))) (node (node (node (lf 1335431) (lf 34638576082975) (lf 3227913) (lf 97868346441776)) (node (lf 927828394321764490) (lf 44535388905489) (lf 3359063) (lf 927828394321764490)) (node (lf 1368103) (lf 1843416) (lf 10604216350) (lf 1368103)) (node (lf 35737416622097) (lf 59930162339885) (lf 14161313828) (lf 35737416622097))) (node (node (lf 1105927) (lf 8412670170696942895236) (lf 3424537) (lf 134152767569976)) (node (lf 82814444134824463330082835) (lf 1744981) (lf 3342697) (lf 82814444134824463330082835)) (node (lf 57727112241161) (lf 7852564549) (lf 8322023470) (lf 57727112241161)) (node (lf 1089971177395601554) (lf 2007157) (lf 9529622542) (lf 1089971177395601554))) (node (node (lf 79791760605864921497911300) (lf 128106595131529) (lf 3162419) (lf 79791760605864921497911300)) (node (lf 10671546503) (lf 5973385289) (lf 3416479) (lf 10671546503)) (node (lf 97318121808009) (lf 15638257863) (lf 13422362682) (lf 97318121808009)) (node (lf 135802102669479) (lf 8121131065) (lf 15570108436) (lf 135802102669479))) (node (node (lf 1400971) (lf 1062963875027697860) (lf 3227973) (lf 1400971)) (node (lf 10551960982613777367054) (lf 778267) (lf 10201071640) (lf 10551960982613777367054)) (node (lf 128654337392778) (lf 136904835899561) (lf 123158724870216) (lf 128654337392778)) (node (lf 136901614297257) (lf 16779231422) (lf 96768163708966) (lf 136901614297257)))) (node (node (node (lf 7158066364012550996100) (lf 1441187619047669808) (lf 3293455) (lf 127555160834096)) (node (lf 44531361898505) (lf 114912858317001) (lf 3375457) (lf 44531361898505)) (node (lf 88859811120682653817520134) (lf 942183) (lf 7527172394363048755240) (lf 88859811120682653817520134)) (node (lf 35737416572945) (lf 15906717900) (lf 9126969352) (lf 35737416572945))) (node (node (lf 9597689991) (lf 13893181639) (lf 3473695) (lf 134153572876356)) (node (lf 10182981044251920580612) (lf 134154915848402) (lf 3162479) (lf 10182981044251920580612)) (node (lf 57727649128457) (lf 16443580645) (lf 15033172014) (lf 57727649128457)) (node (lf 16443138213) (lf 13724918087124272316500) (lf 101164599672846) (lf 16443138213))) (node (node (lf 84122371432583) (lf 8560226109437932765320) (lf 3326259) (lf 84122371432583)) (node (lf 10330573028832560988180) (lf 8120901705) (lf 1597504) (lf 10330573028832560988180)) (node (lf 128104447385737) (lf 9076870068535266164902) (lf 1015866) (lf 128104447385737)) (node (lf 9076653869361651826838) (lf 136904835801273) (lf 93469494558756) (lf 9076653869361651826838))) (node (node (lf 1187973) (lf 100948774286038799349235726) (lf 3293511) (lf 1187973)) (node (lf 303139) (lf 2056395) (lf 123155503644696) (lf 303139)) (node (lf 59926672416805) (lf 1049465172316979368) (lf 136353133035596) (lf 59926672416805)) (node (lf 1116994424628641944) (lf 8389402689) (lf 114360350015526) (lf 1116994424628641944))))) (node (node (node (node (lf 155655) (lf 1564735) (lf 3285391) (lf 101166478721066)) (node (lf 43432789811215) (lf 936862535504150670) (lf 3359055) (lf 43432789811215)) (node (lf 1368227) (lf 8389369933) (lf 10603675678) (lf 1368227)) (node (lf 34637770743823) (lf 7449960491) (lf 136353669906516) (lf 34637770743823))) (node (node (lf 4630683653) (lf 46734412161093) (lf 3358995) (lf 114361155321906)) (node (lf 11879456911) (lf 123709085524113) (lf 3162467) (lf 11879456911)) (node (lf 8486322021408760414342) (lf 8929278100447367282850) (lf 524332) (lf 8486322021408760414342)) (node (lf 11879645328) (lf 13503516619794991923246) (lf 97865662087176) (lf 11879645328))) (node (node (lf 13356032135) (lf 57729796874249) (lf 3162407) (lf 134156257230956)) (node (lf 2080579607) (lf 2023641) (lf 3277173) (lf 2080579607)) (node (lf 128104447402149) (lf 15369543845) (lf 12214337590) (lf 128104447402149)) (node (lf 134152768077988) (lf 1117027414004498644) (lf 11140382740) (lf 134152768077988))) (node (node (lf 6198790635083801870468) (lf 1679437) (lf 3375425) (lf 6198790635083801870468)) (node (lf 972878684850667656) (lf 14564368537) (lf 9664200720) (lf 972878684850667656)) (node (lf 8560118009301034107016) (lf 13282128667113555558440) (lf 13825065024) (lf 8560118009301034107016)) (node (lf 31339772715033) (lf 1121530463204868280) (lf 107763145932836) (lf 31339772715033)))) (node (node (node (lf 1335429) (lf 35738356211743) (lf 3350935) (lf 127554758180906)) (node (lf 81605370723237347941498886) (lf 44535523123217) (lf 3375445) (lf 81605370723237347941498886)) (node (lf 10773348921001831055364) (lf 12986944728738600517712) (lf 113260301500446) (lf 10773348921001831055364)) (node (lf 26941189365801) (lf 16040943787) (lf 15033401440) (lf 26941189365801))) (node (node (lf 1351813) (lf 117111747322053) (lf 3293461) (lf 107764488110136)) (node (lf 14027202705) (lf 679955) (lf 3228009) (lf 14027202705)) (node (lf 22542605918217) (lf 7852630117) (lf 123151745286190) (lf 22542605918217)) (node (lf 11289920813158002606098) (lf 7852679219) (lf 127552476479496) (lf 11289920813158002606098))) (node (node (lf 40134926016521) (lf 128107132035269) (lf 3309867) (lf 40134926016521)) (node (lf 10268893319) (lf 1108004269683425430) (lf 3449251) (lf 10268893319)) (node (lf 128105521160359) (lf 7047274535) (lf 12214829110) (lf 128105521160359)) (node (lf 101717107957927) (lf 2023607) (lf 12348489748) (lf 101717107957927))) (node (node (lf 7379454317793767399556) (lf 12249124504285802504260) (lf 3547567) (lf 7379454317793767399556)) (node (lf 10551960965571011592206) (lf 16711885001) (lf 9664692240) (lf 10551960965571011592206)) (node (lf 90068884532267569981440010) (lf 136904835915977) (lf 123153624596544) (lf 90068884532267569981440010)) (node (lf 11511308765289750265880) (lf 8389566573) (lf 130852890460196) (lf 11511308765289750265880)))) (node (node (node (lf 1597575) (lf 12819292319) (lf 3260681) (lf 101166881374256)) (node (lf 927828394321764486) (lf 53331750395921) (lf 3473751) (lf 927828394321764486)) (node (lf 30239724216359) (lf 1843408) (lf 1116979577328959518) (lf 30239724216359)) (node (lf 35737416605737) (lf 68726792233005) (lf 11006631972) (lf 35737416605737))) (node (node (lf 1006706695) (lf 8412670172895966150788) (lf 3359007) (lf 114362363281476)) (node (lf 115460667523219) (lf 64327135043605) (lf 3178861) (lf 115460667523219)) (node (lf 31338833158153) (lf 7852564517) (lf 918844280247222318) (lf 31338833158153)) (node (lf 1515699) (lf 68727329415253) (lf 90169483231246) (lf 1515699))) (node (node (lf 79791760605869319544422404) (lf 128107132035209) (lf 3195187) (lf 79791760605869319544422404)) (node (lf 12282224791) (lf 5973385241) (lf 3383707) (lf 12282224791)) (node (lf 128104984289445) (lf 15638257831) (lf 13825065018) (lf 128104984289445)) (node (lf 105015642841239) (lf 66528306077753) (lf 15838576660) (lf 105015642841239))) (node (node (lf 1663115) (lf 1695823) (lf 3260741) (lf 1663115)) (node (lf 10671538318) (lf 614427) (lf 9150485864056349065240) (lf 10671538318)) (node (lf 26941055131685) (lf 136904835670185) (lf 136352864600136) (lf 26941055131685)) (node (lf 12416524441) (lf 16510730430) (lf 97867675353126) (lf 12416524441)))) (node (node (node (lf 1409359877) (lf 565315) (lf 3326223) (lf 129754184122416)) (node (lf 1225023082331250702) (lf 123709085573325) (lf 3440993) (lf 1225023082331250702)) (node (lf 127004935774343) (lf 106994141370981130044981282) (lf 918826691282436136) (lf 127004935774343)) (node (lf 11879645328) (lf 15906668748) (lf 90169080578056) (lf 11879645328))) (node (node (lf 10134560903) (lf 1646665) (lf 3178789) (lf 127557308317776)) (node (lf 1243039678253408274) (lf 134154714497220) (lf 3285391) (lf 1243039678253408274)) (node (lf 57728185999369) (lf 15638241477) (lf 1117015860944044078) (lf 57728185999369)) (node (lf 1515685) (lf 13724936101522781798484) (lf 129751902421006) (lf 1515685))) (node (node (lf 92919001325703) (lf 8560262142083443769480) (lf 3178809) (lf 92919001325703)) (node (lf 10330573028832560988168) (lf 5973286937) (lf 15033720928) (lf 10330573028832560988168)) (node (lf 101716705222793) (lf 1908841) (lf 136347764326458) (lf 101716705222793)) (node (lf 9076653868811560468630) (lf 1121531563521933528) (lf 96768029491236) (lf 9076653868811560468630))) (node (node (lf 1679505) (lf 100949364644900102929465358) (lf 3408201) (lf 1679505)) (node (lf 319523) (lf 16778936522) (lf 136349643374616) (lf 319523)) (node (lf 26941189316623) (lf 9150634525732254580904) (lf 13691224140) (lf 26941189316623)) (node (lf 34638576115755) (lf 8120967233) (lf 127554489745446) (lf 34638576115755))))))
set_option maxRecDepth 524288 in
private def p11456 : Prog := (q (q (ReplayFast.packedGroup 6 0x14f40c8852887db1024224438b88f208aa1b5c155073d093e127836a86870d0c24c430d879e0fda071c30d01c50abe17182ae84df0ee413742218442133a17bc2f702cd0bee10a848085ef124c03442af88ea0ac2124c2e70cbd08160b4820484770b2417b41f7858e12e202dc03d005201aa02cc43b0491000602c800100b5038e07582fa80cb07dc0324061819e018407140b5855e02d2110c221047505c60a584c480f301e40b842f982aa0412101c157074d03c61f680f083bb035c0ee420184060be4100432786e2129a15cc35107160c9a07fc0ff0571131605584c48ceb10ac256467386ae048a338c3af0361120607584808cdf0d040ae802b020905460a883570082049a336c359024519ae01b80548cd30cdc1d783ba8ccb00e408e42d3893a08d616982348a3b09ac28e465186ce1936230844a89af0d6408344d385e60f92252c25108e900b612a833f005a044a137c2d504dd109621284a487db0b4c1f644d182f6175a25ac3590969133e2598366812701cc0494175853205d206ac07d099d034e06a80d2854b0a9418b426f860a089c1374175809a05d21f6c3ed046913360068068801310b400444c580821992027c04f014108d6180823489870d441f544c187d60fca25fc21501e503be04380ef021d10de1bb83e48613012c18443ab87560ea4193426f850210dc13742fb87d20bea142c0cf00d508f611e8284897b00c411844b9859a039225ac0430251019603280e089530f2c1f944a786ea0c9a24dc347046d1266018823685ef033c33440ef85ee03ba24bc2e10629124e0208164891300c411942d9886a0b6223fc073010111be1778666849708e404382d908de092a174c2e90629076606b83cf042e076223dc077010110ee23f828085b310ec24482d884fb08e413e443788f6124a069c0d300390f161a1823286330bac18c43ad85ee09f205bc0d3016d0c4618883ac86d70cfc119430b880210a2184c1e7086d0b6618583c4835b0d2c1d2419586120b620c9c1950325040e08181ac857304d41b540f3861a03ca0d9c103036506be08181ae8363040c0d8411b81fe046a08cc0ff023105be080816e8453087c114422b843e08aa116c21f045909f6185827c85030aac15c40ef861a03ba07ac30d01e909fe1858280821f0c2c13f40fd81fa043a20ac4cd08290c3e269830e890b134c262447389a611ca215c4d3085511f626984b888f7130c24244238986108a17dc4d705f502d626b80b488a3135c228446588ca1302230c465096910b6232847a8477126c11d441d8936107220cc49b0831109e25f8460881b12fc216431f89a20c7a200c4d10801101626884bc863f129c18f430f89520c7a17dc49905f50b0e24b82c2847711f411d40b5884e02d2004c40d00110afe202800885670d3c08ec0ff023903c618680f0846b0c241874109804e1942083c1070c9901d608480748227088c11a40b7856602da082c1050225049e08381268253041c0944171821205c2092c1070249048e08381228243041c09042b185620afa118c223046108ce111823282e704240b941b5821606d232ac1070ca903a617480e88cd3007406580e28ccf0f2c1f242bd85ca0ac415e43c581de0bdc13e42bd878a0af221bc0c902eb0b6c18480df086e05d2332c02900cd133e03d801c8873118c21c4481861a031c078446f899e120222cc4cd08b11026004849b081110962378424890f135c2434663886a11a2330c2c9059a0f8a17fc26505fd018e06b821701f10176031805d00390b8e15882e289ab0bc4072446389aa118a176c2ed0629125626b84950585122e261848a8943013406f437d86ae0df224fc04d0b490b6616c8299061d10de24f8435899e10d21f6c4a1086d0fae1f683eb064d197e15882bc89230cec1cd406f818e1242036c06d001601ba32ec35f03c20f92251c2f301c9128626b849c81230354048446d8942128c236425f847a097a248c30d041a03ac078447f8922135423f4467886e135c233440f87960f1417283e282eb0b6c187407580ea05d21adc10706b6103a32dc33d06f5093619f824d06fd19660dd83e08caf07241eb81ee83af03340eb82188cab0d5c0a6864c88f3126c23c411181fa0442138c27105fd132e10f82b70455103e023812687cf103c26543e187c20b1c1f344af899a12ba200c4010011194e26284d30959194610f8335056e08b222ac4d108a9193e1df80c30817102c2644237844608da263c477080f12fc263440381660ebc081847108ee100c2038455085a131c0d783bd03d20302326c0430249111e2688446873f04141a2839e835b02cc0d6445f88aa134422f4475844600cc1a3823288af111c201842f89560d92205c40b085d0e9e0828341073f00bc089439d89a6115a130c1030266072c1308007035d0b8e17182bc871b133423a4383820a00cc1a3811282eb0e3c0ba431385c20c4a191c39d06460e7a1c0c1010076060c08d436d8842025e26b8436812b0254008809686d700e41a7811a85430a8418b42a785d20a9c1894091812203da18dc38306420e020c9c1930a4d094e1758314849b094c12682ce84c30d3c08e425d84c20b1412e4311871a0e2c17f42a386da0c6c1b54287847a099414e828681d30a8c18840e181d20b24070438786960e1c1d34379867a0de203bc07705fd) (q (ReplayFast.packedGroup 6 0x11cc0bf85bb014a00f404d80690492099c22485c90212182a010c1c50c2619bc30783830c1606e40df86050b92181c1d78027056e0f5c20181c302120904133860d015a026a006c01d0bba00ac17c8155068a0d1c309860b01560034036808101b2099c2e48109004e0adc0d8401d82fa05ec30180210b4602ac157817b003a00942e4401d82f61724086836102f600842d1817d0c060ccc1c980e5087e11042228447081a118403382e30272007411f812f06cd00760558029034a052c2f9801d00d200d401e803f056603dc0e481cd0432182200ec14b0be600a406c805f003a01cc2dd803b056607240e581cd0c0a18240eb80f70431007600d80bb0c0a02c4003810b003a0acc19281c90369019e199817b02fa180c01085a3021a0d84072844308f202ac014839302c6019c096828505e60c6a096c17b0042168c199810d072608fc12a8257065a1834135822880cf00a40368067047e0954040832d01fb099c11440e5815600a407e812d025604e42f9860f02a201040b880d100d60964072412f86920d3c2f9804102960492022c02d02c60954124806c804304340228361026e0e4c097832d004205ec0be86030666120421f84410886103423c841903e608a40ce823f0c1e17240848613067a06ec30280b306de17cc0a6837c83e704dc010832b01b602ec0628007044e015a022c393021a04bc196817b066605f40e081b7066a0cac0228605066e0adc1d784410886101c23c83bf072e0422097c17b02fa0e4c022812f0656036c30381f30382184a0f9c17d02f60e4c022812f0656036c30381f3072605f40bd804506560cdc2208407087e1154059840b039207f41f7866883fb0e4c0be817b008a0cac301812f01b6181c06c83d103fa05841e982e2827702cc338412f82f617240bd8333072600c4010824d01f9011609d8137025e183c0228606849b1104221840d08320dec11f80c5056a093411882e304cb09cc132437b80ae001c05d432d865a179a1b0c5e302f6181a19ac61302f6191a196c63b02f6182a195c4d10b910b8e307817b0c8508de19f8233806208cc171823685f300ac17c42af82be069a13fc27f038217c213fc32b07a60d8a132c2470c1908ee1eb860e83c7099415141b184fe03120bbc4ab02db10141d240c38646026e0f1823b0c2204040bb85ed005e175c04081c500e6191c15781b90b7e126c315863b01660ebc10f8335056e009c27480c3013610a421885b108aa10b41f3866f0362132c1de864302da0d8418f423b82fa05e42ee802f0b9207141578613065e06e4302823b072e06fc303849b0c160adc0138403021108ee2e482af0c26053c24d860a83c7180c30f817b0bbe00bc2e5837b03c60e540dc81c50c2a1884157823b029f0adc013814e83c700bc0dc81bf065a159430a8617039607940f185f509f2147c0a280e086f707141f78620865b172c0dc81c50c2a188415780b30816116c23c81090477126c30c42058cc608720fac2ef079a07d421b40e7805201a2027c425009d032e10e846700dd01f62a7854707fa0fec2a582530a9901ee21c820480bb0bcc03d807d01ce017406584a281cf08ec073419d865a067213ac457023508be1178389073508be117827485270a4c11a435b8ae20fe42b9431b863605840b180e086af05cc03a83f286a7029c07b434183de117c205433b803e0cac12282b7045609941b4420587d20812066c0cd067307ec251425b87960fda126c33f0225090e1358243045107ce0db860483870adc26584c70779061e2db85e5030e17720a7c3af0166193a091c45d07ce04461f783ba808b053c0d0804480c30ff429440458246053c2e585f500c219cc0e7861506820d5c022837f047e166c0e481d3049a186401380b3038618842058335056e0e2c22d404586ae166c02240618bea0d5c2cd8123029e0184022c3dd03e60d6c0938045059d01862e585df0bea0d5c091814f0222049c0fe8061063504461ab859b0392074c0e7824d0c2a1864088865b0c41044619c80b3004a0adc1d7840b08b6117422a847907ce10fc084822b077e044411f839706fe0cec30f4123829e0d4c12d81d50245096e0a785f50932096a165c3ef0731096e1a983db05960b1c18d837b067e096c05781a68933053c2fa81a5815606920a7c161029e17d2249c493093214fc1fd852e89330ff41fc8532892715142a083ff0a690036008800d00d5019e008800d00cd118e05980c088170ebc0d74337866e009407e436f83960dba096c12d01f90f8e16f84a0875b12f42d5428581ca0a14070439181660adc1d780c108160efa1b9c0c104fe08b200dc0b30175003e00d800f010104a60b38165008204a21b7c44708aa199418e81ae8403118c10042f186520d3c123836685cb0bcc1f1417f807605fc08d42d38be2171415b85e682e70e440b940bd861602f20cec245045103d61b9836f07d5013e0ce804e81df021c04b848701ea081c1fb83a101dd016e052805a80c30bc4030429d85220b4c14880f484bf0bbc1bb825e8097012c14e42c185ca197a14ec1e701bd03d62438097010e03d407982c1075909fe206847684cb11cc25640ef81de0b0413f408581d6021211ec265053a08f2042c085097d1206010833301f911261a38112887707c425a4197832e148a170c2e10cbd028e14a80a28813) (ReplayFast.packedGroup 6 0x42406c81b080770d3c1988183007609d201ac59f00520404059805b0036036403680690256046c01a803d069e16dc1c0807107d9016e059859f00520404214840d00be01ac02d80350b6e01c415f405f88aa111c095811b069e072c08c8169020500260138007048a08fc10f800d02f204040e281b9001218842d9862d02aa00ac055806b00b602cc03680350b820364038830b003500260dc8027000e091411f821f001a05e408082b7001216a430b862302aa00ac055806b00b602cc03680350b7a036403880bc801306e40038241048a08fc00483d7056e00bc02180550b4e0554035806d050a010406784a305ce019c2fb4055856e009c1988403045a0e5c0a74043815602bc2d64009856e009c0038241048a0cc400681790726169430d8615015a100c04d82670459001e0068179003a001c2ef81c5037e0442003c007001a00240214025815601040b8812700d6034426a400986be0cc4112821f02020e7c0dc81bf033e02ac05380af01c2015412e802500e216a431885cf0c46008c01b824301660022012c0250bb216cc06d813f09e100961eb805f0b3a17341d7802480ab17042da80b50b79010e003835f044a003400e80550bb6024c2db80b9008606240c385ef0cda067c0e880ab015e0d842cf85e904ba04fc28e404386be0294092835900850296112800b0022010404080af0bd20974135853680870cc41c285ef014a17bc1a58043044a08ac16980e502ee167c2f7834b06ce04fc0e085e281cb17141a5817101b205b421481bb00361782052c0a508e102e6003807f033d029620281ac8127029c0cf4055801a0e140bc8101003a0d3c04980b90b3e04d408780a5070205ac0c280548173001c0d24093803a010e01385c4800f003400e80070046009c2e2804302f20554085404382f2044c2d24007801a05e400e8007063a0d3c05c8007069e0c7400e811b01fa00740068179070a001c021834f023600dc09583310bb605241b08093048617a405781a2812710b420d805701b61712021c34b069e04ac19880e5023604bc2db85db0bde029c021809304ee0a0c2f4826b048611e41c684bb096612341cc82a307f20a6a097c34f063a03f60a981410bf20714012860081cb0d3c18e80b98bbe044c2fa810b0286071430b80250c41001e095800d02f2007405c800701ca177c08985f50216050c0e286170c420f5c19d85ca81cb02e4003812b066203940a0812d0b720da40178073014e12b4040847301f9039600e80b9000e04ac198800d070a16dc2ed80a7008605241b0809301ca08a423c84b307b20da2072c2770b6e0cc413585e906ce0a0c25585ef080a0e8a05cc12b021e0cc410f800d02020074038838101ca12ac25684b308e61064115822904ce04bc08d803700ae100405c85c702821712097c12b001a05e400e85df0bea030c0a280990cd61692072c12b01c904b60a981410bf20f5c0e286008237046c2d081410b3d046e0a581550bb5043e1988650800f04ac08780a5066200340bc801d0216044c0aa815f021a0d84133822908e211dc23c85c5088e1034259811b02320da400381e90175044e2ef8159038a044630b8621016a172a087c12b066200341c28179020200740b58183030a01540858367095a11cc114826704d6043406180ad0c3504360aa85b7005202ac23f410b8b3e16940a985a9038a16cc2ce80b587ae017a02ac331043e00e407284ab095a12cc223831f080211cc20c8665055a090c0ce822b00ae015406481ab079209a416b80b9013e10842118487016a043c17a8221058503961988366814b0d3c12283310ca203fa02fc0270662017c0e18479063a12cc1b140678266148201fc4ad090a0442012c3d70662008c09f81e304520e5c1dd86530545003601f860b0662003411f801d004a177202fc0270995009601280270b9100fe006823f003a17741c1812b00be181c01f85a30cde051430785f306520d3c1b384ab038a06e422384550c2618141d78260807f017c303801d0bba00fc0e2861280bf00740df85dc807f00742ee83830256003411f803f0be6051c30783d7054612b425985c90856106400f80db06f500fe00e85dd070604ac006823f0072172400f80db00ae104401f802181660dba006c01d0bba00342d1802100be04ac0ab814102a6183c2f9860700ce182c0198347014a184c1eb811308ea09242e482c101b6099427b40a580660d1c08982b5037a1724302801f01b602cc231836f0851019e010801d0bba017c0ab860f001a0ca42d18245004600960e280250b91017e00e85dd00be0e9c307405f801a168c00e85dd0706182c12280230b920e0c3058331073e009630982b7099606e40df86050806181a010c00d0b4600742ee860300420e9c1c1860f0c1606fc122813d0b92181c07080db09e10086095801d0bba00bc0e28613065e00342d185c9003e00843058449056a06e40df86050c0e02cc1d780db018210a4218836f07ce17cc1de81470475008600f801d0bba0714309832f056e008423c84b3004a181c201803f83721812012c12b0286056c2f9860f069e09141b34021803e00742ee81c50c260cbc2658109048a0e5c307815b0c0e06e406d83910c09003600e85dd072600ac337860f0652003430181c50c260084095814502b217cc303834f07ae0d9425584ad088e))) (q (q (ReplayFast.packedGroup 6 0x76063801c8047013416e80c704960f6400f4021842e0c3200fc087051e08e406382d907c5007616f804d0495006e16a8227051a08e402c401983ca004e10283e2801f0f2c17780f507c9001e1e5825b09860fd2002c00704a60014293400d8192012a004c2970611001e295852707f614b2002c0610a59000e10e846d0469000600e800d0002001c2f3800306c205e42ef80210bd2001405580a70b3e16dc01b809900fe171406d801f00120144029813f047e17ac19f84888013171400f80db0826106c2158461003617840dd85f1046e17ac1eb8247027e0a8a002c01d001a000400385e700060d840bc85df000a0f4401082230b2a002417e83d90bd60cfc01181bb07620f1c00985ef06a20ae41bc822f001d004e009801880470f542f8401987a2071c1d883c70626124a009c1850076067a002c001003a00340bc85df00060d8400385e7004217a42ca80050bc2004c2f583290012171401185ef0696006412380db003e0d8c33a801a80470fc42f2821b03fe154a00cc34b033e04ac0134013803a0034001800106c2001c2f381790bbe00142f08031038e004c2cf825502c600b403682bb0509004e2e280b302f2177c02480db003e038400d842909b200d2002c1bb0b8a17c400285eb008a167c07080db07de1402002c0210bd206ec2f8832f0b8a00c42ca8385020200241d980130046001425584ad01b2036c223847d0b3e05c42ed834f070216dc039808104ce0b2a009c12b033d001619785c5004612b4258847d0856109c0f781c9036a004c00c80b1010202ec05f8267000a007c1cc83b7061e0d241a7811b024e176a011c2a306ca091c1a4834f0b3e046c01285da804300c42ca80af04e6093c04085eb003201cc03b85c5008216dc11f82510b3e036c00f813f006e015c20984170856109c062801b056a17841a183b30be2195c0da40018006001c00681790002186431781c50c7a080c31c83d7004218dc05785d10372189405983af065e008c09181ae8047072c2fd8141033d00860bc8619040618e401781c50c7a18bc1eb832f0ba2008408281b9064218941d780b3004616ac01285fb069e04cc0214023827e00fa010c1c502f218641018639025605540a085ab0bf606e40114001800600340bc801d00660e0c0e2812b037200ac30b86210b96185419783af0166000430d80470c3a05740a385a50bea036c00f8021007210442148057018208fc15a8448808f02cc1d7832f02560f5c01f85a5028a17d41a7804383960d940d7839d095900fe1eb80b3048e036c00f82a3095a10ac05d400180660e0c0958273049e11d424d84a50186187411f82b50b4a02641eb83bd01b6000420c84c880570d1c0dc83830256071417c8157028200ac01f863f0c62189c32085ad0ba617f40e583d701b602cc1a0403f84e608ca015c3830282055c1a382f9037204ac0e283850056175432286290b5e18cc2ff80db003e02cc19780210072072c25b8411085201441a0805701820a541dc839880570e0c0a0834705f206e409581c5065200ac08d812d0c0217dc12382a3075e00fa015c32902560d3c01185a90b3a16cc2d383d7004f017c2174023869e091c01c82f1095612cc2238455083203fc08e81690046072c2e7813b0c69008e31185cd01b6007c02b4003800e00340bc801d037e008c19485df0bce00c401580030bd209cc04080730b6e009c0d3812b0292176c1a7818301fe112c2308041047e0d9a020c231078a0b8415440038056000c157859e800700ac2ca8329070a091c00185b70012010402185db008e0bc42f784ab088e03fc0c083f10bc9011e1a583670956111c0c280fe8087052404940418256024a001c049010601c401b809d000500ae1948385013202ac05380af0b3e16dc2f48071006e000e00185ef031209ec1c3802b011d000e2cf85b7048e01042ed8149006e01c42c985970b2a07841ac866d024a07240ea81cf03a6074402385e10bca061c16781ff05a205bc226844f08b212bc20a841d011e023413c80ed04fe0c741a681b3092a000c059843301ba014a020c34f026a0d9c32683808057119420f4009806209c423d4007801a05e400e80070012008e0df85df0bd605840d0400980120124003800d003a00ac1b085eb01c2171406d81790bbe008c10f8041037617840598035085202ea01ac0350b6e19542ed813106dd010611282d30be2171406d82b107de13ea01dc14d0bb500d60808071006e1002015c009000e00d40e286450c66008c2ea80db005606e4314402b856e0cc40154035801200340bc802306620e9c0e281570372185c2e586210c2a036c15b802b81660e441cb83728013001c0068179003a002401580350b4a080c2d740358cde18cc0e286450372175402a8628805700742cf801d000e17ac00681790bbe058c0d24009837e177c2cf815f0349001e0068179003a001c12282410012009e0df85df0b3e010c1574009800e091411f800d02f2007400485c50b3a173c2e5815500560dac055806d00d60a140dc85d903ee010406782f30b9a0f5c2e381db0266072c28c4009800e0904122823f044a087c0068179003a009c00485df0b3e0d840218029006a17840dd85f105a60ac41eb803b00da01ac142804105e6019c2ed403b8b3e00a40bc85df004e04ac08d803b0b6e043401e826700d2) (ReplayFast.packedGroup 6 0x13f2000c0150006001c00582bd0012001403580710042065c16b807d041207ac005821d08d210d400684eb000205a429e400980c600540fc8003000e002c002807d03ca011420481690002068c012864a8007001c02a80090006005415e83cb000e002c04d804b06021454272820d002601640fd82e509a60f041e180170a4a0174277829d0b06024c1f9805f05fa003c1aa808b0512020c018401783f60f2c17283c30782134c272806506e20c9c277805f07520a742c1401380060024003851501d6083400a82bd0096002c063806f01e2025c24e8013019607940f5807d00e207d40458293053215fc03f806c802700140c880448007005406682bd000e002c00480050a0215742c482db0a8605a41058191003201f406481e5043a000c234828b086a037c024800109de004c148800d0116160c12f80708003005c03f8323000100261fe80078012001c06883390029001e005856b06b600241e581fb0036002c04d84d305ca137410c83c3000d006e00480cd003a002c1ad856c8013006c0058009003e15bc2798551004214bc28480110a4d007e005808f09ea002429380630016007a010c0610042135c013400f81ea003c0e0805a8013002c2b584f50012002c0114009802a006c004402580ea0142004c2bd0016012c180854700e2079c064808f05b6149c012800d02ea0c24004819908661584148856308a2159c143823d0086023404183a104260632012c08f00e2151c293806d0122010c0d08017024200aa00dc00b0ad6002c00d84f50047023c012804280370054011801b03e219640ec4023801615ac00d800b06b60dd40478023008613d4012c0050ae6004402b40238136085c01680068037002c2b5801b0016023a00dc00b000a006c27a801f8ae6015c008804280370054005801f0376071405b809b03f2103c02583c307820ed400283cb09ba010c0b4801b07ca0b2401180250101008e0fc83cb07ca0b24237805f00f2047c011802586a6068a011c0d50051006e26e835f06e20ddc19383eb00be15841d4838f0ace166400d80230ac5007e0fc83e10cc20dc41ba801e80470bfc188401f8016026c26e805f008600dc027401d87a2005200cc01d0032114c0d48200803b085c06b806101f60454034401980c20084013804103b1005e03a8047059a026200ac00b00cd0046075803305f5002e01c800b0022007c15082a704a6125c2c885130ab6161c2c080230aed004600f82a1054e125c00885730a16154c2b3856900461582008c01f05420a9c1fd85150aba15e42c180eb005e150a005c0050072002c1298571062e0a2c1748497001600541cb856904de1582005c00b04a601ca005c01505da066c174825307f6004412982e905da018c00580170346027427f40118a2600442ad8019007d00562b984ef04a60ba424b82ed002a066c012858b0a0615ec0268227003a00f2012c2ed004a00ec280402585da0094280403d8a2e157c281857b00330064037403b83da066c28a855d041a032a00bc2ed09ee15240f2801680730054129857f0ac60fec2be402583da005a00cc36d0031008e1318024803f0c5416480f701520c5a00ec00b0759006602680a2802f066c18a80170592108c07c846b040e087200bc317062a0a2c16480f70106027a00ac2ed054a094c03b801509ea00541298010802b03a400a80190ac2142c00b8567003e008c00e81e10ae20d7c03d4019802a03a400c8319053e0f2c1758005007200f401d85570b0600d429d403d8aaa15e401a85388073066c28685070a1e004c03e81a30072025428281690112170a01dc01f0cba007200cc01501d200140cd803f00760c5c14f801900fa0f3c01e4019818e083c00c403d807a16041fd8582807700ec28a403f807e15e201ec087051e03bc2108052802b03a418a801505d6068c002803d007e013404e85a5032614c201fc03f0ac100f62b9809d0af1005e14f831680270794064820900250056074800a80230284280400b8016005c073400b81ce00440058015007a0212050c3fb09fd02760cd849e8127026c049405b8796016a008c0110999026e27184df07fa136a04cc17307e5024e01683aa811f156402a8552811b01c4022811700f9015e02b850a811715e41fe857480db13ac03684e6810b034c07b408182ca0d6409440298052059a038c51b0a460ff4292406780e2019c2c683fd0b21019e1ff806680f70bac3334079858a0b1c1ae84c080ef139c039c07309d901c61ad856a805300a417b406181ae085c1e7806080cf0fec2c7406180ce0182017c02f011601c421e4031853200c200ec28f003901c6245807080e70fec277407184c60a3413e406d87fa13ba035c04b0b0901a6041818a80cf06dc0ef4061879e085c0ee405f87d612a202dc2ef07bd015e02b851080b30ff4280405787fa145202ac3fd0ab9014e026828f014101460b984a8809f001402381690001012e2c483fd0ad1008e147802280030004308404780f203da022c53d008714c41fe854280830d6421d8106807f0fec2bb403b87f6144a00dc30500350026181800880730f3c1ab40378712124201ac0eb010a00ce10a807a8063013c0ca402f81160844079402d89c213741fe84e4805705a408b818f0c91009e10b80d701f5009614683070556089c16a80e30906123c13683ef0501)) (q (ReplayFast.packedGroup 1 0x2c2ac4001802a000c00080050016144427e81fb0a52137c270805d09d600d429e40058002000c00585110a52004429e4001802a000c0058001019a) (ReplayFast.packedGroup 0 0x180010016163a000c0030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11456 : (runProg 5 (evenMask 217) (s11456,get4 s11456 0) p11456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s11456 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1487 u30 30),Z3317,(R (R Z7318 u16 16) u80 80)⟩,⟨(R (R u70 Z296 70) u86 86),Z2021,Z3654,(R (R u70 Z296 70) u86 86)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2330 45),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1159,(R Z2679 u120 120),(R (R Z5847 u56 56) u120 120),Z1159⟩⟩,⟨⟨(R u1 Z38 1),(R u49 (R u1 Z1694 1) 49),Z3392,(R (R Z7341 u16 16) u80 80)⟩,⟨(R Z378 u16 16),Z2084,Z3762,(R Z378 u16 16)⟩,⟨(R Z983 u87 87),(R u113 Z2506 113),Z5405,(R Z983 u87 87)⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),Z2787,(R (R Z6765 u16 16) u80 80),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1849,Z3493,(R (R Z7386 u16 16) u80 80)⟩,⟨(R Z483 u26 26),(R u43 Z2223 43),Z3825,(R Z483 u26 26)⟩,⟨Z1016,(R u113 Z2552 113),(R (R Z5579 u87 87) u126 126),Z1016⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u90 Z2976 90),(R (R Z7066 u16 16) u80 80),(R u94 (R u90 Z1346 90) 94)⟩⟩,⟨⟨Z176,Z1889,Z3585,Z176⟩,⟨(R (R Z612 u74 74) u80 80),(R u107 Z2269 107),(R (R Z4696 u56 56) u120 120),(R (R Z612 u74 74) u80 80)⟩,⟨Z1033,Z2636,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1033⟩,⟨Z1413,(R Z3100 u128 128),(R (R Z7296 u16 16) u80 80),Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1573,Z3325,(R (R Z7324 u16 16) u80 80)⟩,⟨Z310,(R Z2048 u111 111),Z3683,Z310⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 (R u43 Z2383 43) 45),(R Z5272 u96 96),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1164,(R u113 Z2708 113),(R (R (R Z5858 u56 56) u120 120) u126 126),Z1164⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1754,Z3412,(R (R Z7348 u16 16) u80 80)⟩,⟨(R u70 Z383 70),(R Z2101 u120 120),Z3767,(R u70 Z383 70)⟩,⟨(R Z988 u87 87),(R u49 Z2523 49),(R (R (R Z5499 u56 56) u86 86) u120 120),(R Z988 u87 87)⟩,⟨Z1254,(R u127 Z2827 127),(R (R Z6769 u16 16) u80 80),Z1254⟩⟩,⟨⟨Z141,Z1858,Z3505,Z7489⟩,⟨(R u43 Z522 43),(R u107 Z2230 107),Z3848,(R u43 Z522 43)⟩,⟨Z1020,Z2575,Z5677,Z1020⟩,⟨Z1360,(R u43 Z3015 43),(R (R (R Z7175 u16 16) u74 74) u80 80),Z1360⟩⟩,⟨⟨Z189,Z1949,Z3616,Z189⟩,⟨(R (R Z617 u74 74) u80 80),(R u107 Z2273 107),(R (R Z4890 u56 56) u120 120),(R (R Z617 u74 74) u80 80)⟩,⟨Z1044,Z2652,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1044⟩,⟨Z1423,(R u45 Z3115 45),(R (R Z7301 u16 16) u80 80),Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1580,Z3351,(R (R Z7328 u16 16) u80 80)⟩,⟨Z331,Z2058,Z3708,Z331⟩,⟨(R Z908 u26 26),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z5303 u56 56) u120 120),(R Z908 u26 26)⟩,⟨Z1203,(R u113 Z2725 113),(R (R (R Z5869 u56 56) u120 120) u126 126),Z1203⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1779,Z3420,(R (R Z7356 u16 16) u80 80)⟩,⟨Z406,(R u109 (R u107 Z2129 107) 109),Z3797,Z406⟩,⟨Z997,(R u49 Z2528 49),(R (R (R (R Z5547 u56 56) u87 87) u96 96) u120 120),Z997⟩,⟨(R Z1279 u26 26),(R u113 Z2924 113),(R (R Z6775 u16 16) u80 80),(R Z1279 u26 26)⟩⟩,⟨⟨Z162,Z1876,Z3536,Z162⟩,⟨(R u107 Z548 107),Z2242,Z3866,(R u107 Z548 107)⟩,⟨Z1025,(R u113 Z2602 113),(R (R Z5712 u93 93) u96 96),Z1025⟩,⟨Z1391,Z3052,(R (R (R Z7181 u16 16) u74 74) u80 80),Z1391⟩⟩,⟨⟨(R u1 Z206 1),(R u70 Z1976 70),Z3632,(R u1 Z206 1)⟩,⟨(R Z747 u16 16),(R u107 Z2277 107),Z4943,(R Z747 u16 16)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z2663,(R (R (R Z5783 u56 56) u96 96) u120 120),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u90 Z1441 90),(R u127 Z3252 127),(R (R Z7305 u16 16) u80 80),(R u90 Z1441 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1619 u87 87) u93 93) u96 96),Z3357,(R (R Z7336 u16 16) u80 80)⟩,⟨Z353,Z2067,Z3733,Z353⟩,⟨Z958,(R (R (R Z2486 u80 80) u111 111) u128 128),Z5360,Z958⟩,⟨Z1213,(R Z2755 u56 56),(R (R Z6242 u16 16) u80 80),Z1213⟩⟩,⟨⟨(R u1 Z91 1),(R u43 Z1789 43),Z3462,(R (R Z7378 u16 16) u80 80)⟩,⟨Z463,Z2176,Z3811,Z463⟩,⟨Z1004,(R u49 Z2532 49),(R (R (R Z5555 u56 56) u87 87) u120 120),Z1004⟩,⟨(R u94 (R u90 Z1338 90) 94),Z2958,(R (R Z7054 u16 16) u80 80),(R u94 (R u90 Z1338 90) 94)⟩⟩,⟨⟨Z166,Z1883,Z3557,Z166⟩,⟨Z565,(R u43 Z2247 43),(R (R Z4107 u56 56) u120 120),Z565⟩,⟨Z1029,(R u113 Z2614 113),(R (R (R Z5743 u56 56) u93 93) u120 120),Z1029⟩,⟨Z1409,(R u64 Z3070 64),(R (R (R Z7186 u16 16) u74 74) u80 80),Z1409⟩⟩,⟨⟨(R u65 Z232 65),Z2003,Z3639,(R u65 Z232 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R u45 Z2311 45),(R Z5034 u126 126),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1099,(R Z2675 u120 120),(R (R (R Z5812 u56 56) u120 120) u126 126),Z1099⟩,⟨(R u90 Z1454 90),(R u64 Z3276 64),(R (R Z7310 u16 16) u80 80),(R u90 Z1454 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1488 u30 30),Z3318,(R (R Z7320 u16 16) u80 80)⟩,⟨Z300,Z2032,Z3671,Z300⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2331 45),(R Z5054 u126 126),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1160,(R Z2680 u120 120),(R (R (R Z5848 u56 56) u120 120) u126 126),Z1160⟩⟩,⟨⟨(R u1 Z39 1),(R u113 (R u65 Z1714 65) 113),Z3395,(R (R Z7343 u16 16) u80 80)⟩,⟨(R (R Z379 u6 6) u16 16),Z2086,Z3763,(R (R Z379 u6 6) u16 16)⟩,⟨(R Z984 u87 87),(R u113 Z2507 113),(R (R Z5408 u56 56) u120 120),(R Z984 u87 87)⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R Z2808 u56 56) u63 63),(R (R Z6766 u16 16) u80 80),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1850,Z3495,(R (R Z7388 u16 16) u80 80)⟩,⟨(R (R Z484 u14 14) u26 26),(R u43 Z2225 43),Z3830,(R (R Z484 u14 14) u26 26)⟩,⟨Z1017,(R u113 Z2556 113),(R (R (R (R Z5582 u56 56) u87 87) u120 120) u126 126),Z1017⟩,⟨(R u90 Z1348 90),(R u90 Z2987 90),Z7095,(R u90 Z1348 90)⟩⟩,⟨⟨Z178,(R u45 Z1892 45),Z3591,Z178⟩,⟨(R (R Z613 u74 74) u80 80),(R u107 Z2270 107),(R (R (R Z4714 u56 56) u120 120) u126 126),(R (R Z613 u74 74) u80 80)⟩,⟨Z1034,(R Z2649 u56 56),(R (R (R Z5764 u56 56) u96 96) u120 120),Z1034⟩,⟨Z1418,(R Z3101 u128 128),(R (R Z7297 u16 16) u80 80),Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1574,Z3326,(R (R Z7325 u16 16) u80 80)⟩,⟨Z320,Z2049,Z3684,Z320⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 (R u43 Z2393 43) 45),(R (R (R Z5273 u56 56) u96 96) u120 120),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1169,(R u113 Z2718 113),(R Z5860 u126 126),Z1169⟩⟩,⟨⟨(R u65 Z64 65),Z1755,Z3413,(R (R Z7349 u16 16) u80 80)⟩,⟨(R u70 Z391 70),(R u45 (R u43 Z2103 43) 45),Z3793,(R u70 Z391 70)⟩,⟨Z989,(R u49 Z2524 49),(R (R (R Z5503 u56 56) u86 86) u120 120),Z989⟩,⟨Z1270,(R u127 Z2830 127),(R (R Z6772 u16 16) u80 80),Z1270⟩⟩,⟨⟨Z158,Z1862,Z3506,Z7568⟩,⟨(R u107 Z542 107),(R u107 Z2238 107),Z3849,(R u107 Z542 107)⟩,⟨Z1021,(R u49 Z2576 49),(R (R Z5698 u56 56) u120 120),Z1021⟩,⟨Z1362,(R u127 (R u107 Z3031 107) 127),(R (R (R Z7176 u16 16) u74 74) u80 80),Z1362⟩⟩,⟨⟨Z190,Z1955,Z3617,Z190⟩,⟨(R u45 Z634 45),(R u107 Z2274 107),(R (R Z4894 u56 56) u120 120),(R u45 Z634 45)⟩,⟨Z1045,(R Z2653 u56 56),(R (R (R Z5779 u56 56) u96 96) u120 120),Z1045⟩,⟨Z1430,(R u127 (R u109 Z3143 109) 127),(R (R Z7302 u16 16) u80 80),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1583,Z3352,(R (R Z7330 u16 16) u80 80)⟩,⟨(R Z349 u87 87),Z2060,Z3712,(R Z349 u87 87)⟩,⟨(R Z932 u86 86),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z5307 u56 56) u120 120),(R Z932 u86 86)⟩,⟨Z1204,Z2734,(R (R Z6233 u16 16) u80 80),Z1204⟩⟩,⟨⟨(R u65 Z71 65),Z1780,Z3432,(R (R Z7357 u16 16) u80 80)⟩,⟨(R u1 Z414 1),(R u109 (R u107 Z2141 107) 109),Z3799,(R u1 Z414 1)⟩,⟨Z998,(R u49 Z2529 49),(R (R Z5548 u87 87) u96 96),Z998⟩,⟨Z1280,(R u113 Z2937 113),(R (R Z6777 u16 16) u80 80),Z1280⟩⟩,⟨⟨Z163,Z1877,Z3538,Z163⟩,⟨(R u107 Z551 107),(R u43 Z2243 43),Z3868,(R u107 Z551 107)⟩,⟨Z1026,(R u113 Z2603 113),(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z1026⟩,⟨Z1394,(R u64 Z3063 64),(R (R (R Z7182 u16 16) u74 74) u80 80),Z1394⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u70 Z1982 70),Z3633,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z748 u16 16),(R u107 Z2278 107),(R Z5016 u96 96),(R Z748 u16 16)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z2668,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u90 Z1443 90),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7307 u16 16) u80 80),(R u90 Z1443 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z1632 64),Z3359,(R (R Z7337 u16 16) u80 80)⟩,⟨Z359,(R Z2070 u56 56),Z3756,Z359⟩,⟨Z959,(R u49 Z2490 49),(R (R (R Z5378 u56 56) u96 96) u120 120),Z959⟩,⟨Z1215,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z6246 u16 16) u80 80),Z1215⟩⟩,⟨⟨(R u1 Z100 1),Z1807,Z3463,(R (R Z7379 u16 16) u80 80)⟩,⟨(R (R Z480 u14 14) u26 26),Z2195,Z3816,(R (R Z480 u14 14) u26 26)⟩,⟨Z1005,(R u113 Z2549 113),(R (R (R Z5568 u56 56) u87 87) u120 120),Z1005⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z2968 u26 26),(R (R Z7055 u16 16) u80 80),(R u94 (R u90 Z1340 90) 94)⟩⟩,⟨⟨Z167,Z1885,Z3560,Z167⟩,⟨Z579,(R u43 Z2249 43),(R (R (R Z4574 u56 56) u96 96) u120 120),Z579⟩,⟨Z1030,(R u113 Z2617 113),(R (R (R Z5747 u56 56) u93 93) u120 120),Z1030⟩,⟨Z1410,Z3087,(R (R Z7293 u16 16) u80 80),Z1410⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z2006,Z3641,(R u78 (R u70 Z275 70) 78)⟩,⟨(R (R Z776 u77 77) u111 111),(R u45 Z2312 45),(R Z5045 u126 126),(R (R Z776 u77 77) u111 111)⟩,⟨Z1102,(R Z2676 u120 120),(R Z5814 u126 126),Z1102⟩,⟨(R u90 Z1455 90),(R u64 Z3277 64),(R (R Z7313 u16 16) u80 80),(R u90 Z1455 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1490 u30 30),Z3323,(R (R Z7321 u16 16) u80 80)⟩,⟨Z308,(R Z2043 u111 111),Z3675,Z308⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2334 45),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1161,(R u49 Z2688 49),(R (R Z5853 u56 56) u120 120),Z1161⟩⟩,⟨⟨(R u1 Z43 1),Z1731,Z3399,(R (R Z7346 u16 16) u80 80)⟩,⟨(R u70 Z380 70),Z2090,Z3764,(R u70 Z380 70)⟩,⟨(R Z985 u87 87),(R u113 Z2518 113),(R (R (R Z5413 u56 56) u120 120) u126 126),(R Z985 u87 87)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z2809 u56 56) u63 63),(R (R Z6767 u16 16) u80 80),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1853,Z3496,(R (R Z7390 u16 16) u80 80)⟩,⟨(R (R Z485 u14 14) u26 26),(R u107 Z2228 107),Z3843,(R (R Z485 u14 14) u26 26)⟩,⟨Z1018,(R u113 Z2557 113),(R (R Z5584 u87 87) u126 126),Z1018⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u90 Z2988 90),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u94 (R u90 Z1351 90) 94)⟩⟩,⟨⟨Z184,(R u109 Z1918 109),Z3613,Z184⟩,⟨(R (R Z614 u74 74) u80 80),(R u107 Z2271 107),(R (R (R Z4716 u56 56) u120 120) u126 126),(R (R Z614 u74 74) u80 80)⟩,⟨Z1037,(R Z2650 u56 56),(R (R Z5766 u96 96) u126 126),Z1037⟩,⟨Z1419,(R Z3103 u128 128),(R (R Z7299 u16 16) u80 80),Z1419⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1575,Z3327,(R (R Z7326 u16 16) u80 80)⟩,⟨Z321,Z2050,Z3691,Z321⟩,⟨Z883,(R u45 (R u43 Z2395 43) 45),(R (R Z5281 u56 56) u120 120),Z883⟩,⟨Z1173,(R u113 Z2719 113),(R (R Z5863 u56 56) u120 120),Z1173⟩⟩,⟨⟨(R u65 Z65 65),Z1756,Z3417,(R (R Z7351 u16 16) u80 80)⟩,⟨(R u70 Z392 70),(R u45 (R u43 Z2114 43) 45),Z3794,(R u70 Z392 70)⟩,⟨Z991,(R u49 Z2525 49),(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z991⟩,⟨(R Z1275 u26 26),(R (R Z2836 u87 87) u120 120),(R (R Z6773 u16 16) u80 80),(R Z1275 u26 26)⟩⟩,⟨⟨Z159,Z1866,Z3521,Z159⟩,⟨(R u107 Z545 107),(R u107 Z2240 107),Z3854,(R u107 Z545 107)⟩,⟨Z1022,(R u49 Z2577 49),(R (R Z5702 u56 56) u120 120),Z1022⟩,⟨Z1365,(R u107 Z3035 107),(R (R (R Z7177 u16 16) u74 74) u80 80),Z1365⟩⟩,⟨⟨Z192,Z1964,Z3618,Z192⟩,⟨Z741,(R u107 Z2275 107),(R (R Z4898 u56 56) u120 120),Z741⟩,⟨Z1051,(R Z2654 u56 56),(R Z5780 u96 96),Z1051⟩,⟨Z1432,(R u127 (R u109 Z3145 109) 127),(R (R Z7303 u16 16) u80 80),Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1586,Z3353,(R (R Z7332 u16 16) u80 80)⟩,⟨(R Z350 u87 87),Z2062,Z3716,(R Z350 u87 87)⟩,⟨Z936,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R Z5308 u56 56) u120 120) u126 126),Z936⟩,⟨Z1209,Z2753,(R (R Z6234 u16 16) u80 80),Z1209⟩⟩,⟨⟨Z88,Z1781,Z3434,(R (R Z7360 u16 16) u80 80)⟩,⟨Z429,Z2155,Z3800,Z429⟩,⟨Z999,(R u49 Z2530 49),(R (R (R Z5549 u87 87) u96 96) u126 126),Z999⟩,⟨(R Z1306 u93 93),Z2946,(R (R (R Z7037 u16 16) u74 74) u80 80),(R Z1306 u93 93)⟩⟩,⟨⟨Z164,Z1879,Z3553,Z164⟩,⟨(R u107 Z556 107),(R u43 Z2244 43),Z3875,(R u107 Z556 107)⟩,⟨Z1027,(R u113 Z2604 113),(R (R (R Z5721 u56 56) u93 93) u120 120),Z1027⟩,⟨Z1395,(R u64 Z3065 64),(R (R (R Z7183 u16 16) u74 74) u80 80),Z1395⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z1990 u110 110),Z3635,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z749 u16 16),(R u45 Z2305 45),(R (R (R Z5017 u56 56) u96 96) u120 120),(R Z749 u16 16)⟩,⟨(R (R Z1091 u86 86) u87 87),Z2669,(R (R Z5807 u56 56) u120 120),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1448,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z7308 u16 16) u80 80),Z1448⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1646 u16 16) u30 30),Z3388,(R (R Z7338 u16 16) u80 80)⟩,⟨Z360,Z2076,Z3758,Z360⟩,⟨Z960,(R u49 Z2496 49),Z5382,Z960⟩,⟨Z1218,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z6748 u16 16) u74 74) u80 80),Z1218⟩⟩,⟨⟨(R u65 Z115 65),(R u107 Z1815 107),Z3464,(R (R Z7381 u16 16) u80 80)⟩,⟨(R Z481 u14 14),(R (R Z2204 u74 74) u110 110),Z3818,(R Z481 u14 14)⟩,⟨Z1008,(R u113 Z2550 113),(R (R (R Z5577 u56 56) u87 87) u120 120),Z1008⟩,⟨(R u90 Z1342 90),(R Z2970 u26 26),(R (R Z7058 u16 16) u80 80),(R u90 Z1342 90)⟩⟩,⟨⟨Z172,Z1886,Z3561,Z172⟩,⟨(R Z588 u16 16),(R u43 Z2250 43),(R (R (R Z4576 u56 56) u96 96) u120 120),(R Z588 u16 16)⟩,⟨Z1031,Z2626,(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),Z1031⟩,⟨Z1411,Z3098,(R (R Z7294 u16 16) u80 80),Z1411⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z2018,Z3649,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2325 109),(R (R Z5047 u56 56) u120 120),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1108,(R Z2677 u120 120),(R (R Z5832 u56 56) u120 120),Z1108⟩,⟨(R Z1464 u96 96),(R u64 Z3280 64),(R (R Z7314 u16 16) u80 80),(R Z1464 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1572,Z3324,(R (R Z7322 u16 16) u80 80)⟩,⟨Z309,(R Z2044 u111 111),Z3680,Z309⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2337 45),(R (R (R Z5264 u56 56) u93 93) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1162,(R u49 Z2694 49),(R (R Z5857 u56 56) u120 120),Z1162⟩⟩,⟨⟨(R u1 Z44 1),Z1742,Z3401,(R (R Z7347 u16 16) u80 80)⟩,⟨(R u70 Z382 70),Z2093,Z3765,(R u70 Z382 70)⟩,⟨Z986,(R u113 Z2521 113),(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z986⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z2810 u56 56),(R (R Z6768 u16 16) u80 80),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1856,Z3498,(R (R Z7393 u16 16) u80 80)⟩,⟨(R u43 Z519 43),(R u107 Z2229 107),Z3847,(R u43 Z519 43)⟩,⟨Z1019,(R u113 Z2558 113),(R (R (R Z5668 u56 56) u96 96) u120 120),Z1019⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z2993 u126 126),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u90 (R Z1357 u74 74) 90)⟩⟩,⟨⟨Z188,Z1943,Z3614,Z188⟩,⟨(R Z616 u80 80),(R u107 Z2272 107),(R (R (R Z4864 u56 56) u96 96) u120 120),(R Z616 u80 80)⟩,⟨Z1041,(R Z2651 u56 56),(R (R (R Z5770 u56 56) u96 96) u120 120),Z1041⟩,⟨Z1421,(R Z3104 u128 128),(R (R Z7300 u16 16) u80 80),Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1578,Z3328,(R (R Z7327 u16 16) u80 80)⟩,⟨Z323,Z2056,Z3707,Z323⟩,⟨(R Z907 u26 26),(R Z2457 u16 16),(R (R Z5294 u56 56) u120 120),(R Z907 u26 26)⟩,⟨Z1202,(R u113 Z2720 113),(R (R (R Z5864 u56 56) u120 120) u126 126),Z1202⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1768,Z3418,(R (R Z7355 u16 16) u80 80)⟩,⟨(R u70 Z395 70),(R u45 (R u43 Z2115 43) 45),Z3795,(R u70 Z395 70)⟩,⟨Z992,(R u49 Z2527 49),(R (R Z5546 u87 87) u96 96),Z992⟩,⟨(R Z1278 u26 26),(R u49 Z2902 49),(R (R Z6774 u16 16) u80 80),(R Z1278 u26 26)⟩⟩,⟨⟨Z160,Z1875,Z3524,Z160⟩,⟨(R u107 Z547 107),(R (R u107 Z2241 107) u111 111),Z3861,(R u107 Z547 107)⟩,⟨Z1024,(R u49 Z2579 49),(R (R (R Z5703 u56 56) u120 120) u126 126),Z1024⟩,⟨Z1388,(R u127 (R u107 Z3044 107) 127),(R (R (R Z7178 u16 16) u74 74) u80 80),Z1388⟩⟩,⟨⟨Z193,(R Z1969 u6 6),Z3620,Z193⟩,⟨(R Z746 u16 16),(R u107 Z2276 107),(R (R (R Z4899 u56 56) u120 120) u126 126),(R Z746 u16 16)⟩,⟨Z1068,Z2662,(R (R Z5781 u96 96) u126 126),Z1068⟩,⟨(R Z1437 u26 26),(R u64 Z3169 64),(R (R Z7304 u16 16) u80 80),(R Z1437 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z1617 127),Z3355,(R (R Z7333 u16 16) u80 80)⟩,⟨(R Z351 u87 87),Z2064,Z3721,(R Z351 u87 87)⟩,⟨Z941,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R Z5310 u126 126),Z941⟩,⟨Z1212,Z2754,(R (R Z6235 u16 16) u80 80),Z1212⟩⟩,⟨⟨(R u1 Z89 1),Z1782,Z3460,(R (R Z7377 u16 16) u80 80)⟩,⟨(R (R Z455 u74 74) u77 77),Z2175,Z3810,(R (R Z455 u74 74) u77 77)⟩,⟨Z1003,(R u49 Z2531 49),(R Z5551 u87 87),Z1003⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2952,(R (R Z7053 u16 16) u80 80),(R u94 (R u90 Z1334 90) 94)⟩⟩,⟨⟨Z165,Z1882,Z3555,Z165⟩,⟨(R u107 Z557 107),(R u43 Z2246 43),Z3881,(R u107 Z557 107)⟩,⟨Z1028,(R u113 Z2605 113),(R (R (R Z5734 u56 56) u93 93) u120 120),Z1028⟩,⟨Z1398,Z3067,(R (R (R Z7184 u16 16) u74 74) u80 80),Z1398⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z1996,Z3637,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u45 Z2310 45),Z5026,(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1096,Z2674,(R (R Z5811 u56 56) u120 120),Z1096⟩,⟨(R u90 Z1453 90),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7309 u16 16) u80 80),(R u90 Z1453 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 (R u1 Z1688 1) 49),Z3390,(R (R Z7339 u16 16) u80 80)⟩,⟨(R (R Z377 u6 6) u16 16),Z2077,Z3760,(R (R Z377 u6 6) u16 16)⟩,⟨Z972,(R u49 Z2505 49),(R Z5395 u126 126),Z972⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z6764 u16 16) u80 80),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z116 65),Z1837,Z3488,(R (R Z7383 u16 16) u80 80)⟩,⟨(R (R Z482 u14 14) u26 26),(R (R Z2206 u74 74) u110 110),Z3823,(R (R Z482 u14 14) u26 26)⟩,⟨Z1009,(R u113 Z2551 113),(R Z5578 u87 87),Z1009⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z2971 u26 26),(R (R Z7064 u16 16) u80 80),(R u94 (R u90 Z1344 90) 94)⟩⟩,⟨⟨Z175,Z1888,Z3581,Z175⟩,⟨(R Z590 u16 16),(R u43 Z2251 43),(R (R Z4694 u56 56) u120 120),(R Z590 u16 16)⟩,⟨Z1032,Z2628,(R (R Z5750 u93 93) u126 126),Z1032⟩,⟨Z1412,(R Z3099 u128 128),(R (R Z7295 u16 16) u80 80),Z1412⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z2020,Z3653,(R u78 (R u70 Z288 70) 78)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R Z5051 u56 56) u120 120),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1154,Z2678,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1154⟩,⟨Z1477,(R u64 Z3283 64),(R (R Z7315 u16 16) u80 80),Z1477⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11456 ok11456)
