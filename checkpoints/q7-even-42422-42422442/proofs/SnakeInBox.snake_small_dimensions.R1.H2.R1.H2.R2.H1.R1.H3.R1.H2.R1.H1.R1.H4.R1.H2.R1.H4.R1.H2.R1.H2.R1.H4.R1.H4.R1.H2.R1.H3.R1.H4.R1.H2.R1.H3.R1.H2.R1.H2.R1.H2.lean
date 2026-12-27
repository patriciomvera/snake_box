import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s21796 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144021520219095098) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 1008916274136809524) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 8560226090190170095654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315726385)) (node (node (lf 6198790635083801870468) (lf 7822257235954015617040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 950373881993625642) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322190992) (lf 1098976174204158002) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2048236)) (node (node (lf 3422724115) (lf 6346436652957855711262) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 8560226073697495678984) (lf 101717107957927) (lf 101717107957927)) (lf 2056395) (lf 3211569)) (node (node (lf 999903581552459918) (lf 819749693805723692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 9002776810074652622884) (lf 69823216672815) (lf 69823216672815)) (lf 16577847527) (lf 3408255))) (node (node (node (lf 2483101701) (lf 9371630615761105649680) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 8265060189303468556360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 882798990016872490) (lf 130306155323589) (lf 130306155323589)) (lf 16846315699)) (node (node (lf 1679499) (lf 711652307095502872) (lf 1679499) (lf 1679499)) (node (lf 3288719401) (lf 122609505796156) (lf 3288719401) (lf 3288719401)) (node (lf 972894631594852500) (lf 1062957271447273532) (lf 972894631594852500) (lf 972894631594852500)) (lf 3187075)) (node (node (lf 1237015) (lf 7822194193255813709854) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 801718807587864590) (lf 31339772813337) (lf 31339772813337)) (lf 8657838161) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 7822257251347178405932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1556664) (lf 9002812838871671652388) (lf 1556664) (lf 1556664)) (lf 7449976939) (lf 1144021517400522768))) (node (node (node (lf 1006706695) (lf 7527028265980833103888) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204810) (lf 950352989393338382) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131405532717199) (lf 6789203556619568693296) (lf 131405532717199) (lf 131405532717199)) (lf 2023655)) (node (node (lf 87420906365063) (lf 7600815246673852039192) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376620322962) (lf 6789140484234552836104) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1827015) (lf 1044949471350030416) (lf 1827015) (lf 1827015)) (lf 3293455)) (node (node (lf 3825410069) (lf 9371954882630858309662) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 738671711339446292) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3424599)) (node (node (lf 127005875298439) (lf 100059182432302) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 8781587017975575740452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093) (lf 954870333990141982))) (node (node (node (lf 40133852274697) (lf 900799095143514128) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 116009483632676) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 8560118010396182773810) (lf 53331750395977) (lf 53331750395977)) (lf 135256306548920)) (node (node (lf 44533509398543) (lf 837753097467314200) (lf 44533509398543) (lf 44533509398543)) (node (lf 33538661720085) (lf 7674638242969750470664) (lf 33538661720085) (lf 33538661720085)) (lf 15101272265) (lf 3227941)) (node (node (lf 1302683) (lf 1144006672784982056) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 1062930883168141332) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638241445) (lf 3244397)) (node (node (lf 57727112241161) (lf 1144016568389681198) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 6789203551122010554406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 131407344877774) (lf 107214597963822)))) (node (node (node (node (lf 1138821) (lf 1008922877850550356) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 1008919572671742004) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 792726996932493354) (lf 5302231115) (lf 5302231115)) (lf 8657903697)) (node (node (lf 7379454317793767399556) (lf 7600959357463881646096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743823) (lf 1071972721200316458) (lf 34637770743823) (lf 34637770743823)) (node (lf 1745107) (lf 1098979471933276216) (lf 1745107) (lf 1745107)) (lf 115457138711704186634747998)) (node (node (lf 12013756563) (lf 6862945487022662680606) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 936823497874341896) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 3506487)) (node (node (lf 6509813785) (lf 954857684640104492) (lf 6509813785) (lf 6509813785)) (node (lf 11732696719070832541742) (lf 7674638258362913259556) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 15503777959) (lf 3539327))) (node (node (node (lf 4630814725) (lf 711647909451644944) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9371900864724097204300) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1071950177185005610) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13724904574675183108148)) (node (node (lf 1417349) (lf 7379409281792660979736) (lf 1417349) (lf 1417349)) (node (lf 11215841098488869093392) (lf 14966325308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974937) (lf 1071971067906097212) (lf 974937) (lf 974937)) (lf 3252619)) (node (node (lf 10268893331) (lf 837756396002197534) (lf 10268893331) (lf 10268893331)) (node (lf 1405154423445291048) (lf 936826793187835918) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 15101313232) (lf 3293509)) (node (node (lf 94569275629700) (lf 7822320301741961707564) (lf 94569275629700) (lf 94569275629700)) (node (lf 565315) (lf 8781478931584518651940) (lf 565315) (lf 565315)) (lf 16040960235) (lf 107212584632344))) (node (node (node (lf 4765048839) (lf 774698304234946576) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350187) (lf 950352990869733412) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125297806) (lf 8781451916583824146480) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114783975)) (node (node (lf 113810124955783) (lf 774702701878804504) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864371) (lf 6494001586253917896712) (lf 64325255864371) (lf 64325255864371)) (lf 1630359) (lf 3375385)) (node (node (lf 84628054252196339615170568) (lf 6862963506918730334248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 8781442893991406600212) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 3318163)) (node (node (lf 1035927981128999046) (lf 113254932578350) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512007) (lf 9003074047650059616292) (lf 13490512007) (lf 13490512007)) (lf 15906480301) (lf 107213658374184))) (node (node (node (lf 79791760533807327459983364) (lf 819734300642934800) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 1004403883113906214) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 855781789896507442) (lf 5436448785) (lf 5436448785)) (lf 2056315)) (node (node (lf 10035389090457605750792) (lf 1143997876691910680) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 828737102253850632) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 3162407)) (node (node (lf 10671579283) (lf 9371783751342576058408) (lf 10671579283) (lf 10671579283)) (node (lf 1423171021246464044) (lf 6272640672762163413028) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16443547845) (lf 3457393)) (node (node (lf 31338833158153) (lf 1008922871206674478) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 828753594928267302) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937) (lf 139651063988270)))) (node (node (node (node (lf 1204359) (lf 6346364587667236257808) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 8264979114614571089974) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 9002803834970951778346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13577380159482921353264)) (node (node (lf 1269899) (lf 8265060158517142978576) (lf 1269899) (lf 1269899)) (node (lf 61027123585063) (lf 1004403883784994864) (lf 61027123585063) (lf 61027123585063)) (node (lf 1744981) (lf 936849886153408568) (lf 1744981) (lf 1744981)) (lf 115457101795695841518534718)) (node (node (lf 10182836929063844724740) (lf 8264898036627138740254) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 747675607495917582) (lf 100617327796375) (lf 100617327796375)) (lf 778319) (lf 3391803)) (node (node (lf 319523) (lf 7379517379178834346028) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9002803831672416895012) (lf 12819292319) (lf 12819292319)) (lf 13282128667113555558440) (lf 878296495001272336))) (node (node (node (lf 13221568645) (lf 7822131135164449013776) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 950352988990685192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100948774286038799349235726) (lf 8560226092389193351210) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443662549)) (node (node (lf 1171471) (lf 9371657641756916432920) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 129757338402924) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777875) (lf 127551939608636) (lf 1777875) (lf 1777875)) (lf 3547567)) (node (node (lf 10671546515) (lf 1008893184392462366) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 78073915998222) (lf 12416639129) (lf 12416639129)) (lf 106994141370981130044981282) (lf 3391821)) (node (node (lf 125355869642884) (lf 8265060173910305767468) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613893) (lf 936838887815741476) (lf 1613893) (lf 1613893)) (lf 16846282987) (lf 927848735823216664))) (node (node (node (lf 13355786375) (lf 7527046280379342618640) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 950357388916310052) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412365) (lf 936845484885508144) (lf 53331750412365) (lf 53331750412365)) (lf 16577896633)) (node (node (lf 927828394321764486) (lf 7379472332187444281368) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 29140480991253) (lf 8560036922513145774088) (lf 29140480991253) (lf 29140480991253)) (lf 6510288981) (lf 3522841)) (node (node (lf 119309428007049) (lf 92362466770984) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276699) (lf 7674647256766074994708) (lf 105015911276699) (lf 105015911276699)) (lf 7315693637) (lf 3490145)) (node (node (lf 31338833174565) (lf 837769590141796398) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 765703200144965670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 878301994438541356))) (node (node (node (lf 92919001325703) (lf 927820693310439440) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349415) (lf 950356289807319082) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223377) (lf 1098976173398392882) (lf 6510223377) (lf 6510223377)) (lf 2056427)) (node (node (lf 114908697059465) (lf 8264979098121896673304) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 936823494652952584) (lf 65424767508519) (lf 65424767508519)) (lf 1007691) (lf 3326247)) (node (node (lf 1261716) (lf 9371954888128416448552) (lf 1261716) (lf 1261716)) (node (lf 1564735) (lf 8560036937906308562980) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3277173)) (node (node (lf 57728186064937) (lf 927841584031383604) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 855775192826740774) (lf 128107668906181) (lf 128107668906181)) (lf 8657952873) (lf 116561319460916)))) (node (node (node (node (lf 1597587) (lf 6862873421732043227152) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 7822338323837052616762) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802504266) (lf 8707664936990316838954) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8255348851)) (node (node (lf 13624270987) (lf 9371900831738748370960) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 122607492923442) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 1062953972912341052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148555359906676926)) (node (node (lf 10268876933) (lf 6715389548831227346974) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 792711603769704462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827023) (lf 3162431)) (node (node (lf 29140078370853) (lf 8264961094718503436332) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551833759) (lf 7010564478907416199204) (lf 140200551833759) (lf 140200551833759)) (lf 15638241449) (lf 878304191582781456))) (node (node (node (lf 11074183301) (lf 756683905322778640) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 950373879711924232) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 8707908131370195288106) (lf 114912858300559) (lf 114912858300559)) (lf 2023543)) (node (node (lf 43433863667727) (lf 6715371531134182948888) (lf 43433863667727) (lf 43433863667727)) (node (lf 102266796662930) (lf 7674512142180183867400) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777815) (lf 134149009473596) (lf 1777815) (lf 1777815)) (lf 3293449)) (node (node (lf 12282159239) (lf 7822338308443889827870) (lf 12282159239) (lf 12282159239)) (node (lf 12416524441) (lf 6789140490831622602772) (lf 12416524441) (lf 12416524441)) (lf 1876163) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 9371873825534146887724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 1098968476816998436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772246187) (lf 107212987334686))) (node (node (node (lf 11208417415) (lf 9371720687753653223440) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 950363985986175012) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523123217) (lf 96765613670448) (lf 44535523123217) (lf 44535523123217)) (lf 16443449529)) (node (node (lf 26939175854089) (lf 8264916047727113371672) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524332597) (lf 7231889363602151653384) (lf 64325524332597) (lf 64325524332597)) (lf 6510288921) (lf 3473695)) (node (node (lf 7969822186296669536392) (lf 1008898681950552104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 8781478922788425629716) (lf 102816351084699) (lf 102816351084699)) (lf 6778560549) (lf 3211625)) (node (node (lf 26940786663433) (lf 1008906378532012078) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 792724797909237798) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485263) (lf 954870334929666092))) (node (node (node (lf 110511187370117) (lf 6863008529720864587792) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637904994343) (lf 116009885728810) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858284177) (lf 7674728338052042227762) (lf 114912858284177) (lf 114912858284177)) (lf 17114816699)) (node (node (lf 14027202705) (lf 8265060162915189489688) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 74775381114888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826971) (lf 3309867)) (node (node (lf 105014032031887) (lf 918828887084220460) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 765702100633337892) (lf 34638576082975) (lf 34638576082975)) (lf 16040927463) (lf 3219847)) (node (node (lf 101716168335525) (lf 1008908577555300404) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1071947978161750054) (lf 128107668906121) (lf 128107668906121)) (lf 8657952817) (lf 1144021519950659638))))) (node (node (node (node (node (lf 155659) (lf 1008916280780783688) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 1144024264971190324) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 936839990548758566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8657936465)) (node (node (lf 7379382255801213173892) (lf 8264979093723850162192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637770743847) (lf 1004417077522071594) (lf 34637770743847) (lf 34637770743847)) (node (lf 1008921229322158224) (lf 936849882932019256) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16779215084)) (node (node (lf 10134659219) (lf 756691601904173086) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8707800026287440527368) (lf 101717107957911) (lf 101717107957911)) (lf 1663131) (lf 3359031)) (node (node (lf 999903581552427150) (lf 837764092583641132) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672799) (lf 765702105196740644) (lf 69823216672799) (lf 69823216672799)) (lf 16040911047) (lf 3441023))) (node (node (node (lf 4630585349) (lf 6198817656675055681552) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 8265069196502723313736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432133) (lf 936842186350624810) (lf 14027432133) (lf 14027432133)) (lf 9224480056519836713138)) (node (node (lf 1187973) (lf 711652307498156056) (lf 1187973) (lf 1187973)) (node (lf 3288719377) (lf 8590614588) (lf 3288719377) (lf 3288719377)) (node (lf 1098997070630109332) (lf 107760730013756) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195139)) (node (node (lf 2080579607) (lf 8264916051025648255006) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 7674674275065304383502) (lf 31339772715033) (lf 31339772715033)) (lf 106390194929471084095537232) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 8264979109117012951084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1556656) (lf 801730902215770148) (lf 1556656) (lf 1556656)) (lf 7315742763) (lf 878288798956634136))) (node (node (node (lf 2617319431) (lf 8264898028930557345808) (lf 2617319431) (lf 2617319431)) (node (lf 128655344099466) (lf 1071979316391034894) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405532684431) (lf 801737494722134064) (lf 131405532684431) (lf 131405532684431)) (lf 2023607)) (node (node (lf 113809185431687) (lf 7822176175558769311768) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538930286643) (lf 738665109706276872) (lf 33538930286643) (lf 33538930286643)) (node (lf 2023647) (lf 1098992666878574672) (lf 2023647) (lf 2023647)) (lf 3408145)) (node (node (lf 31337759285257) (lf 774711497971826728) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399027) (lf 6494001592850987663380) (lf 34638710399027) (lf 34638710399027)) (lf 1925315) (lf 3490135)) (node (node (lf 100066833784966) (lf 102258474123310) (lf 100066833784966) (lf 100066833784966)) (node (lf 5302198343) (lf 936838891037130788) (lf 5302198343) (lf 5302198343)) (lf 15906726061) (lf 1008913529518686238))) (node (node (node (lf 40134926016521) (lf 954842291477266448) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 122606553399332) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 8781478939281100046386) (lf 5436448841) (lf 5436448841)) (lf 1108019664322756792)) (node (node (lf 3288473609) (lf 900803493190025240) (lf 3288473609) (lf 3288473609)) (node (lf 64325524299813) (lf 8560081958509419560968) (lf 64325524299813) (lf 64325524299813)) (lf 1843417) (lf 3260709)) (node (node (lf 1269907) (lf 8264961092519480180776) (lf 1269907) (lf 1269907)) (node (lf 1126004372998013082) (lf 1098959680723976212) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443613413) (lf 3342701)) (node (node (lf 31339370061861) (lf 1008916274136809518) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 7010564480006927826982) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139654017663182) (lf 107214866432046)))) (node (node (node (node (lf 1204357) (lf 1144030866671910996) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 1144027563506122804) (lf 101716705222821) (lf 101716705222821)) (node (lf 5167996939) (lf 7674638261661448142890) (lf 5167996939) (lf 5167996939)) (lf 8657903665)) (node (node (lf 1138699) (lf 7822320286348798918672) (lf 1138699) (lf 1138699)) (node (lf 61027123585067) (lf 1098994318964588586) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728707) (lf 101163660181560) (lf 1728707) (lf 1728707)) (lf 115457138711704186634616894)) (node (node (lf 1220629) (lf 7379454321087469649950) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8781316789903305113614) (lf 135802102669479) (lf 135802102669479)) (lf 6510321741) (lf 3522871)) (node (node (lf 6509813777) (lf 1008900880973856812) (lf 6509813777) (lf 6509813777)) (node (lf 12819325111) (lf 8560081973902582349860) (lf 12819325111) (lf 12819325111)) (lf 9076870068535266164902) (lf 3244417))) (node (node (node (lf 1122437) (lf 6715326490739862650896) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 9371954909019137376334) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 93467078787114) (lf 61028331806791) (lf 61028331806791)) (lf 1675403389523623988)) (node (node (lf 1679493) (lf 7526983234382605828120) (lf 1679493) (lf 1679493)) (node (lf 11879686313) (lf 1071979320820219984) (lf 11879686313) (lf 11879686313)) (node (lf 974919) (lf 114357799878716) (lf 974919) (lf 974919)) (lf 3285391)) (node (node (lf 10671562903) (lf 927828389891784734) (lf 10671562903) (lf 10671562903)) (node (lf 11511025036863824265240) (lf 1044913185855340558) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123709958062288) (lf 3342661)) (node (node (lf 125355869667493) (lf 8265042159511796252716) (lf 125355869667493) (lf 125355869667493)) (node (lf 1614019) (lf 9002839860469435924516) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 107212584681496))) (node (node (node (lf 9597689991) (lf 6715389541134645952528) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 1004396186398179364) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 9002812845468741419056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783927)) (node (node (lf 711647915559436422) (lf 774702702281457688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538661834789) (lf 6789149491433807593480) (lf 33538661834789) (lf 33538661834789)) (lf 2023575) (lf 3408153)) (node (node (lf 84122774184073) (lf 7822194198753371848744) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 6789203541226405904404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852597349) (lf 3375457)) (node (node (lf 126456052375686) (lf 116553870114862) (lf 126456052375686) (lf 126456052375686)) (node (lf 15503843527) (lf 1062939680603734052) (lf 15503843527) (lf 15503843527)) (lf 1067481769849749676) (lf 1008913530189774888))) (node (node (node (lf 79791760605864921497911300) (lf 837748699420852240) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906250925) (lf 116009617293350) (lf 15906250925) (lf 15906250925)) (node (lf 6510223433) (lf 936846584397135922) (lf 6510223433) (lf 6510223433)) (lf 8523833403)) (node (node (lf 9731956873) (lf 819738698689445912) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 7674674271766769500168) (lf 31339772796967) (lf 31339772796967)) (lf 1777817) (lf 3211559)) (node (node (lf 10671579275) (lf 8265042157312772997160) (lf 10671579275) (lf 10671579275)) (node (lf 1423171021246464044) (lf 6494001601647080685604) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16443547813) (lf 3482023)) (node (node (lf 57728185999397) (lf 1144037459110920238) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 7674674288259443916838) (lf 128106595147913) (lf 128106595147913)) (lf 8657952877) (lf 107214866432052)))) (node (node (node (node (lf 1597575) (lf 684626311284719632) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 7822338321638029361206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 792727001495896106) (lf 1679437) (lf 1679437)) (lf 13577380159482652917808)) (node (node (lf 1400971) (lf 7822347307946563190800) (lf 1400971) (lf 1400971)) (node (lf 61026049777679) (lf 116010288382000) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1044936277210497080) (lf 64327135043605) (lf 64327135043605)) (lf 140204310388927)) (node (node (lf 10182981059645083369476) (lf 9371702681051725103134) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 8781397854696597929998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1040479) (lf 3178813)) (node (node (lf 352291) (lf 7527091331768779194412) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 792723702961012772) (lf 17114325175) (lf 17114325175)) (lf 15638257865) (lf 107212047761424))) (node (node (node (lf 1220741) (lf 8264852992934283558928) (lf 1220741) (lf 1220741)) (node (lf 90068884532266470469812234) (lf 1004399483054063624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 8707800044979138199594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007269)) (node (node (lf 25840603766799) (lf 6346436649659320827928) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 130856850030702) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827033) (lf 1071986461069115452) (lf 1827033) (lf 1827033)) (lf 3178761)) (node (node (lf 12282159251) (lf 8264961087021922041886) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 8781505941087655018510) (lf 1515703) (lf 1515703)) (lf 1892581) (lf 3359055)) (node (node (lf 30239724216359) (lf 9371864818334892130348) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 1044925280483246116) (lf 46734412161093) (lf 46734412161093)) (lf 16040943819) (lf 1008913529116033048))) (node (node (node (lf 10134610055) (lf 7600833256674315042832) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350181) (lf 1004403882979688484) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465229) (lf 1044931877553012784) (lf 5436465229) (lf 5436465229)) (lf 16577798329)) (node (node (lf 927828394254614662) (lf 7527046284777389129752) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412517) (lf 747672313524437000) (lf 64324987412517) (lf 64324987412517)) (lf 5973385289) (lf 3359007)) (node (node (lf 828746454143238280) (lf 819747494782418984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610995) (lf 801722106122747924) (lf 138001528610995) (lf 138001528610995)) (lf 7315693605) (lf 3514795)) (node (node (lf 22542605918217) (lf 918834384642424878) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 7674611237864660615206) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 878304193461829676))) (node (node (node (lf 110511187370119) (lf 954842291477315600) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994347) (lf 1004399485335765034) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858317001) (lf 97865125298226) (lf 114912858317001) (lf 114912858317001)) (lf 2056379)) (node (node (lf 114910844559503) (lf 7822320290746845429784) (lf 114910844559503) (lf 114910844559503)) (node (lf 30239992635415) (lf 1044909887320457224) (lf 30239992635415) (lf 30239992635415)) (lf 104576584825608356753915930) (lf 3162411)) (node (node (lf 1302559) (lf 94561490026540) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 747687706687225892) (lf 34638576148527) (lf 34638576148527)) (lf 7449927719) (lf 3252619)) (node (node (lf 57727649128457) (lf 1008906378532012084) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 936839987327369254) (lf 128106595131529) (lf 128106595131529)) (lf 7449944145) (lf 123158389325876)))) (node (node (node (node (lf 873778601320824964) (lf 7526956208386795044880) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128105521160329) (lf 8265060181606887161914) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 8781451913285289263146) (lf 130306155323595) (lf 130306155323595)) (lf 7852679219)) (node (node (lf 13624500363) (lf 9371954874934276915216) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 116010825252920) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1071961172301299772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1148553160883421374)) (node (node (lf 14295441557) (lf 6862963501421172195358) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 8781442890692871716878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2089183) (lf 3211583)) (node (node (lf 88253503491431971867082756) (lf 9371765739143089799212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298398) (lf 7674647265562168016932) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15638012073) (lf 927848735286345744))) (node (node (node (lf 13221666949) (lf 756683905725431824) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508746) (lf 936823495659749384) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912858267791) (lf 8781713122063677227050) (lf 114912858267791) (lf 114912858267791)) (lf 8523800631)) (node (node (lf 81605370723237347941498886) (lf 6862945483724127797272) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133053390700723) (lf 6125057697579801018376) (lf 133053390700723) (lf 133053390700723)) (node (lf 1728711) (lf 8560226103384309628990) (lf 1728711) (lf 1728711)) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 8265060166213724373022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515689) (lf 738671706776043540) (lf 1515689) (lf 1515689)) (lf 1925351) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 8265096202707324796972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 90168543903780) (lf 117111747322053) (lf 117111747322053)) (lf 1941613) (lf 878301993499017246))) (node (node (node (lf 13356032135) (lf 79168327237648) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 950373881590972452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 9003074054247129382960) (lf 6510223439) (lf 6510223439)) (lf 15638143161)) (node (node (lf 44531361898505) (lf 9371720692151699734552) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 7674611221371986198536) (lf 31339638464533) (lf 31339638464533)) (lf 14564368585) (lf 3490079)) (node (node (lf 972878684850667656) (lf 1144006672784932904) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001260109995) (lf 9002839851673342902292) (lf 138001260109995) (lf 138001260109995)) (lf 15906709733) (lf 3260777)) (node (node (lf 57727649128487) (lf 1144014369366392878) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745221) (lf 8560081975002093977638) (lf 57730333745221) (lf 57730333745221)) (lf 140203773452495) (lf 1008913530458210348))) (node (node (node (lf 92919001391241) (lf 7822239221555506102288) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 122606955495466) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085524113) (lf 936846587618525234) (lf 123709085524113) (lf 123709085524113)) (lf 16846315707)) (node (node (lf 114910844559497) (lf 8265069170114444247064) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 7674701293364533772296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3326251)) (node (node (lf 105014031999119) (lf 954857684640055340) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 7674611236765148987428) (lf 69823216705583) (lf 69823216705583)) (lf 16577798375) (lf 3416479)) (node (node (lf 92919941079177) (lf 1144016568389681204) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 91268055531558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449747505) (lf 918841538850160698))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954875284275494988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 954875276826345524) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1044926381605847078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8657936433)) (node (node (lf 7379454313395251101828) (lf 9371783738148436525072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 1044951123436044330) (lf 25841409253391) (lf 25841409253391)) (node (lf 1008921229187940496) (lf 1044936275599523896) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1999084)) (node (node (lf 12013707411) (lf 756691602306826270) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 8781587002582412951560) (lf 135802102669491) (lf 135802102669491)) (lf 2056347) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 918828887084269612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 6567833613938326896676) (lf 69823216607263) (lf 69823216607263)) (lf 16040911015) (lf 3473791))) (node (node (node (lf 2483200005) (lf 6346391609265000529936) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 8265069198701746569292) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 1044928579018129450) (lf 15906513101) (lf 15906513101)) (lf 2007157)) (node (node (lf 1417361) (lf 6715326495137909162008) (lf 1417361) (lf 1417361)) (node (lf 3288703017) (lf 14161018940) (lf 3288703017) (lf 3288703017)) (node (lf 1098995421161226388) (lf 1044949469739221052) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3219847)) (node (node (lf 3691192343) (lf 9371720695450234617886) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 8781478919489890746382) (lf 31339638497305) (lf 31339638497305)) (lf 123709958062288) (lf 3227973)) (node (node (lf 95119098552453) (lf 9371783753541599313964) (lf 95119098552453) (lf 95119098552453)) (node (lf 12752191664) (lf 828752495416639524) (lf 12752191664) (lf 12752191664)) (lf 7449960491) (lf 878294296514854936))) (node (node (node (lf 2617368583) (lf 9371702673355143708688) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 950352989795991572) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 7674647272159237783600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783987)) (node (node (lf 113810124972175) (lf 8264898033328603856920) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579237) (lf 7674584199774221926408) (lf 31339638579237) (lf 31339638579237)) (lf 1826967) (lf 3457297)) (node (node (lf 3825410057) (lf 774711498374479912) (lf 3825410057) (lf 3825410057)) (node (lf 34638710399019) (lf 765693304540315668) (lf 34638710399019) (lf 34638710399019)) (lf 1990851) (lf 3359067)) (node (node (lf 126456052383911) (lf 109955995041838) (lf 126456052383911) (lf 126456052383911)) (node (lf 13893181639) (lf 8707908128071660404772) (lf 13893181639) (lf 13893181639)) (lf 15906676941) (lf 1144021518340046878))) (node (node (node (lf 40134926082057) (lf 1008885487811018768) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 950352991003951142) (lf 15906218155) (lf 15906218155)) (node (lf 6510223437) (lf 9002839868166017318962) (lf 6510223437) (lf 6510223437)) (lf 135255501242552)) (node (node (lf 5435957257) (lf 954846689523777560) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299797) (lf 6789203534629336137736) (lf 64325524299797) (lf 64325524299797)) (lf 15101272217) (lf 3309861)) (node (node (lf 1269899) (lf 9371765736944066543656) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 81372450881556) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906676933) (lf 3162479)) (node (node (lf 26940786647049) (lf 1008918473160097838) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 8781451911086266007590) (lf 128106595147973) (lf 128106595147973)) (lf 139654017630414) (lf 116561319460910)))) (node (node (node (node (lf 1597573) (lf 1144037463741677664) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 1144030862041055284) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893214411) (lf 8560081977201117233194) (lf 13893214411) (lf 13893214411)) (lf 7047094321)) (node (node (lf 2885804043) (lf 8265042144118633463824) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 116009886285866) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 7674701319752812838968) (lf 1990867) (lf 1990867)) (lf 115457138711704186097745982)) (node (node (lf 46732801122323) (lf 7527028273677414498334) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841255) (lf 738668408241160206) (lf 105015642841255) (lf 105015642841255)) (lf 6241820749) (lf 3211577)) (node (node (lf 6509764625) (lf 1144008871808237612) (lf 6509764625) (lf 6509764625)) (node (lf 12819325087) (lf 8707655926492527198244) (lf 12819325087) (lf 12819325087)) (lf 1908841) (lf 878285499884830736))) (node (node (node (lf 10000343173) (lf 6862900443329807499280) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 950349690455752712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028331806735) (lf 8707718980185845383210) (lf 61028331806735) (lf 61028331806735)) (lf 2007283)) (node (node (lf 1679533) (lf 7822131139562495524888) (lf 1679533) (lf 1679533)) (node (lf 11879686289) (lf 116012436422736) (lf 11879686289) (lf 11879686289)) (node (lf 974871) (lf 1062977062656868412) (lf 974871) (lf 974871)) (lf 3350935)) (node (node (lf 10268893319) (lf 1008893184392413214) (lf 10268893319) (lf 10268893319)) (node (lf 1405154423310975000) (lf 1062927584633257998) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 876645) (lf 3375433)) (node (node (lf 1026915284316102788) (lf 9371846803936382615596) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630403) (lf 828752499980042276) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 878301993096364056))) (node (node (node (lf 10134560903) (lf 6862963493724590800912) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 950356289404665892) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 828759092486406192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 927820697673220230) (lf 6715389545532692463640) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834773) (lf 747672308961034248) (lf 33538661834773) (lf 33538661834773)) (lf 9076798002143725928598) (lf 3424537)) (node (node (lf 101715094462601) (lf 8264916056523206393896) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124557991190806554) (lf 801722101559345172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258181) (lf 3408225)) (node (node (lf 1384489) (lf 123151745187886) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 1098968477622763556) (lf 13893165191) (lf 13893165191)) (lf 1957999) (lf 1144021519011135528))) (node (node (node (lf 79791760605869319544422404) (lf 900799095143563280) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 122606687060006) (lf 15906218149) (lf 15906218149)) (node (lf 53331750363153) (lf 1062947375842558002) (lf 53331750363153) (lf 53331750363153)) (lf 2089211)) (node (node (lf 11879456911) (lf 1008889885857579032) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 9002839845076273135624) (lf 34638441930791) (lf 34638441930791)) (lf 761931) (lf 3227943)) (node (node (lf 12550660251) (lf 8265060171711282511912) (lf 12550660251) (lf 12550660251)) (node (lf 173726931304492) (lf 747687702123823140) (lf 173726931304492) (lf 173726931304492)) (lf 15369543845) (lf 3178869)) (node (node (lf 57727112224777) (lf 837769590141796404) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8781478932684030279718) (lf 128107132035269) (lf 128107132035269)) (lf 7449976913) (lf 109964249595956)))) (node (node (node (node (lf 1204363) (lf 684626311687372816) (lf 1204363) (lf 1204363)) (node (lf 101716705222793) (lf 8265060179407863906358) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551710789) (lf 6789203553321033809962) (lf 59928551710789) (lf 59928551710789)) (lf 13577380158383141290032)) (node (node (lf 1663115) (lf 8265069165716397735952) (lf 1663115) (lf 1663115)) (node (lf 91277957943850287122169870) (lf 122607358148656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1062950675720011832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443678942)) (node (node (lf 10268876947) (lf 774706000413687838) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 765690006005432334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778271) (lf 3244349)) (node (node (lf 417827) (lf 7600878308063751618604) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 6789203550022498926628) (lf 17114325151) (lf 17114325151)) (lf 15638257833) (lf 107212047810576))) (node (node (node (lf 1351813) (lf 9371657637358869921808) (lf 1351813) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 1004403881100640264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 8781587021274110623786) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007253)) (node (node (lf 43432789811215) (lf 756688303369289752) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 639585917903945736) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 129750962896956) (lf 1777863) (lf 1777863)) (lf 3211529)) (node (node (lf 10671546503) (lf 8264979101420431556638) (lf 10671546503) (lf 10671546503)) (node (lf 12416639145) (lf 8781587005880947834894) (lf 12416639145) (lf 12416639145)) (lf 1925349) (lf 3440975)) (node (node (lf 88858040197222780681601030) (lf 7822347323339725979692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1062939679261163556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943787) (lf 878294296917508126))) (node (node (node (lf 11208351879) (lf 7822194185559232315408) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 116009483075620) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412361) (lf 1062946276330930224) (lf 53331750412361) (lf 53331750412361)) (lf 16443580633)) (node (node (lf 1187857) (lf 7600833261072361553944) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 6494019600652427411464) (lf 33538930286629) (lf 33538930286629)) (lf 5973385241) (lf 3408159)) (node (node (lf 972861642219094152) (lf 837761893560336424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 828743699323617300) (lf 105015911211163) (lf 105015911211163)) (lf 7852564549) (lf 3162467)) (node (node (lf 57727112241189) (lf 927841584031383598) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 765703204708368422) (lf 57729259987013) (lf 57729259987013)) (lf 69826438094895) (lf 918841537910636588))) (node (node (node (lf 84122371432581) (lf 1008885487811067920) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349391) (lf 950357389318963242) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 7674701316454277955634) (lf 123709085573325) (lf 123709085573325)) (lf 17114816755)) (node (node (lf 11879456905) (lf 8265042148516679974936) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1062924286098374664) (lf 34638307581975) (lf 34638307581975)) (lf 1827019) (lf 3195179)) (node (node (lf 4228112399) (lf 819749693805674540) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148511) (lf 6494019616045590200356) (lf 34638576148511) (lf 34638576148511)) (lf 7986798631) (lf 3449251)) (node (node (lf 57728185999369) (lf 1144014369366392884) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668971721) (lf 1044926379994873894) (lf 128107668971721) (lf 128107668971721)) (lf 7449944113) (lf 139651063988276)))) (node (node (node (node (lf 1089541) (lf 7822104113566684741648) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 9371954898024021098554) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 8781478934883053535274) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 1187979) (lf 6198817661073102192664) (lf 1187979) (lf 1187979)) (node (lf 3288719405) (lf 1044957721445335096) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 104462195081276) (lf 134704470204565) (lf 134704470204565)) (lf 8658083937)) (node (node (lf 14295408773) (lf 7379472335485979164702) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 6789203537927871021070) (lf 1515577) (lf 1515577)) (lf 1826975) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 7527109346167288709164) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819308721) (lf 8707664933691781955620) (lf 12819308721) (lf 12819308721)) (lf 1049465172316979368) (lf 954870333050617872))) (node (node (node (lf 13221798021) (lf 6715371526736136437776) (lf 13221798021) (lf 13221798021)) (node (lf 128655344107691) (lf 1004417075240370184) (lf 128655344107691) (lf 128655344107691)) (node (lf 131405666967695) (lf 9003074050948594499626) (lf 131405666967695) (lf 131405666967695)) (lf 2023667)) (node (node (lf 87420906365067) (lf 7379454317788934766616) (lf 87420906365067) (lf 87420906365067)) (node (lf 133053122240658) (lf 6272631650169745866760) (lf 133053122240658) (lf 133053122240658)) (node (lf 2023635) (lf 8781587032269226901566) (lf 2023635) (lf 2023635)) (lf 3162383)) (node (node (lf 1253401) (lf 9371873817837565493278) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 7674584206371291693076) (lf 1515673) (lf 1515673)) (lf 1990887) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 9371900847131911159852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8560226089090658467876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315497005) (lf 878304192522305566))) (node (node (node (lf 1122313) (lf 819734300642885648) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 1004417077119418404) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412305) (lf 828760191998033970) (lf 53331750412305) (lf 53331750412305)) (lf 135256306680024)) (node (node (lf 3288473615) (lf 83566373748760) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864357) (lf 6789194527430081380360) (lf 64325255864357) (lf 64325255864357)) (lf 1777877) (lf 3178789)) (node (node (lf 972878684850651272) (lf 900812289283096616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855786745484361882) (lf 828743703887020052) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443580645) (lf 3309929)) (node (node (lf 31338833174537) (lf 954865381221548078) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8781442903887011250214) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983758) (lf 1144021519279570988))) (node (node (node (lf 110511187435657) (lf 8264961079325340647440) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060967) (lf 950363986388828202) (lf 61026184060967) (lf 61026184060967)) (node (lf 1008921229322191048) (lf 1044932978675613746) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846332141)) (node (node (lf 936845489248256136) (lf 8265096191712208519192) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730989123407757334) (lf 7674728314962298044424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056403) (lf 3359023)) (node (node (lf 999886538786652302) (lf 1008900880973807660) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705567) (lf 8560054952304818077732) (lf 69823216705567) (lf 69823216705567)) (lf 15638257863) (lf 3359103)) (node (node (lf 128104447402149) (lf 927851479636181044) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 7674701309857208188966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8657936489) (lf 954870335869190202))))) (node (node (node (node (node (lf 1106053) (lf 1008919579315667022) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 954876376337989684) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 6567833617236861780010) (lf 1663051) (lf 1663051)) (lf 7315529777)) (node (node (lf 7379454317793767399558) (lf 7527172381168909221904) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 1062965521945559082) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 1071957873766400056) (lf 696403) (lf 696403)) (lf 2089087)) (node (node (lf 12013723795) (lf 6715371534432717832222) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9002947931467330224136) (lf 105015777091751) (lf 105015777091751)) (lf 1126021966727823514) (lf 3424567)) (node (node (lf 2080579601) (lf 927836086473228332) (lf 2080579601) (lf 2080579601)) (node (lf 11732412989545260630046) (lf 792723698397610020) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16577781927) (lf 3506559))) (node (node (node (lf 4630683653) (lf 711647909048991760) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 8265096220299510841420) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906480325) (lf 1062942977796046890) (lf 15906480325) (lf 15906480325)) (lf 1675403390463279156)) (node (node (lf 1679505) (lf 6862900447727854010392) (lf 1679505) (lf 1679505)) (node (lf 3288670225) (lf 8590712892) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 1062963868517138492) (lf 729159) (lf 729159)) (lf 3227907)) (node (node (lf 3691241495) (lf 86864908632094) (lf 3691241495) (lf 3691241495)) (node (lf 11511025036863824265240) (lf 855761998687207438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15101313240) (lf 3260741)) (node (node (lf 125905692598437) (lf 7527172396562072010796) (lf 125905692598437) (lf 125905692598437)) (node (lf 1507504) (lf 7674674287159932289060) (lf 1507504) (lf 1507504)) (lf 7181262891) (lf 878296495538143256))) (node (node (node (lf 4764852231) (lf 774698303832293392) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 1004393987374891044) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 8707664940288851722288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880247)) (node (node (lf 113810124955787) (lf 9371702677753190219800) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579221) (lf 8560027915313891016712) (lf 31339638579221) (lf 31339638579221)) (lf 2023623) (lf 3277077)) (node (node (lf 5973155865) (lf 6715389554328785485864) (lf 5973155865) (lf 5973155865)) (node (lf 33539064487979) (lf 8781415872393642328084) (lf 33539064487979) (lf 33539064487979)) (lf 1089999768121016514) (lf 3391835)) (node (node (lf 126455112851590) (lf 112155286732846) (lf 126455112851590) (lf 126455112851590)) (node (lf 15503794375) (lf 8781713118765142343716) (lf 15503794375) (lf 15503794375)) (lf 15906676909) (lf 878296496611885096))) (node (node (node (lf 79790579942186610048679940) (lf 1143993478645399568) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686309) (lf 1004399485067329574) (lf 11879686309) (lf 11879686309)) (node (lf 53331750395921) (lf 828760196561436722) (lf 53331750395921) (lf 53331750395921)) (lf 134155989614776)) (node (node (lf 5436219409) (lf 1008889885857529880) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 7674647250169005228040) (lf 64324987297813) (lf 64324987297813)) (lf 1777865) (lf 3326245)) (node (node (lf 1532059) (lf 8264979106917989695528) (lf 1532059) (lf 1532059)) (node (lf 33539064504365) (lf 936830094944108564) (lf 33539064504365) (lf 33539064504365)) (lf 15906676901) (lf 3285391)) (node (node (lf 57727649128485) (lf 1008919572671741998) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 801732001727397926) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983758) (lf 123158389325870)))) (node (node (node (node (lf 1138823) (lf 6198790635077291409424) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 1144037459110920244) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 8707655929791062081578) (lf 15772278987) (lf 15772278987)) (lf 8657707057)) (node (node (lf 1171595) (lf 7600977371862391160848) (lf 1171595) (lf 1171595)) (node (lf 34637770711055) (lf 122606956052522) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 8560226100085774745656) (lf 1728659) (lf 1728659)) (lf 115457138711701987074490430)) (node (node (lf 46732801155093) (lf 7822176178857304195102) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 7674584203072756809742) (lf 105015642841239) (lf 105015642841239)) (lf 794719) (lf 3277113)) (node (node (lf 303139) (lf 6863008545114027376684) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 8781442902787499622436) (lf 17114325179) (lf 17114325179)) (lf 7047028777) (lf 878288798419763216))) (node (node (node (lf 11074084997) (lf 7526983229984559317008) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622626) (lf 1004392885984198664) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465414) (lf 8781505956480817807402) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662549)) (node (node (lf 918828891648376964) (lf 8264852997332330070040) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 11879653521) (lf 122609506189392) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038938879508502) (lf 1071984262045827132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3449251)) (node (node (lf 12282175639) (lf 819741997224329246) (lf 12282175639) (lf 12282175639)) (node (lf 12416639145) (lf 1071934784022216718) (lf 12416639145) (lf 12416639145)) (lf 876647) (lf 3408201)) (node (node (lf 125355601207428) (lf 7600977387255553949740) (lf 125355601207428) (lf 125355601207428)) (node (lf 1663171) (lf 882795691481989156) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 878304192119652376))) (node (node (node (lf 11208302727) (lf 7379472327789397770256) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 1004399484933111844) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 8781478938181588418608) (lf 1712209) (lf 1712209)) (lf 16577896681)) (node (node (lf 927828394321764490) (lf 6862963498122637312024) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524299827) (lf 7674593206973476683784) (lf 64325524299827) (lf 64325524299827)) (lf 1777753) (lf 3490073)) (node (node (lf 101715094446217) (lf 9371720700947792756776) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 7010564470111323176980) (lf 105015911276715) (lf 105015911276715)) (lf 7047258149) (lf 3473761)) (node (node (lf 26940786663461) (lf 139646432870446) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777927) (lf 6494019617145101828134) (lf 15503777927) (lf 15503777927)) (lf 8523735119) (lf 107213926858796))) (node (node (node (lf 84122371432583) (lf 918813493921480720) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062946280693907620) (lf 122606687617062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436416017) (lf 1071954575231516722) (lf 5436416017) (lf 5436416017)) (lf 2056435)) (node (node (lf 14026940559) (lf 8264961083723387158552) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 828737106817253384) (lf 31339772698647) (lf 31339772698647)) (lf 1007709) (lf 3309863)) (node (node (lf 1269909) (lf 9371873823335123632168) (lf 1269909) (lf 1269909)) (node (lf 173726931255340) (lf 7674593222366639472676) (lf 173726931255340) (lf 173726931255340)) (lf 1892455) (lf 3195253)) (node (node (lf 31339370061833) (lf 900819985864507444) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 828753599491670054) (lf 114912455598217) (lf 114912455598217)) (lf 7449976881) (lf 113262784528436)))) (node (node (node (node (lf 1597579) (lf 6715299469142098378768) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 9371954895824997842998) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 801734196187250730) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 11476787339) (lf 8265096187314162008080) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 1044957720908464176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762089264516544363790356) (lf 1098979472739041336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1148555360443547838)) (node (node (lf 14295408787) (lf 774706000816341022) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8781415869095107444750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843423) (lf 3277117)) (node (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 801730897652367396) (lf 140200551866551) (lf 140200551866551)) (lf 128108608430249) (lf 878301992559493136))) (node (node (node (lf 1613957) (lf 6346436645261274316816) (lf 1613957) (lf 1613957)) (node (lf 102815948431499) (lf 936823494854443016) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 936842189572014122) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443547861)) (node (node (lf 43433863553039) (lf 756688303771942936) (lf 43433863553039) (lf 43433863553039)) (node (lf 133603213631667) (lf 7674485120582419595272) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 130850474541116) (lf 2023641) (lf 2023641)) (lf 3227913)) (node (node (lf 12282224791) (lf 8265042151815214858270) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 6567779561946705330196) (lf 12416639129) (lf 12416639129)) (lf 1990885) (lf 3457359)) (node (node (lf 88859811120685952419553314) (lf 8265069181109560524844) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1071946878650122276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846250155) (lf 878296495940796446))) (node (node (node (lf 13355835527) (lf 8264916043329066860560) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 122606552842276) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465225) (lf 1071953475719888944) (lf 5436465225) (lf 5436465225)) (lf 16443580601)) (node (node (lf 1140973577) (lf 7822194189957278826520) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286613) (lf 765686707470549000) (lf 33538930286613) (lf 33538930286613)) (lf 6510288969) (lf 3440927)) (node (node (lf 972878684850667668) (lf 900812289283047464) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528610987) (lf 7674674278363839266836) (lf 138001528610987) (lf 138001528610987)) (lf 7852564517) (lf 3195235)) (node (node (lf 31339370061863) (lf 954863182198259758) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 6567833615037838524454) (lf 57729796874309) (lf 57729796874309)) (lf 110621361574202983892762670) (lf 927848737165393964))) (node (node (node (lf 92919001325701) (lf 1143993478645448720) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060971) (lf 950360687853895722) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858316945) (lf 8707718984583891894322) (lf 114912858316945) (lf 114912858316945)) (lf 17114816747)) (node (node (lf 14026940553) (lf 7822338305145354944536) (lf 14026940553) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 1071931485487333384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2056415) (lf 3244331)) (node (node (lf 86441664369572064459407374) (lf 837764092583591980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 6567806592340562624548) (lf 69823216705591) (lf 69823216705591)) (lf 6912794663) (lf 3187075)) (node (node (lf 97318121824421) (lf 927843783054671924) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 1062940778772791334) (lf 128107132035209) (lf 128107132035209)) (lf 8657952849) (lf 1008913531129298998)))) (node (node (node (node (lf 1409359877) (lf 8264825971336519286800) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 7600977402648716738632) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480331) (lf 855777391849996330) (lf 15906480331) (lf 15906480331)) (lf 16577880243)) (node (node (lf 1417355) (lf 6346391613663047041048) (lf 1417355) (lf 1417355)) (node (lf 26941189333009) (lf 122607895576632) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098997070630109380) (lf 936856480001851452) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 211114890608736)) (node (node (lf 954846693886673028) (lf 7527046288075924013086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813353) (lf 8781451897892126474254) (lf 31339772813353) (lf 31339772813353)) (lf 1843297) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7600896322462261133356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12752191664) (lf 8781451909986754379812) (lf 12752191664) (lf 12752191664)) (lf 1925227) (lf 1008913528579162128))) (node (node (node (lf 1105927) (lf 6862945479326081286160) (lf 1105927) (lf 1105927)) (node (lf 128654404575370) (lf 950349690858405902) (lf 128654404575370) (lf 128654404575370)) (node (lf 113813078204559) (lf 1062942979138617386) (lf 113813078204559) (lf 113813078204559)) (lf 2089207)) (node (node (lf 113809185431691) (lf 7527028270378879615000) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390676114) (lf 6493992579054663139336) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728663) (lf 936853184688291902) (lf 1728663) (lf 1728663)) (lf 3244303)) (node (node (lf 1677893641) (lf 8265096195010743402526) (lf 1677893641) (lf 1677893641)) (node (lf 12416524441) (lf 9002749779680795328532) (lf 12416524441) (lf 12416524441)) (lf 1892547) (lf 3359063)) (node (node (lf 127005875314855) (lf 9371954890327439704108) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 8707800041680603316260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429720636300764741676) (lf 927848736225869854))) (node (node (node (lf 22541666230281) (lf 837748699420803088) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 1044957720103157796) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465169) (lf 7674674294856513683506) (lf 5436465169) (lf 5436465169)) (lf 135256306679992)) (node (node (lf 5435957263) (lf 819738698689396760) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 792708305234821128) (lf 64325255864341) (lf 64325255864341)) (lf 14564368537) (lf 3195173)) (node (node (lf 3959676955) (lf 1008898681950601256) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 936830091722719252) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15638241477) (lf 3342697)) (node (node (lf 57728185999399) (lf 1008908577555300398) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9002803832771928522790) (lf 57729796874249) (lf 57729796874249)) (lf 139654017663206) (lf 13086654510))) (node (node (node (lf 110512261243017) (lf 9371765723749927010320) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994319) (lf 950367284923760682) (lf 34637904994319) (lf 34637904994319)) (node (lf 941365585509941392) (lf 1062947377185128498) (lf 941365585509941392) (lf 941365585509941392)) (lf 2048244)) (node (node (lf 1204243) (lf 9371954879332323426328) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 8781532959386884407304) (lf 105015777091763) (lf 105015777091763)) (lf 1728667) (lf 3457327)) (node (node (lf 999903581552459926) (lf 1144008871808188460) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638307647519) (lf 8707628904894762926116) (lf 34638307647519) (lf 34638307647519)) (lf 15638257831) (lf 3383707)) (node (node (lf 101716705222823) (lf 954873077803057204) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560226109437932765320) (lf 8781505954281794551846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315726417) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p21796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x654114856b04c62c1c56d8af1068e0b6457386a515d507e60ca8229068207e41978aeb1a462b9c6878b0705be1ab2393c09304811ab655c8039020a06c429b82be865f1d540fcc1950452098456d81f915ce0cbc5758af10d4b0d041a28afb05fe0aec15c861d020a2c1c1728ab8865f07e4573819504520d0411ccaf105ae0b6455c8b07046f041468b41f9832a09841148adb068e2bc20e0c6ad0ec5069e3bb86e8832b06440c98195159e2b6c573832f03f22bac35281a715e20b5c16c8ab9160e041468b861d046e08e41a7835b06b20702352c191159e0cbc0fc8aeb0eca2ae401c81b10ad63332197c19315b6098e13085d6845308a413182450bad098e11482ef065e159c0d581af04c6002c01c8af115b62ae417282cd160e2b9c30e82bd146e1a94393432f84520db458182ef15c2158419746ed807a15b40d7436d806a06ba114c22915ce348437682611a2a1bb456d87270de61a84695836c8ddb00d41148ae7036215ac58382cf15e11aa635486ec9a5709143aa4d0596020bbc6828ae09a470b1c1648ab91a062c1a68ac22915ce0bbc68a852503f234866858aea9a2b0bbc5708d0b15d607e4567827d04f62c1455b85b5012e098411f4d0b85862bc2681c0390edb15ac0d843d1875a015c221858307a108a61778ae104522ae401c876d036215842b38d0316011db61778ae10eda2bac1088b010c162c223b6c22915721db4663861d199b3484583476d8eda2b6c12282ef146e1c9c37986a106db1c4c1b68af095b316ac2d68506947718145844727848a1c9a51bcadb15c21494139830d15f51db61148ab9020a098c3b68d17057e1dbe31086828edb098c5818af1034e0bbc570834f06b60d6411b82390382187458382d915d60844197c601160107066638105007228e451e832f038219361d785068383151c00d81c10a8e006c326813906350cbe1978cc6845308a456d82610ecb0cac2b58b0705ca2bc2357cb03006a3492114c22905d21abc3a08b0705be2bac3aac21116020bbc5708d0506551d062b5861d0362002c15e46af85de2b843578aeb04221cd6580826d1a051a9637983db8d421c4c1b642298452073417783db048a1abc57581f904222b3c2928b010ae206dc37586a50dea1c9e11785a304da2c0a357c2d715e10f6e35783db15d51abe11481cd05de2b840fc8211159e14945808571036e1bac35286f5006a06c42b38b030b46092c11742ef84ce34545758d2315720bbc1edc2df07b51aae3bc86f485df0bbc315c1f704ce175e01a81a8894b0a0c2528ada8aab059c1b044a585220a3c68543db960e15ac19543d586d208b469387128223333408842ef85de2c1c2b58267065700d40d842ef959e099c19582ef16020bc61078d2885df099c68a8aeb03be15c42a58d23157215542c883d30ede18ac3b686a10dd2099c68a8aeb0a96348c55c81df0ae215542c883d30ede18ac3b886ab0e4e0bc417782ed0c4a28ec51b8a391a56186457e83a9004e0f6c1ea83b9095e1d0435787350f0612942eb89890b7a2c0a30cc3ab007a15b41de45d78eca1d542b8854b032228ec2b385cb0b3e16a42d78531160a2b6c56c86190be21b4c34585d7081210c2695cd231572104c6958afd0752009c1dc4d2b9a4628e41d5803d0ada0efc26e84a28edf12442498afd0eb70eac01e856d077d1556133854b1a462ae43ac86a50ede18ac2498d2e86572b3c6918ab904ce34542aa81cd041e2c042a585711a5612442498afd075600f42b683bf07a616443ad86ab0e1e0caa695cd2b159d34be57e8cef807a33ba695cd230aaa083c58082671a2a152c0e6832b0e1a1a943b7862a86570cac57545559a462ae41338d1515d6344c57e8555092634ac580862b03be1dbc696c6a50e1a0ca2695c2671a5315840d54d278eee1bca195cccd0655348e13380391a462c0c692c5670361348e01c8267036215ac68f4d2185b22bc268fc5bb0d093476049823e9a3717a45824d198ee61c9268bc61d057d345601a820b0351344e01e856d03590d561aa85069a231dcc3704d0f8ad6187415f800b0361343608282be9a172adc5828d09812e341e2da823e9a0b159c681c60116051b4e0c98045050a06e2068c77f0da5033e067800f01a133fe5628af105c22ae2444c88908de118c67f48899a0633fc22988889a0711a422f8a1e9a03058c0b382be99ff223c22b888699fb010c2b881b899f7026c2834525959e2b841388ada88f7145c270847b0a492bfe0608cf895b32b641438b0507ae2bfa56ccadb07ae2b62563c1db039e2b1a67cc16102f9112e28c844a96d306440c7819316d133de1f883e5099933d62db823e99e733b42ee440582d6006a1ffc405096a0ffa678c3ab093a15a41e04cef8ada06c2676c5b30b62141a675c16302ca006a674c4e902b5339e3a68ce58ef61cea671c519078a1034239844688970f142254ce18cf21a6266fc40d085117962da82428bc7179429d85e286bf0cdc275815a82bb08ec11f81670b6e16e4283415382ba12e40a9435d86be14141ae4cdd8a7614cc66dc0a7014a172a66cc5c10b8a151a66bc5c30b8e151a66ac16d02fd334e092810f029133461d4846b08ca0ed2667c16102fd333655c814115d5332e5828b030bde2b82048c091012a141a664c19305160d141174cc7820a0af2662c18f033d) (ReplayFast.packedGroup 6 0x8b437b87730dc206742a9826b16050f5600e8aeb032a2b1457882d51a462b3c12e8adb048a063c0e681eb160215fc1ed8afb07830d141ea4389833a0e240cd8553160e0f045814d3d85aa2bc269dc225160d1c5e3b387169a73041415c4d23803a2bac0ca8ac503a20aac1568af105aa22dc00e8aeb032a2b1457882d503a228f4294883b003a2bac0ca8ac503a234860c6895e9a2b15e42ef4d0f811a0a141184719803a2bac0ca8ac505aa0da22cfc0ff020a04460ca8ac51572009457582d502210f6e18681c486b3072c18686d115f50c0e02d81c685ff063c0e88291036d007600e830306b21c6417f859f15e20c0456782e906820f6c67fc25d15b50f6e57d8195158a063c1ed800086070d6451e871905fe167c1818cd506620c045678afb094a232448a81890a5225f21adc097047d0d66578859f032a2b1451c8a3d048a09641268b0315b616bc1ac835b12e633c62e58cc98ac619fa4c1c5af047d000637486f300011dbe2d78d1c870f05d41c34719832a2b144c18b030e320964578471993061c646788195158a33240128ab90ede331a664c71919fe33245784cff832a2b1438c8cf1160e155c2cf8341031e068c666c6e10ee61c5469149838b3e33340b3898299e3187415e4ccd8e32188631082bc930728e451e897313051ca63a487289307007413589829993065456282e31a2a0af257ec1a70db9260e51c8a3d0a0e05c42d68cc70a6e172a4b9c41f0a0d1dc60ea8ace8c5307fc0e4459f8c520ccc578819505760ae430e8105160e2ae467f859e8eab025c1214719821204140b84629803a08be0ca8ac5045e2b6c1268af0845f2bc40ca8ac504b208ba177c24d04b22b6c117cb03037b024c2d782ee80030a0c1a2822f045a14bc00081bc8b3f0654562818f0aae00940d1856f8dc21dcc38a836e8a5b168c2df42ef84ba090213fc3c90035044e1d48493076d00765708195158a00740e78acf039a0c040f38b010afe072402c805b002228e451e82bd0c3e333200ecae1022614b4180801d04fe070c0e582070b0a343a13fc30100220af200ec341060228f429e81cb00b2015455b801d15b60d3c1ac82ef15f6061413f8175124d00760ca8ac5031e09d4123808d045a1bdc3b986e1003914b608983010a5a14f44b981ca8a5b0c0415d449d960a2bec20ec5a5199109e613c800f002a072c29e82c084f309e40e5801100aa0b0455b854104ea167a13cc53b0b0a090c582827715b5044e5708acf022609ec292827d04f22adc5828afb012e0c162da834f0485044e57081130eee1b7400ecaf1032a2b140c7825307122c1c30e8735060a2c0c2a9819d033e33fc00e8029198e041457e849d06be047a182c61d0e6a0654562818f147228f42b183c10336067c67f85590a9e331c57e8b01060a0eac01d849d19ee0efa1e0c563032a2b1400e8029004a2bf455c83ab093a1d521c4c18f0aae0b8c0ce4113959e2b8408987190de61ba40ca8ac5031e0ba44c182ff036a15bc297857315f600040228b05156e08841188adb0b6a025c121834107121a1c2ef4221832a33c4562411395c20654562811305720af430e8b0719e2065456285570682063c57882e308860672089cae1032a2b140c780150016006407f8109020a2ae401282210a5a0aec29b85410c2e188430e8b070aae0b9c0d086e10dc61dcc3b387610d8e1dc46908195158a0b9c2ab8113160618a42df4113832a2b141738025147228f4089849109262bf420e83c09a4306545628245048e090456d452d832a2b142968cf184a62bc2296c341032a2b1455c8025031e2bc467f8443033508860ca8ac5020a2ae401286e9159e2b840c7852d0a5e06e40228ab704420d045788cff04a60684221c6e10ee61c541b44221832a2b140828ab9020e005415d853d0c3e187458382e7088608844a8459f84862b6a221c59f147228f41218adb0b4a2c142f08443199b196c2664983832a2b140c782e906022b3c0e781b692e7004415c47358606041c15e471389b61332357c55d0b391a8602d81c88ccf00ec67842ef832a2b145788cff05960b8c5738b070602089630e8cc6832b0bbc5708713044a06540fe87348cbf187415d41959a422b6c357819484e7197c25b8666832b2bc41778ae1044a348456d8ccd032a09cc573834713060d741c58d3912e509ce1778ae11a422b6c0c98ccd032a34ec57d8273068a1a841174d3b844a348456d8ccd032a0bbc5708973061a34e613b8275160a34de55b8d2f8b0a28ee02a81ca844b1c4c177822504222c045708601160609b469746af8b461aba112c22505de2b841368a3b1605089601a82ef0e2608942b081b09a1f343c58046a98dee1aa43694d358ce60d92699c3930bbd34c62a085de9a5f34841778525199a06544b94d2b8ac20caa691c36b15e1348613082ef012608fc2d785b519951a8e35180049a2b18745834d0f8bea2c120bdc17b019533361778ae1199a159c581825715e134163b98760999b09141954a3781ba2ada3b2c3ab0eab109c1e0441d883a141a389c0350e251b461a283688d631ac436846298c52104c3aa47638ac206ba389c1af0ac23412350c6f30d421c4c1b447558922124c1e08afc8d5b0eac1e046a580b613321b6c5790b390cbe3b3877084c701540e342298afe2c020fcc56b035506560fc836d03f2)) (q (ReplayFast.packedGroup 6 0x62445984eb067a1c2c3bd873b0932042c0b8815302ae05940b1802b0d411c2e3c0851312861a7437ac5d10d191bce31a894b0c4a161c4a48945094a121c3e3851d02c20e240b8894d0216134424c873b0ef61c1436d8947056618ec1bb86e111660494374c32105f51b8628e84eb067a04ac67c815b011e012c29246db8a3a0e4409b817e86a313ac1a846d1826a2bfa367c16b017a05f2363c71f0e150f6e1ed873a8d4304b400d45878b0e240424e894d031222cc19e818b106e059c339862d0c660e840b886810716331c05385cb0b5e0d922cfc77f0ef9161e339862d071a05b428e8cd506c204c409b82bc8adf046c0b8454181021002292c119022a006a252c509129a127628b838888870f1420143e387c61cec3bd872e883b13ac19e836887b71dec3c043d58cf218fc28d838f0d2d0e26271852686d304ac0ab43538af21a521a8c12f02ad0d3e31686330a8d0c463a986da86071374330419f8052067a17fc0931a0d0bbe37487770d6509e62c48587099908e633c864b0d2d08ce2c486a0845f13342c483028213150408482be844314ec0c2c04f038d04463a986ce803b156c2e54001803a2bac0ca8ac500022b840f18185043a08bc2928111047225420c2c01d15d60654562800115c2078c088823305d209e41108239030a1b7c3bc8701055225441138229146d0886000822115c10bb62d7809304ca0902119c01d15d60654562800115c2078c1178adb048e044411c81851a5a1b7a117c093022200042f282430b5e332a088c01d15d60654562800115c20d0457882d504a6110c088422d85da15cc17f42298afe28ea0c2c01d15d60654562800115c2078c1774111803a2bac0ca8ac500022b840f182d50711000e2c285de800300041178af10452000411c856e800308a40008003003a2bac0ca8ac5031e0d041a78adb15e20b5412683890dba1b843bb87730de61d840c28b030aa6168c119808b011a2adc08884130b7d0616000834f15b606545628af1049a0d0400e8aeb05aa08a41c486dd0eee1bcc1a883530006063c51c8a3d12e60614116808b011a044455b4229800200745758195158a07440f58acf04522c020c2ca3d147200041a9835112e60d3c56d8003030a003c0478ab7051a0a145828acf0b0a0c340e5418582222adc1468cf10b522c12088c0ed015e001c1c680ca800300040018195158a2bc412c824d16061dbc56d4001803a2bac0ca8ac51a7a0004088834115f6000c00e8aeb032a2b1451e816715e20da438a87730dc20bbc0e881eb159e2c041888b07156e06140ba8916822300041ea81cd0682044466682ee82230074575819502222b121eac00307aa00745758195158a04444a243d5803a2bac0ca8ac5147228f40e881eb159e2c042bf81c90022016c02c82bd0a6e187c2ce83c189ce1332177c38915e1044616d82dd1a762ae2000cafb02222bc411c81cd05de0e2437087730e2a000c0008b03036e1b4456d40018472073417783890dc21dcc38a800115b60d1438c400180022c04001823d0b6a346a0dbc5af047900060e68203159e2bc400184a5003a2bac1768239032a2b140c782ef07121b743bb86e9000206dc56d8573160a0e1e2da823c8223044457d8003003a2bac0ca8ac5031e0f540e881eb07822b3c5808adb160e2adc144808d15e20bbc1a288cf045a0c8c37a87790e360e1a1eacafb00060f5456d8af105de0d144a443d580060dba088c23915f62bc4177811107b62b6c1ea83c180060074575819507822b121edc2ef003a2bac0018195158a063c51c8a3d068a25240e881eb159e2c042bf8b07156e0a24046822d0dea1de438d83db05d20e1a1edc1c90022016c02c82c109d6187c266411195e20bbc00e8aeb15f604f411c8003039a0e2436e86df0eee1de4379870d064e044417482ed15b62b3c1a2841d12ee2c141448d3687ab0e2436f87790e1a04421e0c1d1047a2b3c29d83c085df06541778ac4878308ec00781c686df024c11d4111827a08e4001801d15d608ec11e80150a8204441604239803a08e45754229861a15fc10181c4800733fc001801d032a09145678aeb158a074457882d507121b843b98715003a2bac0ca8ac505aa09141b74003803a2bac0ca8ac515e20b54122818f0556000c0f58b010afe2c1c1ed8ab715f6023414483c0800700745758195158a0b54001813d048a0e2436e86df0eee1de4379870d04520654562818f093a071400880550a7a16141608ab7160a0d0404685a5051a08d21acc5a5051a02341184229803a2bac0ca8ac505aa044617483268007348c56783d500aa08a412e8adb048a00745758195158a2bc416a83890dc21dcc38a835900aa1274114801d15d6065456282d507121b8c3b386c70dba1ddc379853d0a7e06fc2c28b050b4a167c00e8195158a063c16083410466022c001801b0066044224ec229003a2bac0ca8ac505aa0e2436e87770de6071c0e18585061a1272583c57f0406098a114c01d15d6065456281cd03d608a40e343d59a462b3c12e8adb156e0f54144828d15f62c142c283db039a2bc4122801d15d6065456282d50adf15bc1c443d584ba2b6c0468d23159e091400e8aeb032a2b140c78af105aa0f5458383890dba1ddc37982310b4a2c142c282ab07b50e260ca8ac5031e0e22583c245032a2b140c78afb068a) (q (ReplayFast.packedGroup 6 0x61c4414d9d84da06c26cdc8751b3324c40c388ec9b2f147428d839a9b2b0ecc24b4cf586c233d41ae4d938ce60d94340898384ca260a6c8c2cb19011e26019811e8d8f1b1c3c44d8f8a0a05c2345c68b0e9536362bf81ca9b170024041494f8666253a6c4c55b0d09361e36c84348e071c0c3644d85809e34f26c1c2bd002a002c05746778af219da6a5c37b1a953606336867e9aff16a42a34d7d8b3619926bdc3930cee1a5a6bccd7911ae13644dd4d7989aa134446c4d778e561b9a2ecc5db0bb2151a6bac565077905ae0b580c702f935ce1e284449ae300dc6b7c569077d030e061801a9adb33ac0b84d6b82561b3c36885249ad319b46b3c63f0d2901ee03d815a856f0adc31145998b32151a2b6c56d0d5935960958ae69ac7132c0ad4d618e6e1d3a6afc12b02b5351e0968d469abb0f142404d5b8b52172a1f1c3b30a1a0f8c24b4d59806e0ef267eccfd0f09355e0648ae69aab023c0574d5382ce19cc6a64d518096020a6a7c6790d2d1b6639b86d88113014c0444d4d8d0219fc28385630b5a172a6a5c5d10d19346e20084c7898e1992687c4f10d11342e04880ae99fb1cdc2194441805a020a208cced08821042673c3c5088d2cd605b8b348ea704e43a9449599ce125267ccce50e9a148a678c6d1014603bc04e8ae719a704c400d4ac79a1600023bfc16702e11a6633686988ef7192c34b47798abe0ef23bbc66d0d291dce204842e8ed7103422347678ba20e04347475f80a213323abc5630aca197426383fa8ea704cc00d42fd8c760bf23a4c4d519a50b961728d1a833f15640cf47478322343a3a2c1d9158d1d0e0f08cfc836b06440da41b9832206e2118c193046108d60c98234876b0ea41da43b787520eda1dcc3a90771126e243849a833b063c0ce41a3831e068a218c511086112662438498892b121c24a45238a1e148a0bbc51502ed1a36289868c8d13144c34446918a261a4221bc511086d10d62888434885f144421744338a2210ca0d0c18f0341066e0c7819a895f1d4c25740058ee6001235bc7730d6d14c63bc85308d471de435147238ef21c8a36fc7790dbd1b163b586c48d4f1dec35347318ef61cc2279c77f09e51bf63bf86fc8e3b1c743af472b8e3a1caa360c7490d811ae63a486b88e1f1d9c38746bd8eee1af2298c7570a6113ce3a284f28d4f1d1c27944af8e8612ba002c6a7000906ee0c881ba9203143c48047358c3a1cd21ddc4db077533860b0812b02fd1a3e289868e86a7146c1a94aff89d633c21a8c33706a1149e28d852686b3064c1ac46d18a3a1b42573c51d19f12b1628d8ce0877f0eac1df4623891a188a294c5170a51128624484a088230ebc20843bd87560ef2223c519088d14ae28b852a8893146422444458a321112226c51908991a5628d86948d33146c34c4195832a2b12000c00115cd0d7e097835e830714740c1417d8a3a05f20bfc51d02fd1a5e28d86968d37146c34d47518cda2bfa1cbc393072d191632287509a93028c04e8d478036149409481549a8b145c2708526999f14746674d43878e13326a0c51d0da20274075801b026233e269fc011023d060628e81809a7b00ac04043538c920d4a69dc171023a045c69bc09d003534b626581569a4714641e284cc9a370b7c1738ba48d9f14743674d0587d61332392cd050e49341e0d98bfa817b02f4060801a8efb19c433785468d171dfc289877d0d1533fe335851306ee18ec3454cf18c860cdc3324497890e125a66ac5170a4d128e26e84a2999b19942be84cc999718fc33042398a3608e2582c51709ca149a399c77f0e650bf61c082fc8947122425143bb89120eea3b4c76b0ed12c0e25c84cb0cc12bfe28d863f0d2d128e31a84a285fb06cc17e4afb8f0a1bfe3b586fe862b189434243138626132c18a43978c960e5a385c11b025e137c0ab43978a361c2a11cc39704712b8621e80ce957301f4674407580ea01bc00d47118ef61c42381c77f0e0528f6047801a8e7f1dfc39f84ae94771914324854694731a042d4894d8ac6172a4a3c7850e6f1dac39b46f58a260e1437a494582c21b6a480c4d708d6148a459c57f0b391d86048801a894b28e44808761093a25344a384a5031222cc27586610c86251251cc1610db61d842528944946f19bc33f46f389d61bca4a7c6430cc1252e28e838d19a925164a289498a0a19fa4a3c4a506661d8424e894d067a22cc0c4890102c225164a389450f8e05c44a48d3900660acc6398c8103521dd61718ba28ec312744a687610d3a253a383c7750e0d1b363ba86cc9287190431e85468f8f19cc33f46f382c21474095817d0da21bca3b0c4a50c7e1f1c33084b909d6138c459894d0ec220de28d83950d2e14140bf47c7867a22cc24e870d0ec225323b7c51b072a333a3b0c189120119de33b86750a8d1d4624686750c451cee1468c56893f122425143bb8776127a397c489093d1c7e3a987508e3716a400e43898a360e22044c3c90999021e043800701111c662bc87158ab61672350c2b318e51296252894f0a361a841c4894c8d431a8448084a5129e1c3631f851b072a1c2e33686968de702f429280eb02a91a86252894f0c7e146c3e3866d0d2a062445984eb067a19942bc834f0b521a022c3c4eb02ad12962c389490de624041be86351296189425284870cd61f1c24e894d09a2) (ReplayFast.packedGroup 6 0x15062aa869d0a8e1b0c4058db3075600341d783ad002e004c3368d810d02336c0658d671bba111c21285cb090a09ac1d3833b067a195c32c8540901736cc0b887c50a0a1a040c58cdb0f411b0e2a3869d0756003400c810b1c4a1fd46fe880b023e1344284833d09d60e841d3829b1c5238b42ef8c6f057a38bc5cf812b0bee2b9c0ad80b101da01743d080e90d86339424c86250d0a09cc1358e1e98df13ac19e864318de0e2c0978aff06be08dc18c82091c2938be00c8017057a364c1cd4e2d89f205840b3839b1c5713ac24583ad0c86389e09784cc9c4b0ebc245851b0cda31a2643c33d0b0d31be199866098d305bc2834c6384be172a5d4c74306c92d3e09584cc8aab151c3f98e250a8e0034714855500320afc3ff800d1c522d3c1ce8b990fee0e4c3f385df101a17445cfcb9f18c62ea41658c8698c70b141618bb697331ffc0068019002e004c1598b9904821f6c1b38c1704561f9a5ccc2e900260aac3e581c90fce0c7c0d98be0969f003471483a106660cf43fb8b4f0ea220325a7c2b30756003400c837718d22e646fe82e1023e2d3a2aac01907aa19cc63183a106660af42aa4c63901a0064009839d07161f9c2ef81cb0fee0af42e88e27173f2e7c63182d518dd38a60d882ab035d389e406839d0fce177c2e88e2705860b2c5d44e27990e0bac5fc4e258a8e003400c8013074e0cec19982bd0fe606bc3e581c90fee1f9c0d982a117ae2dac1658bd89c47134429145998c6a1f1a293c5950b311396272852694f7061c42b4a738312062c4084a57831a2092527c38306fa263a525ca4f14ae29ec1298a4a94af092452b4a4f952a293c1268a729c43001c00780ae8ecb00dc2b28764951f2a3c1268aa8916322c441a488583160624410487f910a0dd443f48b1831a22c2558c18b1099200e28c851710052abe28c8517155e200c5584e1f84320ac2521c57f03ee15840d68007038d260e05c85d514851d0e0498982832306443a14d8581ea3612120c2410a86006a52bc24714ad38765548a8f049a298a70dc57f0389294e1048a529be71ae43724a918a76172a536c3f7010929a66f988ee94cf1b74693835894a715fc02781c8948f168c1184a358b0a0712519c055038524ae2e7892a945f295c54a81cf14d907c62bf8e1483af07c40eb8a35152207440f48a3283af07c40e68a4f14a6075c0f78a471c2e28ba51ac1cd039e078c0f28a691c2e28d2519c1cd03e2299c70b8a329c33013c0e14e17809e241e2bf81c686ff241c489837f12c9241e1c28381120d189e57e8e0a8c37155c30d86269c2b071c00985469c27010c7034e118b0a071a54eca9d1045383e2128db89c1b16941184e0b808a0a4c7034e09828a019a703c5730371381654e8911113a06344114a9d953a06240c5880e953b23140c38842952f161413141f183e22a7454881e714a5297e275866485f30b5c16d8bb883e307c454b81eb149d07c60f181f114bd0bde17c84ad05ed380e1238e01804233125d3c05b00aa111a5cdc5af04be0d6a5abc06b0e561aea5a5cb5716960b845ca4b57859a0b2c59c4b518baa1a32218c3c308aa10c259ecb3d16ae2e9c1688c5e967b2cf45a882db17352cf616282c716790c3e083830f0579287e2328a1e9bff114c22b8a20943f116c2358a1e9bfb137431a872e9bf713241f581549bf3135c22a85229a9719ac6a544a7826e0e440c1442f88b6173c2508689095212ac2918d61085d12863c287870e6e1c7c21784a70a45127e08d84df0942127c2b480a3014e02741de807d1a8e05526fbc093048537d6018855f07e60ef26f9c817031622926f8c11b0941301e3b4874e959315942b4868495772b240f381db03e62aea564cc0703da07545644c07980e2afa606cc0d184a2ecc1238c52981b3034124825316f930365c5824d181937be2e286809bdb111c2f04dc5820a0b02623c0ed01f2111a5e4c1d503b62e1a5c8c66d0d01200e21284808a57200c22b880688eb11d429548f191e237140c681891059249e1ba8373124d2e065c08bc904962e4203bc07700e2006a603c1e116d52e7610681a896ef2ddc6038c47048e2e72603c24b049e2e125bbcc19180e09545bb4deb8ace06aa6f4c47108ca206a6f3c50b0a4537961ca80bc9bc7142c23285229bc30324063801a9bbf00e401e84a09bbb14fc2a185e0947b36fc6678161023a04d451e81809bb713c42174dd999ae1a026ebc4db080537560198db2817b36fc05e4dd38efa1a026a6c51b0cda35326e8cceb1a7502f605e84059b7e060c0c081350809367601a8d9c9b9f023c0664d41814635026e6c45b0d15372e335868a9b93363c33f4dc782da06026e2c8a7031620626e1c36718e5370605385ca9b7f05a4098817e9a6f028c69b4dbd9aee0ed26ddc6b90eb936e621e84809b6f10242194cd3826a334a6c3cd8702ed36d60b181709b6705840b84db1848e09541298c269b5f09341278c549a7f001c69f4dad91fe25040c3889a9b57002400a811e9b53143424c457d8afa15ec2664da78a1212621f1c46307c536262ae8d889b4b0acc43e48158316062440a41938326091c0cf4d91849a094c60947759b2236943ba8c729b4b0b3c1698bba9b232f346c88cb89b4714246d0c4710d15367e31d868b8d16148a6cec5671b3923be4778933030e21f2478c93511e2)))) (q (q (ReplayFast.packedGroup 6 0xacc60b4eb9867a3ade1d08eb3074d3ad61b382b303322e5a758c33d074e1a1431986811c5a19c4336862d07423ac4759c5b907353ac6275833d160a04ac573815b01da0ac410c8e171d5f19042a044338e66167c2194ead8a0a058c3b04eab82c235540be4ea983660a5a1e6c44508920f340654e4789d61982687c04504f606e20c0c161030108f62db823c947b28f46074433886a10cc2558d0e97bf0cc455c4b4385c20b8c1658b4317be08945eb4b5b87ba0ed259ccb5516b60b8c59c4e17867a297a2dcc33d09d604bc1af83510c862bfc4a782370432385c18c423f8b7208fa6d3c189119133d60b380a1015a33d2208c50308211d5e27387568c8f13446d342b78c8e0ada6cac4d31b2938de0758e4682d305a471b4dd1814637426bdc64b1af5353628f8d4c9d4f164c32e4ea58c6a0eea74dc4dd0c6a253a263c4b5098d364e74d8d929d47046c2514ac7958e2baa30ac58f0c293a8600c800d023d3a7e00685469d3b149c1134e718b261992341cd031ce21a0a74dc48f091a0af23a7c68f09561d3a74ccced0bbd0bf619182fc9d2713447494e978026005c1d680cb088d1936245864c9d2b0f2c3be4e938c4a369a557cceb0a0d2ab62dd841f084a2abc55685069ae7109420f84448eb31c8c3ac4c01881a11cc6b9469b8c960e4c34d4b0196022ef40e98c008ec312fc09687609cbb142c72e4d63896e358a748c0210aa6068201cc03903513a3e60386129d1b076470948c1916a02e44604e8b80723952744c5650ac61cba3b5c4770ed53a1e0cc8ba49d0b012c00d4e8380420682740c0550195110669f844084c309840614e7f848a342a73ec3c508f2392224fcae30756127a57dc3530a8d0a5657d829484ff0eb413f4e7b813e1d4a735c247177533ee67d815c985b102472046d988a602e40bb86d9185917962f28e6b02ca141a73ccc8905c22eaa5a5cb4b174a31741688b5484f309e40e44e77843a08a41134dc38a7e0eb42a183af1b8521fe047887e9ceb099c5ce487f8096032a189c31b0626191c15f456d867621fa01ec03d0ad9399e33981670716399c6074e7391360a8c4f54e7180723492737c08f019539b60e181c500b209e2735c09b04850e161c2838313b139a6734837d06ea285a734ca1d070628423bcc2cd18cd0fb61f687789ccf04141b044398872141a43fc2ab074d21e643f837d070621e2732c04b010104ce189831b02660afa731c25d018515a62b480370d59398640f82a311cd397e25985069cbb102422885d509421a3a72dc3c9080539662288de68187024c05740bf817e030a72bc18710c939562b581ae9ca7394c1be838513bd394e50e837913d5304e6158c1304a62e0a6c7cd8f0d012b161c78ac49ca306344144e4f914206344134e3b816238ea40bc189102d22960c5818d1149353e1c78d4e9c7b058471e8cce9c9b03145734e3d8302023c71c4d5d872a03140c04495880235741ff446188c20ecc24a85229b6f112422683c50909351e03e84e91c7a352264cc3c91c9131de1be8dca982330440ad4c2d8ba636da60cc0070012032a607c78902e10d165c68daf181d0d0e1a18c2d18ee0d1c64c4343868a309c1a18c18868b0d241a28c6c98b70eb424584cc987b146c244866d0121304625c8d4697032e046088255048e30f2608cc5b049e3042696c4b71a59392e15f83189c93100c1fe855f0d59391e025802b0109391661b8c7b068e32aa721c46908ca114c44a4e41890e14343534e3f8ff214924a3c5cf0d1e251c6db47bb8f76006a71ec12d00e6055271dc47919cd36562868d949c7304d4081801a885f1a7421743e389a60f8a3abc55b0ead318e2d78c629bff116c6ff47678c761d9a71bc13102f9380e0f28e0285f30b7c17c4dfb896a37ea6d7c2471b5d1d2619087489c6b146c71a4e238a12388a6c2c2011b092e760178b9c833f063c0cf4ddb8256252a3a7c5cf1bb61a3230ac90108d61d3c3b486148e2712243894411813210425c5c16d0a3a2e2a71ac48b075a13ac31f84cc95a331bc006801916e22b443428635023d35362a185450a7e14e42a04c6f98de19cc5b8868098df150c2a2848b0a7e14e42758ad10a260e9c1d08c6f014e05bc07a8d4d02b604ac1cd4e33818a1132718c4dd0e5d38be19e863f14bd387619e84eb1995370e2ef844c99b708340d64b718a8614e466d4ad18a8614e46c78cdb0d011ece568879f030e1eca568c18903161e3255dc5050d011d162e985cf0fd1155655d85550e8a2dc40f28ad09b830eac1d684e908012e6624583ad17311b261d58dfd001a122c00c83ad002605cc36483a706660cf409d811f02e213e4282867f1733196432884cc8d930eac6fe800d003205cc364868109ee1414339866d02e2047c19e8e2b0d970e6c1d046c98a720034714849d0a86151400c853f04d61b242a086cb0fb61e7c3f981870f660cf43a18e1d1be238ac15f8b990fed1b2e2a185450a7e14e424e8541003206240c587950f221e343a18e1d1be238ac15f87990f2e0acc6e146c984d6150c29c8dc08a270ab41d3442b8812144c36486cb0b3e1cfc398869108561062716c6730d01389e19d83a69c4b192c7134df1875e122c5edc167171719cc2834ae389be37c2405c66d0a360ebc24581610a0d1b0e1d583ad00fa13a41fe455595762b8c5c581d317b5) (q (ReplayFast.packedGroup 6 0x2d44ec8ec111ce0c0c1ce889312fa14dc4be89590c6627340d583251d0d224e05a89d9072224b47608ae2816b0d04181839d05d202d41cd86350c5a273415d82b31126256418f8c5d18ce0d9c4be84c51b660ab44738d3f10ca02a402f808115c9224e18189cd05660d04174862d05760e74155897d06ce31746398321098a239a43dcc8b177607445fd40b5967202d443282af172902d631f889311ce220459c8395125a049c0af830306e21f9c316866d1ace27342e685d9063e279c4ac80b510f6278a5cac959063e2732449cb39072a224c4964b39872a24b4174834106060e7431689cd05760acc62e8c6706ce25f42628ae3855a395c47344df89be046c3bf8ae30ade054c0ab8d9700623ab2590c38d07220b02576c1e903ba2db244bc5790b521502172cb3905ca39e2187c2e317290c0e4e6839d04e62c844be82ab055a2564432889706062bb44738ec11c8e27646b1831f00ba360c1878b9b859e2aba576c32500be0c3c1678aed1b062aba187cc6515ca0b8c6c18b9486072c844be82ad10ca0e741818ba9061e161c4738187125a0e341c882ba912f27341ce8897164225f4134868496430e7413989cd048a2c8417888979736322444b8ba916ab2d5416482dd172d2d565d282d318b9225e1ce889716a932261ce89cd17362d8c5578ba9860622625cdc2f905ca3222590c3670f8e277a449c32312b218761578e568a6f0d9c4e64303939a18741ce861f0cc2139c72388e704e614f429b88930606083c2ce4303873a187c30e830313d2391c473810f1672041409e83030f1122660828cc707160afa44bc39d1126239c0a983511a5a276452f831f04322562449c325064225644ec82af072221940c3892c91172e6c34240b58786116405a8d869103385c2ae8e1c90f713ac19f8d7c8eb3007c2a583dd09260edc3ac85908d13175405b8cfd0d1121ce399859f0ee612ac34448638666190c18b483182e220760198e3c856b399c3bf429d871a0e8214ac2950efe0a7440e8295067a0ad43cec38b07410ad619b8294853b0a5415a829d066f059c3398e2d0f8e18b46638ba8853b1dfc14ac295053a207415ac9451db50a7614a829d10620ad440e429d90f62074092887306422204159870d11320ddc31d82fb0e0e1e0c67f869d05390a5619e83371d6e13ac19e812b02ae056c016812b0f3a0a547618ae7022a027c7424437895610da19bc337072e21ea19bc2e91d5e20c47178e1d0aba0f54440879d0c7e1ddc31688730bb2218c15d82b31126033c05c84c5164108861af8351066e04bc275863f0cda332c6b38aff0c5a18cc11b85790a8e0c641048220886710cc3a548558ce6059c76f47618cfe09cc330857b0ef90a563ce82950ec20cf472386850c7a190466c4761852a1e74055885509f214140b1816f0ec2321a42ac0ab111622046f78899052a2c1444b869d015a21540b888730eda08dc1b38aad98e62eec162833d191501ce096807319d1222e14a877f022a02ac05081670ce637bc44c8b05112e1a743ce8e2d084e2ab4212846b1d9e222a14ac79d103a0a54440867302ce3b744188189112e145c66a8e2d096225ca14ac81d052a3b6e41882b583120a7624e8896852b37bc44c866b056a02b442a879d128a36cc05080ab10f638e431d8ae710c602c42e8822b053a0a5434842b59bde226415a888106ee0df476d42b586e237bc44c879d0ce6059c76e836110620e0c43d82b5181d3b7e4b98e2c9dbb36cc1c680ab1c793b6e418894510f53b6665a8bbb1d77093c6154def90c637bc33683d51b020e5c34085c910aa0e1c43d88810c5a0aec75d88729bdf1e743368def0b821a026f7c66d1bde28ec3bb4ed78ab609ca354c6a90e8d3b5620b83d907690c2612285ca846712e418482330392016426646278c4e0682004c00f001202026f9c14f02e10b9e0a883f9010d00962ab82e7004a068237cc0231be601aa360c08d06b202ec36086f89da7153c0d04ed183a20682767c4e904fe006c03983fc9d9b14946d9474f8b3e1ccc2e7843302ea1d3a4a3c04b1b9d114e22989468a5b093c29642d19d9a0b6c1688c669d9b2d741628b529b4b138c24a848485c3220c6d2887485973b341658b41059a2e8a165c2e105962d4a766cbbb16ca0b446394ecb95f20f746514ec9802e003405745ab8b5619fa271c4e709c61212207c40f08993b1e008801501993b16204842e9be737cc0cf4ebf8dda06bc2b084009d67089c10f804f03953abe095876e818303043ef801a9b0700bc3b14c718366257a367c097047508f60b0851d014a08ec11e86cf097e33ea5dcc15f024e0dd40bb4a3d99c205846d98dbf147906462a6819117570ed45d0c7230dd52abe5578ba118e20b546324aaf955e2ee41628c88955f0b0c1658baa898b0cf41d383a11d8213ac7578aaf0c5a19f475f85430b8617042d485ad1ace131407a8d831d623acc761cdb3025604647554ec1871616e275fceaf155e18cc316833d074e2c142a086411c2e16541358cdd05612abe19e84eb160a19fc33082730cde19c43208d890a8113160a9815b023212fc262812d155d3ac60b38ba89d3f3a7c7144eaf867a0e841d384eb160a1a143408e2d0c5a18cc27e866d0ce23ac415682ab1d6604ac573815b009638dc6e78eaf1a453af618f81b305662f8275dc22b06ce) (ReplayFast.packedGroup 6 0x3af2110c70d044118e660a8275050a31045f082af0c91126e053885684430f544d1892302be1f6c3a88d6906e23604319862d12fa17644db849b0db2048c09388d90442266224dc7db1ad236044be89230c6618b42ec89b7017218d44dd86250ea20dc44c583d51346057c33686870242131446c8d79024618e434f8177072e1e2c36a86d713320aec3408d1919ca1b3419082b30e92225c24d8c611297008c5ad48b38026006409d8c5a9117061c491487195da2b3233bc63f0d3219dc34b486f97b22c641428c088d63262c35888ca90db06cc435cbcf17b20d1c5eb4837891e122427f8c0e82430cf409047f18a8a15023f7c63306c318b42a0412186c204843f5c6571b01048619d83610ea235a439e81210fd612942eb8555010e029c1b08d690cda28e46c047eb873a1d42090c33b06c235a43a8873d073a048239ec3071469048619d84a506c218fc273865d0c6606ac2aa805d0fd618b424e8d69024223643d388cb1192176415088d507aa0ccc22d82bb119e23341598c44824318d41b0849d024226ec38681891241048619d8361093a04844c5870d0d63062448b4121893a18d46bc862d0c4a1294090897d05420f5419982bb1346266415981b317ad0486087863f063a0624323873d0d621d240a48121106e0ccc48c47eb8c7e139c32e86331ad219b43f584250d011fb6016811e8fd7356c3404361893a0d82399c18911990d86399833d06c2164634e88da86c31ccc1b085910d3a1cca1b0c7330d3a0d823aec3ab1bfa3a846d9436186660cf419d84a5133625fc46d898d03660d844d283730566063442c86d103861d74150839d0e3a34e45eb473580be1d22399c333133226fc39989230e6a0ddc1b089a28e6b26fc39989230666266419e88d9024a18ec4c5831d06c2268c33582b305f61c1c4be87830ba21a421b0c673071a05b41b183611296371c1d1873511151d766df82b917c51cce19987330e730c0c4d14733866626641c1833d11b2049431d898b063a19ac159815f05f61c1438487070e220c443c1834d17721a44146897c8e3b1dfc6d9839a8c93071451a86490eed1bf60b08eab006605c2344c0a7136118e6085810f094626ea2dec8db0b23062449243cd879a033a1f6c42307d913c6283866d19e513be2af8d5889db0d0416044d78e3a16420a6c75d0b21044e1ee80230b7a0642013c02702250136026814d010111b610188b288b300bc66d44558b2236ec03640918b9619c404844358da234da219c4e71a350cd62738643066a35f21dbc559076e10c66bb819e878700ac041429f99a61332096cce102562b9c1b880b1093a04b46d980c10fe628246b589cd10ea25146ed876f13e627e4507863b0cd6175434887850e6e1bfc14f895f06762b94500811b8786116421a40c1898a030422a84311b66046c0958ae7016233841b889450ede27d45068a030866273c268850908ba148c3a586fd067a33a403f896103662b8a219cdb30fea35ac43b43b18866388a060c455018211742188db3023633841b889451bb61a741d8846d13fe27bc26885091b3d11b606080d5025a04ac573833d00e6373a1d8c4f10cd6270c4f6863b076110de3358d9e876311742ea86890d1e13bc25040c1886236cc06087ed1ad621b2060c3b1098a03021d8c12b067a2ae2060c0c109ae1424268845519c20dc44a28ddb10d221ac31d866b1cba1a2c22783b0818336cc08a811902562b9c0608d6b10b5030600b80c10f290ec61d886c30f290ec626b8db3021604ac57380b119c20dc46b5885b10de175423683b1092e1ce4399859f0d1a1a3c278843689af36cc08d87f11ad60a5222ac4d7025a3abc5058db30236281c28484d108a9135e0968db30fde35ac238887088db045408c80a11d9d10c60968ce1086211b41ca8a0a88db04b42188db30fde35ac438846d0236281c28484d708ab33841b889451bb627c44fb863b0cd613143454431898a3abc22a8db3023604ac57380b119c20dc431c8df91c4613bc2768a0d08621cdc4e5878516a118e6757812b15ce3384058874b0e6610c41e18455086a135c1b885d309da13c44e789450d1618ec4e0412d893a04ac573812d018e18e43f98ecc8c7313140958c8709d618e4096812b15ce031c0628cfd023633ec67083710a4a1fc426885090fd6368231cc12b15ce031c096851d0c72316c2924cfd8f2a14923f5cddb19f604ac57380c7025a19ac3f58ecc99f733ec67083950fe933ee0958cf715cd15be0b0856e99ef04b40638ecc998f190431e8cd69913139c3324c1189ce348a418c161071a20c203ac33d00df13ac04e80a3182201bc03a85250252161a632c37b0baa19ac3484c5d887a178a5d4c8450d3a12744214b5b8a9a2d6a297c1a71a4e1b4c2978746972b130425a84c9097615f410c83eb0b392de66128bf5050a2caa5b7cb7916de07845804b79832e07b45804b39996e30ac1438bfa95cb01fc674429f853e3aa2571c2a10ba60a5a096c12d1aad026604c80cc93c7146c712475f825a1d7a2abc5571d0524f62e885d3127910e60bc843892fb12744be457b82ce0d5c67d43bf8af615f467b84dd077d0f062ce86430781224e076817c8c3b18746d88daf181118765c38bb504962de229bc4dd0ec102d605a89df066f0e2c181c3370efd02d605a89d907223b0449688e70c3a))) (q (ReplayFast.packedGroup 6 0x150c00c80170a7e004c3fb879708ba062c3dd8eaf025604442ee8ae5019a1d1439c479b893a0d042c987b10fee1e5c0068019002e004c3df46e1893a0d04370879b0fed1b862c983410dc11efe0c58ce10f751ec619e8545003204bc32183168dc3003400c801700261e6c3cb818b0dc21eea3cdc33d0a8a006429f8013025e190c0e38e4a8f270eac6fe87c08f1704ac71a473989062cd2346c66b0b9e1a3239ac3ab1bfa2022326c1670c9905b6339851d02da1932334c53f002619a2109c2131b051a260cc8019001a1a2408f86c91b661efa344c33d002e004c24e880718de1a243df86e182561b460668ae68d1306240c587b118de1e6a09bc53f0026190c09b839106360e94334c2af038d164e19e8c6e8aaf13f427b84cc86b716bc1ad43bf96462c3c0f48ab6854b15741e0422185ba155a013c54b07ba009a0eccc95058631fa092c5cd1b6d044608884890a3a137431a84a31bfa0eac01d867f15921a143be86410cba0efc2c98cd3014235d2088c111072a12744f5812510ce1fa46d986e103b10446088869d024a0e341c883710442270c4e089cb10b619ac31d84d11b45088609283910cd20a9442e833d04410a9634e8125071a0dc434486d1067a0a92368c69d19fe1e1c38f86d11b651a2642f8689067a204a334c391024a1a741b886690e6a1e4c42e868910261b846d947358cd20e441c6869d1b66042c69c86d10e961d342cf8ce519fe275c3238625074e1dd413986850dd309a417846d188e2063471187e50dc22392334c391071a049434e837110be27444ee84710c7613442848e230d161d343348ce51b6619fc366c10b1d25044624e8125071a0e441b889d913be02d443289e90c76044447386c7867a0e9a088c9cd13b216441d387090676044439a89588d3f063414a447b95be10be06e8ab4885710ac45a806112ad10ae02f806311c50a960c688e0847b2e8c16a8c668443063446f41d9831a23a20ccc3ab1bf904960928391093a276405a81d8824b066409281d9874e0cec1524125855e0ab4092419987220e544ed869d07221f841c689d1085606640b086d11b6608f41108dd1014e197c6078e4513a6040c2288e4d13a906661c889c1072a276c1c689d10a3e10bc19d80a512a627044ba85d706ce06640ec442f8a2609cc1d38a3705e20aec3ba442b82560cf46438c6f1ad50a96052812484430e443f08cf083b32eec34e80b5074e2e1c19d82a512b1052656181d916d9049609284c90a7200343e481ad071a1f8c00c854516423ad43ef41258de6028c17486d1038605841c684c90a3a04944aa8db3047a029c69d81a91386303c41b8d391a82040c449855502922b6400e41498c3a2ddc1678b810cae0e9a092cdb302c21b4469d80a703521a7c335863b05d2070c1c684c9021636ac69c8e3904763934363895111ba272c4e389c906460494243850d09aa10246a08893029201944e2847b085e27320a4c55506e208840a486571a3e10aa363c36705662e5c60b82471126310a34fc38d072a1324174895b13c236cc4e78d3906ce0acc0cc803303522e5a2bdc1b317ce2f541a38bfa89931c340d5445398fa324c1758c04843b08746c68226835712740d589bf0fba26342bd89a5024225146d9899b014e34e415989b319e2119463d41ab8af625146d980a7014602740d5873908a613240958e39093a14fc2a183af0fb6177c71986c688a718ec0908ae71c9a02c434f86e9027a1b3422987d50de51ba624e81210d8e1ba422989b68e7312744cc87d10de6334c72686c683570dc40d58ccf0fa238e2363c57b0d8e1a7c4c746c78cd61ba428586c71d8a2352363c4650cd6048426c86c71bce26543a585cf10e51ba6090898511a61a244c946d786ee1a2631d868919fd1b561c08e5c8d9b1f5c37988d48d8f048467f87870e3e1e0c38383770c7613642c889871cb2261234fc57b093a268c4d2899d133e06ac31d81211cba25da2bdc6d102c214743398df10efe00cc69b8e3d091e04142bd83648d131b1c2c8c12505661ba21f1cafd1c010c966ef876c82431274090431387ee1212090c4c502410bf609282fc84432b7456581cf158106ae1c0837712ed04860d582210626164434e82e90606263419087dd02420e84174869f07360acc290818d1b66216469c8cf118bd0c4e09083a1074e06ac11089bf131625f446c8321024a18ec1b882e90ba20c4c17e82fb094a0acc15789a310ae0e34445431386e21c1c3c186910cd61ce20d5c1ab04420c9434e899a83570c940d5822106261a7449243138242060e1c881370f3a36fc1d2818306262c1c4318d1704e50c5e15f8316864b06ac4cc8945124506ae366899902423a6c46c89bb044226fc3ce87db07421b5431686331316043c1d380b50c8617441f184e7066a199425281ab0b260c943be8681112e2e7c11b8b5887c7236453d89ab137623644c5810f055e1294032858f07c61a2236ac3a70f3a190c4a78273160619fc2738d8908da141433783191a1a05c2366c2210312164234fc69d134918e65398a57113d0886262822107aa1c341cb81210d3e245448b89191236227c6b482b306420e1c6c08521031a197c1d38c5f104a03cc31c8b1c8d3f0884366869f1b4d1b361cb87328d3f08841ea8397024236041d381890316233c4088d69055e197c46584a5146a) (q (ReplayFast.packedGroup 6 0x4ec53284fb0976113422280f3011e3a0210ec5d11251019e518802114e2078c09e86a5150e3a4412a86e5043a1ae401f80668d4b008409e84890eca29fc2ac81a10dc61c3c196421d83c60c740cb819b0dc61c3c19382e904391a3e02080d900d504ee09d813d85aa29e209dc13b05d629d424682e90d1d04ee35286e30e1e0744244848f02760c9c522813d0f111a960e884890d4a12242ac855314fe1d9454346a59da206740148a7f0eca1a2453c468f891e0af2345c02b0916123c0478e848d1309641268a868cf712c472f46698a6614d42ef464d8912141a21fc013002e032a1abc35708d211944464357910e11c451042f98a3212ec21f850685b3324465582d919850b96172835705f22cec16e8b62861f0c3c5aa8aae8c37004400a80ca861f2e6c187435785ca0be416a82d9167d0d561ab835488a3080422844ed8bb235a21b5c11119c10ca6194836b05d213b2265c08f01de10f402a80cc8467132c11945e7851a1b020c8c023032111860148460876f00a41db45e58aa23b522eec2d30c3514b631f88808773154c29640b98a1602e21cfc5590771092e125839e844307a411042e781d621fa10dc21b05cd14ae1d7852a8b27370c03f441189f61042136c26705e108fe1368dea8137026c11f45458b6a1792295ce9700fd0ee601483b889cb13944e6863f0eee13142e6863f0a561f7c717858d110213ac19e8ccb0c5a18d42ec89cb1392116c3098c071c4514ae14d86c689b3365c0e580590d4912ae2bf84a984120612253c6410afe297a15bc67b056d12860a1806c88c315646de819e88a3013c7084409806e1d942138dd71ae90ec62a98cc4873f09d40468a4686d3147428384bf02fd0b066f4881f08d223e20c0c5531c0105b645b8d21107504ee0a0832681a70cf42758d5e80f70ce403d407f893a04ec03f87ff01a60b0440640d38d0e04ec0b687c300fe1ffc3448543002e14fc0098df10fce034c2f3898282db01fc09d849d02da1ffa09dc369027605b403f8801072a377434c413b82760da41cf84a70d1201fc6a684510a1610241d585cf0942118434783711bfa1ff41d880b10301129e0b6836888c3114428584a90956148c6b08772873f01fc0b687fa86d31b2428f807f0d12150c2a2853f0a721ef42a083d50bba1f142e78ab31be1052e199879c827704ec053814b0d921e3a0a5c16d029504ee0a583af0916062c0c6813b17161e8a09dc539001a052c05681b102760b046ed833d0efe1f1434485430a8a14fc2ee85cf173e22641d0414b814e01fc3cc814b031a1eba0a5c07f0f32052c0c587bc858319e428d864c853319ac1bb868a8333308c605825316f504ee09687b8826f139c19d8d7c81731344230407f8032127403f800d01721cd4248811f093a36cc36487c2817302e403f83ab001a00646fe811f026e062c6d987a2826f063405cc0b900fe127409b878d0f3e1e8409d801700260e540668180827706243c74137817204dc5688341001a151400c853906660cec16087f90f9a06bc3fa80a51d6a1f7209bc07f0a36006400983971b022b44405813b173102e60068019002e004c05c86c9026e066414c87bb06662b4214cc9450fc106663cb89450f1d04de05c86c9026e0a641bb863b09b219ac24e86890a86151429f853906d204440c080b10a82116c2e783b103321f921b4c5430a8a14fc29c83690a121e4a1b4c5411b990a6605c849d0fcd04de05c807f0f5102e6343807f0d12150c29f837b0baa179c1cf852b01720da40588299066604da14cc5d506f60d042a280190a7e004c16087ad039618ec63287850dfe0a6411587a7055a129c3348be4894f06cc13887a518920cec1758c4e8533150c1a0801704860a6460d81b305d61e9419d8c1c86d3150c1a080170486151400c853f0026129c16087ad03960da42c98c1b0cd30acc3d5459384560a1413a87a7055a2f721b4cb33162e0da4589839d04e22c6a05cc53f0a86179c1a08017048601fc34480130f46034c05c859316662c5c11587a7055a2c6c1388b13061a2c7c1a38b2e8a571a1c29f85430bce0d0400b86890baa0dec03f80130eba034c29585938a86005c121853f0026072c1cd8b3317fe0a14617452b8baa150c1a0801704860ccc2958141164a3074142827517da19a4627452b8baa1d742a18341002e090c2958b47161608ac05c82750f6e0ab45a4452b9d363a821cfc52b073e1e3a295c49d00fe1eca1cfc94500fe1e341bd86890f2e18ec63287830e0e16443ca4369963e2c941758b12829704ac295407f893a164c03f86d10e720da419e83410032151417482c1073e052c109852b0dc20acc187439f8a8614fc24e859300fe1b4439c8e1d067a0d0400c854505d20b0427585391abe1b84159830f1d3e0e6c1cf430f955e1d141878b548e8b2abc16c8b548e730da419e83410032151417482c109d6150c29f85390c9e0e9c2628e9f0e72357c370823d856608f4556473985d2294c0a58c5b153e2a641758a6e86d30cf41a080190a8a0ba416084eb06d2054c10984c505961b863f9879503161ee2368c6d10996385a368ce2f0b2601fc19e834105d21b2c295c01700261b4203fc59309d61274344854309160eb429f86e10f361ce44f18e2b0bce01fc241874508b614aa03fc07f0b3637023a2c74515551ce619e8689001a) (ReplayFast.packedGroup 6 0x16e41cd836505660c5c70e8e2f098a31cc63381dd05aa2d4c7458ba286730aac156832d02da12747028339031616e415587cb055a38141cd8e1d1c5e14b43368b911ad218b41a985c30bb2178219cc2ab055a05b4194832d093a38143da891108e20ce4487870b09bd0ce6155816d12220ab41968e05067e131419c82ab121213444818de70e961d342cf8ce51a96244c1c98d811722189432f82690c8e042c165433f907624140c3818b116e2c144af416d893a05b41968111072a0e441c682ad05560a6c1d980ad08aa128419f8971031a231a19fc33f06f211a41b885d10cd618ec34887830f0a1e1c38387690e3e1644462869d0c2216ec24944a192ce063445d44938dae23146d986851c46199c6fe88c288ab2ea441f8845107a1b5c40743b3898a0aac196839102562b9c519816d02220e541c683291b66099c1358d390d021a1427e867101a613ac556804b1c6e07641318d230c9e19042ef8b9f0ba217a4229896487073a2c109827282db0ab4155849d025a05b21bfc53d1a610de64b6818d117d0d761ae862106c50dd6238846510810d9641e818b12c50cfe45c818d12c50ce6056890c865b0ca41d0413382661dea194c329073a36fc1968161181e18d4197c26b0d090cb61ce8ce106530ab4155833d093a38120acc37f02b2254a193c8bf0766230a18bc2bb0cbe187c7234077867201dc0a942e98e4a16fa167c2c505922f32078c19712bd033619d852704e5025e025843d01e2025c06642cd887a11fa15ec54f03da3312154c533152109f6316862284c703b46e7417b89ba1332029c05302f508a627383fc83df09bc30e81208273249c0f7892e826719d433c864b02661a6c2c281c7002204e418b41f98ae21aa20fac2e51a1a0c3a0f7c37506f227020eec10b02a60b4410981bb975a0b1c5d14185830a2b320cec333033a253a0d2c12f17bd06762ae866483370b1c5b2419792c60acc4b34185830a2fd20c8c285051a2fe20c2c1ed16d905664ad83831205055652a81e31535050e1838a3280f716140e5406784ee383200fc4ff09fa1234247801f06c60d941c582bc807312fc258815a803f123424782bf0072019c52484bd097e00d400f8319032207f43b1401f80ce29246ce8a87006a007c0a18a708073123424782bf14ea29e40338a49091200d403d82c3059a00e453b8155148901ee246848f057e29d40338a491b3a2a1c01a801f14e201ec53b814382b208443b1407b830a28c40338a49006a007c53881ef00f61d8c0a1407b94f2007c53881851462019c5248d9d150e095c0c881fd14ca0bac071807a8323007c1944185803e29c40338a491b3a2a1c10981598c022a120aac33f023d050e542805d00ce292425d84b10dda29fc20083dd12b901ee0338a490912123c25f84b10586260443481a500f6047c47581431489007e0338a4904ce007a01cc06714920b341678a451d162a2a00fc067149200e40fc81851462019c52480391a06291400f81cd03ee082c1078a6514ee2a14021857102aa29fc1ee84a10d66069c0dd82e905d61d0453a415580ce33bc524403980ce292425e84b11516055401c820b041e198a01cc067007229220aac0671492056453b820b02aa34a45424155948a019c524815914ee082c6898a7f0926061425f84b102aa12ec25881850b1a10045188a7f07ba122409f88f282b306145188a45003e019c5248489097e12c418e814302b206440e681f7041e299454280430ae2152c3ac8a7f0eb60f4c22a4191830a28c40a18067149212246898a7f0926230c0ee81f514ca290c542418580ce29245ce806704ce29220bfc27d1d1904f62bc819c8277053c3f640d987ba0642033c06714ee122427f848f067a303a033c1970276299409e8a7902fe29c412981e3065a15fc0c286e30dbe1c3c38080d90552066c52082811512067413784a5095628c40a28066833b1234245855b1afd066e2bf822904c60ba41048327028a28c206cca7101b22904071868b1461036606a80d901c228c4540802b009e0824536418582fe29c40f18a7904a604f40cd819d030a154c543432d82fe0ca65388a850c162a320c2c48900521d9453f417f827a04ec532848d091605fc544858508a228c401081e9030a16a42a3854903421b8c38781450659061609d8a6502fe2a242288a3103d2008453c813d0d12066c371870f0652080c0c28e1a865304ec532817f15121144518802103d229e4344813d03361b8c19787170e1e1a54246848f150a1b0453f8569151617741948a748ad312242588569006e108c2218d6e8d8304ec532817f151211445188021027a07a453c868903361b943948a8707ba179454084cb1482010406b86f88d4b035c0354695827629940bf8a890b0a13f42e6c681043b16a42f0418585d208720bfc17f0b9a04ec532831d09f612ec25f84b10d4a080c58384ab14821134518815b03d20514460417f8b9a04ec53284fb097605fc2268b070d4905fe0bf86c10276299418e84bd09621a540c2857f0cc91a562e684fd097a1a5451881e912de174c4ad46c18276299410186a5950a17c4546421d828a0c9a0bfc5cd0276299427d84bb151a05fc2268b070be22a120bfc17f14fa08742e88110843b05fc53e8687127a12c466a8a8d0d3a02d20bfc5cd09fe13f425f837106c605fc10e837b1256))))) (q (q (q (ReplayFast.packedGroup 6 0x294164406181be0ca4164807300c231641d382e11cc2061c19d88650542210a030caa9055605b403083c501ba32741d0822f1662306473282fd1b5a0ccc4778385070224b217ec1671a9e2b1433c84b70de610443268e48845f05d4496828904ba30aa06ec38f071602d46d688ef0ba206cc65b8a3517f501ce36382c90ada0f540b680731662037430d816707420cc412e835c81bb0e2c1ce8a3304ce21ea039c0dd00e612141178caa81bb32741d08175066224b44998381128101ce1c580b5073a01cc06e42c9954a2aa46a940dd85620b240e1816d01ba2fec0d98932859b09140574061859a021c57c834b00be0182166c087118a051c57c42c990fa210c0e18d0681cf3b2c65840df81ce2a940b080df19aa14a425c84e102e2333c0be8033011e03bc23f82cd015e10e41648945022215b45198b38859316dc3aa40df81be039a12dcdff1446118c512422f8e2e118c1ab414588c6224206fc0df0e1a178c65b81450ba208ba0a2ca2b0ba627aa06fc0df02c2357406285931c9a04c421a40df86520b244a2870d04b632ac160814506e6286c2e68a15112227946a580df01ca1e0c62c8b3115f21c1c063802b015e0bf40b6437385820514234865f1105096e3868161059225140a2825b193a0dec26c425b8222174465b843d166205f409a807b17f60a1413d8c2b18b20e1c12d839d0e1e05b20a2ce7306e6316464e839d028a322a32fc87d0dae21d226cc9df06ee27621b9ca1d142e0dcc4f542c9928a1074069833d1a7204b464583a718e60b141648bbb197208347454329890232ac721872480c70ca4454806311390196430806510710d96059842a8653017c194434b911a0194421406180c225aa115c0651119051e40f806311e903760ba8c9d01ba02cc05a8c5881e3043c26a8da881cf127407884d901cd051647f8a170642283a073c365193a0e6c74d833319160e9c05a814701ce0ab4157836f18561b440a285d1196d05161d386691ab6175c5dd870f0b9e1292073c29b1b5a23c433585d11a96057c65b87810f0a1e1c388876906220d2c11580e7024605140bb8af9050a11445fd40e7903e0b0446c80e70c21051e45789351276250449f8141028e352c3c08ce51b523654312893709ce253a2e6c9e505462242170c92d054620ca078c49d09b236045c885631ad2356c6c083970cbe31cc2e6856d0d1a03c405282e111de1a860c381b311cd17366c083970c5a173226cc4d91d711736498893512660aec35044d9960a2a943a8866d072e18fc2968d691c3a18b42758e2f067a197c1a98c8b18e613645fd82eb0fee13b42e6472591221204512845f19551c5e4488485144211bc655447f911211fc65540e78ada36b470280e718b20d9464e839d016a174465b82670e1f322c5dd887b03d2114457c40e781ce03742f78cab0e172cc46dc8cb685f319ac249878105f1173e1228e2d196a0dbc75d422f8b9e279a0ebc1d7045d1c064ac82a310850dee1bd838114210676321819c81e703cc6dc4233897e08ca15ec021057909f631e827c8bcb008c2f243ed806e0fb2208c4f508211bce0798ae08123027c04845378c6a14da21cc51908711bb63398eb08dc701745b745d584fe100a05bc5d5016d152e1d683af0a951b866fb81ee8dbf279450a81b312d91b56223807e8da328744f5822b137d1b0631280b88d5f08bc18c469b8abe167234ac6610d5e1992346c64917f51a263bb85c3147519d658c873b1811198e27f817c8c6331c44f9416b89ce197208dc16b0192006a05bc0b7023518860e78bb080fb13a403e8e7c824b02c4092461f8e3e0cfa30ec63b0da917766db84808767140433f43a58af2199216fcc8b16ca066c16f8d1719710d7e097833109d60d7c32183511c2e198411b83b282670ccc1c983a5055e04ca2e4c899063115a62e48b908a97113403f44e58a9624e427288f71aca04ac4028db30de61bf404f85250096034a272c54b1272251450984e51409157613582b089cb1394514855d14321274513869d0dad152e24e8a270a96062c14a455d893a289c2ae82950ad224e46ed818d11ed15a62ae8295093a062c513455d900a152c41889388a971274513854b100a01d216cc2d91956324416a82d717863a2c5b3454b831223da272c70d12721274513866d0312062c47b82951b021a042b18d69067a144c6ad4327864e22f217cc37d0d19026602b84bb0a0e0be404c443188620e7a26fcaf9177607b465842dd869e1a120ccc19905ba093426f42dd89ca2ec2167c2cf18ce2e8c16e8c8085a7028c03e84e91a92127c64c419b85a60b0c0cd42d398e60b5c5a942cf859e2eb41698c968a7b00d4299cd250eda1a12288cadf049a2b52140cc2905022c52272c19904922e2226fcc23048e3142222cc13088a39ac62c44459b2209245c94345875a0ebc222807e84af18741a284df0492095c5bf44df971a09445ba43458c3a36c412c83448423084469444ab8a8e128633786310cfd0d961b28e53125a0dec4a044938a2230b222ac27b17a10ece255831886f3139446e43659ca624d219fc69d1bc50ce633d8cd4864b33bc192872e8637190c581831a85a316a468a41bb85a206ec5a0433782da1292196c63f19110ca6030890a83bb351423f416d865a0cdc24e82ab055a0ce441f816d10460cb4194833f1c0a) (ReplayFast.packedGroup 6 0xac2dd851f089e03dc1898cb103ce037c06180af18561114045808f00ce2cc465b82751ab6121456483d300d1037e28f80f7062632c40f3844f0b7609141328c2b00ce32dc6dc848516620f4c1f78275011a01a66518193076e118436e85091c46349c3a682310e62169c20c4067862617d465840259b3a0092013c26b01f20244057402580ce09ac57c8bbb0042009465580271962137c1ef854f00d203540768b31008201ac35a872319a2328c2b28d5b00db17cc65b4069804e0094655806704d62a945548ec901e60ffc01b85650812342c1e3877c804f00946558af917760084033826b154a2aa42ad8d5b003a318c0488cb7068a16b456c8c2b02c605bc5b280e5027e009c0768d371662112401f842d051a023450f80bb07a61afc35b8068804f147c07980af058200dc2748dfb07f900965dd806704d6147c07c8385090a120415480250b52356c2b1867f0cda177a012caf900420f4c1e28aa9154a06dc0368cb104d6037c2b18ac9197219fc65185011b6e023c057803316ca00946bb802681bf0f141358aa5155202442e580af15b2103c0038161019501b61358aa51552156c6ad801d196e2b64207816f160e2d945fd8b39027e010c70982ef00d9019e6ce817f1962019c05280df195607e63068c5882ff019c05280df18b2156c6558d5b0419037e06a8af918b203bc59880df196205fc2b28d5b069505fe5dd8af9008231640f28ca31d961be422285f507c9037e5dd8c590ab60fb42e58d5b194616bc65b8559185611145338e0280cf2be45528aa900ce037c0bf83ff075600dc3b2856508120f1c1e48ceb15b212aa06fcc591776156c0bf81f907a6156c65581e506ea165c06f8d5b015209e465183ab0d5a128466b427988ca1182106c5fb196d019e57c8c591776079428f8067196212141e9820d057a091422280c30b5e00cc5b28025129a32e2106c1e500421b9435c868f0bea1c2a033cbbb18b2156c03381f9848a0b22033c3ed1946156428f848507a6113c0f280210b7638041db84610dba1b942848e231a4e1ae43a6868f0e622cc420c8db9081632dc0338743185500f6030803d03f239d465a851f177608340a88cab0702147c5dd8151195600ac07a8e631856093c2a985a31bea328c014841706f60f4c17483b482a3073407a802b154a2aa41c38cb103d607546458bfb009a36140278151010a09e41f4830b0999083665a80f50a3e0d74655838f06ea0d74655802b01ea398c615824f07a60bf41068ca2871f32ac1bdc0f501e50d7601580f51cc630ac1278387196203ec1f78ca306ba0dea1c3c3f701f5098601580f714d907e665a8c59007a07e407b822e83f332d462c803d00c207e4130822e85fb105c230426187ee08420fcc38702ff32ac079c47105f900f603080f3006a05fc133803d022707340d4403d84da2be465a851f04c2044c07c83ff075600f426d8e5b1ba1044e65a826d1962099c01a8e63015e30ac04785a3166207e43158bfb050a044c6778ca283f312940fb81f917f509861c780d501f203b46558b31008209821c7c267006a02bc0478b310082121465580db04c105fe079803515f2018462c817f039a07cc3b18cb085c338b41b742618c320b84651802316ae17920bfcc59196a05fc108c601196107f665a8cb10c0231620bfccb5071e316401a8af90a3e0fb46518023042212141e9817f16621a3c3598d27049609820bfc51f15f212141fa83e707a60fb46518023006a36e465b817f17f607f475f417f808605fc37786b900da06340354211814a08441d3426184c230aa079caf9196a01845dd80f318b20f5c117802104aa07940c086e50d720f4c3478b310a3e03bc6dc85ef196d0f5e57c806101e601845dd8c5903ca32d412a8181071e1b74693851f07ae30ac1258b3101de12121ebcc5907ae02942f783e585fe32da1ebc38700c10e3e62c8cb5045f181c65540f3996a2eec11780f2854b17a4658422f849e30ac0498245154a2aa40ae40f397762be4010851f054a32ac07c8385030208bc37283ed0d7232c41c783d30bd232dc0798b3100821a921c7ccab070f147c242438597762be45528aa9039a137c0e981e917f6322c24084850afe196c11983c50ca61332117cca3195603e428f8af9090a0f4c1178cb1070e1be40208384870f32ac28f80d7070b2cc4079837b8bd232da117c19f0dca1ae4010837b0df20104021822e86f70dec5fd8b0701ae2cc21bdc043031a01b2152cbbb15f22aa422782a5194600dc1bd81cd09be074c0f484ef07e20f945fd8c8b1c9215fc11986530e250dee2278af90042060437286b908e20dec2af83818bfe32c21bdc03715f2356435683d309b601ac01f804100862cc45fd8b070886098a152cbbb0aa62be40108aa515520f6420b85e508c21ca40e684df03a607a43728bfb1916068c2bf82331c36071c180805b054a1dd21b9c56704d211621aec0f308a22cc45fd81d50a5e1b740cf41b784be354c0db434b8bea32da194c3d707690bf623282fc81f703ec24242fd88d6221a170c3df07b232c42778ca28593172c2d78444845f2cc45838bfa841f2be45dd84df03a6156c2368bfa841b08641f78cb101cf17fc65540df996e17ec65540dd81260572030c49d00c101ce106820f01cd018606f8061128a0c0a024c577009206e2030c0df00c2)) (q (ReplayFast.packedGroup 6 0x966c48dd28043195c3424005804e00f4002802106e609a42b38af905e232c401281cd03c206b45fd80071c2100960138005004200941b98af90826109c136823f194632c40fb80730a9a252c5fd87290ae20532010c03d004e00140128aa515522eec01081cd0e1e00fc57c845117f60754658855b172a1c641fc8653099a00ac07a804c807f2eec2d4805d03a6137c1078bfb0af22c1c67185e08043001401e8027004a008457c8069185611445fd8bbb04d603d401f8b311c3e32c42b8809117421b4a01fcbbb084e328c2ac802901ea09ac5528aa905ce0ac44a28161043208546d9897319620a741d08091072a1ca41bf86e51b8a068433e877480432eec002802500ce2fec01f8cab008600842098427194615641ec83b50e561aec072806a80d301b400240679776008401e80050b52009c0128585043a177c206803f174e071c0e5820303fe08e46588c8b01221ca43728ed304420b6c1628cb916ca08dc639403f80ce001601e8027004a32d40028cb100d22eec01a8267022601a45dd8267007e2e7457c403f80d22eec1338413007e2fec073808b1856104c2118ca301b20a1459880ed087a1bcc62e8dcf026a1dba01fc05d0b0a07dc0e38d13007e328c765894b00461cac35d806b01aa0ac2034c08b1856093c0348af908a22fec0ea845117f615c40458c2b049e168c3548b310096098c21e80e680d3104c15e86e50e52252c65185ff084632aa002c03d004e00940348bfb0af232d4209826d1776022c61585a3049e024c0e6870f03a62be404d8b31008a02343a386f7000a025c65140058052001204dc04b1c6e098413183f319bd024e1368bbb011630ac12785530af2024c598852f0dba06040cf8af91946086404bc3f30d35024e1368bbb012632ac04d8c8b012e2be410c8336812f008470086e50d72025a04dc217066d025e02180e51c11024e2bc8aa51552317421e86f300fe178429a8ced02f219da045c5b5009101a601e8579004e00945528aa9040628d40e3805b00b20f0429a85e1081a2e9c23b80ad056100f60128cb7007a022c013803d0dd201a2045c08b196102462a78413084a109c6558ca300520ca2034ccb700d232c401e8025011710942f98caa80d32eec034803d196e009c012841301262fec0458b39084a109c6558ca3012e2be410c8090812f156401481d300860f645d58e068127156c65b8413154a2aa458382030afe11b459883d3180201fc0498c2b051a023421284271956328c21680290ab20ed439086bd012e2be45ca8a531b0a04bc1e040978082036c05d40938afe080c2ad85af037a385470d834f056d024607a82b0811700f4036c025154a2aa403640059a3234440c783a90ab20e7c00281a3092203fc086813b16c901b642a82ec80d300f4135802680c30914170403d996e32d4013803d04da0a9201ecbbb0b9e32dc65a803d0549012612e8d1c807b00f41368026807b32d465b802700922be410c85a1154a2aa407a8069185600f45fd857300c22cc4354887b043617b465583f704c2021c329875e80c3012c1308060807b00f40304069954a2aa412e80dc80c317b465540499776154c65b8027004a0124615806117f62ce402181d30ae60f8c0dc406188262c1c59883590df607041dc40498aa6009c5528aa904ba01245fd81d31c02129436e8217034e322c705822d1662327404d83550d9d0126049802704ba009410184a50476386c0f48c8b060e0c0467a402780d232ac01381f91961009e0308069195631640458bbb009201b42d48069004a15e40138245088a342420f82ed0ce6178433f8447075a0d3a013c025004e012403680911856316404b8bfb039e104c5528aa9084e00ac651819f08c21b741e9852f166203ac1e88d5109d60b44173863f169d025e2bc84a881231d0c024406d81be01a6033804983fa0124030c213004d012665a8c59045e32d462c8027004a104c2118ca304222eec0148cb518b209542c6803d17f6073c1d8846108621b7426981a70bde32dc024806118550126227805d15462a9c0498097166209ec0228d0f009206d42ba83e10e5a1cfc17a82f3193a0c14639403d809e08241304027804e367401e4067884a0092013ccb5007a31640138d2b042101862d185510dce07042df403d95f2009401e8c59177607940108413084a109c6558ca30ab20f6423083b5048a111439586bb0d1e0d6c598403d98b232d411780250826316465a8bbb0aa6095457c802103ca0ec42f78cb70dca1ca436e8d270846328c1da83d3004e00f4598824b05fe30aa01ecbbb18b209540778d09087a132c615848317f6147c138897c804f02b4012c061007a0094033802706e62eea013caa9154a019c1358025005603d40578069196202540478165004e32ac03680f30552339c278406d80da32aa034c55b0121009e033826b004a00ac07a80af011e2cc404a8e631856147c5528aa9070e054401380fb090232c42a483d31b6e11445fd85710da6135c37840679b3a009403480a500ce32ac62c80df0e36022a06fccab041a3162034c02500ce32ac62c802b00d2030c0578445011e2cc4070846510a101a6012806719562eec62c8069011718346584069848a00ac5528aa901e60fac1fc808b039a078c645865300d1022e07983d31bea09e46514069809a1332033cbbb18b2) (q (ReplayFast.packedGroup 6 0x40201ac0270676042400881130b8200d40298272808b03ec086402981f62da45f98bb1184632a45948c9f190615cc2d28e0b008a02341d480290ab21bac31386ab0a621a8c16282350c2e03fc6358341057d04260088027067606042a582ab0552172c29b84c50efa1d9400885ad004e0aac07d81cd074220dc05a852117e62ec46548b291542327c6418d530a0e00a42ac816f0212061431341918c1217dc65741558bba04042808cc8822718b451b41018b9616b42ee40cf8eca109c01b8c3d015d015e11184c71ae6251a013c02702aa015c0718073020203bc30781c080af0554013801101c601cc089810101c606441ca843f1cde033c02b8d7301ce38820c8c2a301bb037442141818ac63b5a0aac02702aa038c07680fa81c7256434e8d6912b5037634e8844804f038c012802701ee0374020c5f70c1e315a013c0e3004a00ac01f8a2f0302009c0208a6b039e29520c0c3a701c7038c0aa410d821a0e820aac55d002105461a7876082931314043405d81420172013c03f004a28bc5498bd9170e0104013410197b230241438c5681bb31443108bf2807f03745ec8bc918a50096012803f17b1039e2e3868881c703d40d685f701f203d40d0406780ce19d2021c043170e2b7c0f68c5281c3081c1d340df83ae055454940db8c96192204dcaff094e072a035c47b00d6035c58c408b96520a146114073813621ba017c02f1ca900f6327865500790106329865b009a00f66828072804f07440e78c4c804b00fc0708b8680470604010c95b0d3a2562008c021015a00443428abb01b5004601080a7015a001401380110046022c15882030079008e0138005004202b4053801102420284209802508a202140c882b1034e05240e68203084601040a680e700460f744a5872b0d761a92012c005004e004401e8b070a960092042ce81128a34ba036cd0102e100f60e98cad0bd632ba008c005004202b409080a70156009c7168b910d0a0b845b480e30562073419d84c50c6a00f40a682230ae2068c2f885fd08462ed46138cb301ce178c62e83a9005211cc0a48083008a1b4c04680111a7e1bac3518d1703c6040463640538c66164c042403d804202b401380a705620cec34286350d0219c428084f709fa19bc5c880a10b36193c32a8d710852037c01a843b099a014c1d040358b26149a010c021004e09b401e820b006a01b41394035804e008413380351d92388467580db0d0900f6010803502a2009a010c0210352009c0da80f9090212140108005007a0aac10181db024205340e9c5f10bfa32ca01ec027036a03e401082b1013e074c01e41b58042009c00281a7834e068c5838203036a161454b8a35038e0e4c325805b0d2e14042d88dec83a728cc4a28e80807b00f42ee41a98b0a074a010c021004e06a415580a5000a1a1455d84c50c6a05c40f2cd3f1a79074e5c886810b62177a0dac5790bc6177c33485b319ce0db2010c027035205b40da8021027d06a60028027035203d40158ec91c420ac40578ceb0676086404780950346138c24085dd0cca146425e86410c7e3a620d4c0050242009c0d480ed01f20abc0d3808b01c603940c881490c0614845da8c2703a60a144ac41a99d92009c158833b0352088a0f1cb451676093c5b041db85560f140248e6306de103c60c833b053906860d08af083ab0e7409a816c83832fcc6118287195106e652f8d51044506de2378356836b06d44388be8836b06d40e98aed174906d656181d115d106b65fc8bb703a62bda0d4c6810ce219bc29341a38346180c3048cac834f069c65485eb194d069e2fb86031965068e65385fd194905e62068ba6826b04d40bc8c8503a22eca0d0cbb103a62fca032c42b00ca204a0c9c05504c5039e0738ca08303064c0c0414d829a32b20cfcca5176207b4578419383262c441418b1483270a3c1448bd083232b0c57a824f15ad063e0c28b97058e2cea0c2c2c505b62d320c0cb2717e20a1460f417982f204d20bfce21011e39bc6ea80ae81cb0394653417b995e30941468b2a82f3077c0ea8ba482a3099c0d4413f827e0612071c0e317ed05365d9824f184904fe09f81d503c22b0a0a4cb2d161a093c58a40898112373a09fcbb315e6074c5fa413b891205ea089c13b02262fe41418c288277307c64d828717e104d65fa8b6d03d62fa2089c29105162f42086c521016903ee07d8bf917a20a3458840fb81f606441438b2e81f730a41498b1481cf2ebc1278c2081cb308c1278bb081c72db41278bd081b7340c0b84027800a036c0138c530bfa3152013c005004e036c0718a93152a15e42b08abb0d0a18b4676854081c731540f785b50bfa314c2bc87ef0d0903860e98ade81bf11f4053848281b7009c00280df01b61a142b586810cde16c42bc849d0a81037e71686810b621b82036c56b00d9037606e81cf03b62eca06ecb6d03ce2fd206dc6050c1632b206cc51d053d02ee6698ae68137026c58a82711621026e13a8454812f087c2c28eb281271d4c18c4091896a1132042c34f1286199425a858a80e7021404384eb0ebd01b6052832a80d7038c2174069806a39543424067850209dc13a8b2e80bb14946b6404380862b0c0f98bb28087079c0f28af2807f05240f281cf159900f62808680804b15fc0124027800a009c62a85eb18ad009e30285f91965) (ReplayFast.packedGroup 6 0x38c1b1825d0745038e1ea838b0e3a38b411286ec81c30a84153886480d701ac43a40df96862daa06ec43f0b25036e2f3869081ab391c6638684817f02fc03ecce300f9033e34e8834805f3a2c017815281370f6c6a540998a7e150c2ef8344812f2404235858f1d1d023e6ce8068811b147451986631cd9022e3208d4281071a744fd40738d3a27d2035c69d10ed016e1b7844480af139c236403f854600fa027c0a7009d015606a81b68047123c011405385aa0612028c66f04f9013e36182d28087190466640418982026201fc2a7116900d60048c5880530ddc1be8932804f2ac448d40258e061642007c0af1a16023c25f8ae6800f001c00983c2800f0f0c0078007009602ea008c15f05f100160028009804a0044013800901da1572004c025004e002402a81ff055e00a40c18e6e8053009c1558009004a004402a8d2f039616241548d730325009e0048025004e0e9c0a183a2804f00240148035041200440138040806b00a4075802480530cec01280291cee0cd41138011007e010c3a88034808700940148e77007e0024008830d008635a433683990b5209f421f8e9c808700940148e77066a089c008803f006b0b440338034807f00440c08025001200a473b8227037e00fc05387511ad20c342d4871b0fe2014201fc029044e0044168803f0049000e2d48002807f03bc01a40258012009401f82010022010c2ae403f8012009402780431c4e38644838072804f013c1048205013609cc0fd85a90b0a025c1a78335001a020a012c043002200942ae80110012010c0128027007e10944018da509c61d942448e9b1cd90096021800900220cec6ce818100d609cc113862d0556009404680530322015a029c5a90b0a08742ec85de804f15fc2ad89071c361674003801300b635ec74d833309ce03ec16885c10b8605547244025804a0cb421985930842009c0aa4025898e121424185c1083611342c285df004a1d441c9805280af015c652407395fe34f2035c00904060382033c4250909010e008800900e6010c06e80f901ea02340458743047e019c03580e2811715fc2ad89071c36167402d8229066614dc3b240678322067a021c0730012010c06d8043002201cc00485a90b0a17840e3801300ce16a42c280250e7a1d42033c5a90ab6022a021c0110e8601cc11f80090b26009c03380e3019e010c70c8333074d033e2bf855b120e386c2ce80590666190c27380de811714642c28719019e08cc04540fb8afe1674273815081b7036c3bb40dd8b0a16a42ef83971469033e23c84e7011a0542045c719027a194c32d8d2280f716146998a3480e70abc713406b82f6015e0c885f11951014e009807a80a3250c1a78050804f16a42c2866906fe151a012c34f04e5008e0b185068013009401180110aba004401182ab004a002406780290ea20f540de80270d260e741cb8137022606046fe8d5b084a0aec03582231c5e014c220807300ae2de2039c39d016a14846418b5f167a05041bc406b80121c340128011004e008c1558751073a06046ad84250a56044c2d4852680af18240458bf2804b009c004802300221d441ce82ad0302029c6ad40238046002401f87eb074d008e0048011004e009401184251c5e18fc28d80110b52120427185db0e1a0e5c32e88b3069d008e00884250012009400880270b52008c2f0847d0b06015c273863501ee1d942004023804a009c00485db00220e9c01185631b01008e0048011004e16a401186591b01009600483d50022009c2d4855b0af2178421e80731c4e1c541fb870d072e037401283a7067a01ac54e40dd835e002c00682b90bb20d3c3224073804e00442d485790bc211e423b87190e360cec28940578c7e05aa010c10705710026013801105a20084004833b1b3a087a010c02101da009c00885a90042177c2c082d100120cec09b80539b3a088c01581b88043002400880270b52177c15582a90bc6160c2068425088d00260108009004e0044168805301de00fa029c0111c1e00fa010c05301fe008400480f7007d014e013866900a6029401040538042002401380111ab6109407e403f807e183c3048c5280a31df43118cd6807f31443058ca48063287c12d4021802208fc010402380ae0d8432e402181fe002401f80230022037403580210056109471084c50101008e00480ff01ba01ac01380110046008613280730041008e0a487571ab6109c07d4009801203b401380110b5200242ef85810bc60f2c62e80ff0562014c70b8023027e05b2011c0871cca139c01883fa8013004401385a900120ab42f185df07961dac1544009802203fc02980090562097c0ea8022801304d409f833d001209ac01580af084e109402840ff80220b4401340fb8d8e01460438d3d09ce01441fd408d875a0ebc36a400f801e362a013c0110e86009a022c9610d3a257a020c0410089015e31e854080a709a46f5404598ae17c462940418bf2182c65740299b3a0042013c0111b3a00a47138026806b010462885f9195100a601382af002209ac01a8029011e05fc20f84250e1a0f32014c011006a011421284270d32009c0e68028808b00441358035004e07340aa8699019e00a61ce8045005100d601382ab002200d419d817f00ae10940088595055605fc1a2811319b100d601382ab00220cec0c08035084a)))) (q (q (ReplayFast.packedGroup 6 0x34c020848501822e441cd806b04ba3664041807302720d0c51a85eb197901ce1cd8073010604e463a8c8d05d62ff204fc01100ae0aac03480e301f6014424e8009098a009402c86350c66014c0f28ea11a7e070c01d8041015a121406a867d013e009402084ed06a6222406d80cf96021b8c06781df159d03565c8809e80d309a403440d38c6600ec2a1854080a72d2c02982d705862cda060c05501e621d205ac6410749027e01286ca811b077429440598d0a19fc134866f03e9015e01283a6809709cc18d894f1b12015a01fc03d0376002c714403d85be066c02c403b8efa3762017c0e10e0100460128011093a0e9c1d0829b005e00ec05a803d02963a6c1cb8391126a24fc4a08833115e352c2e887810f0a33943b480ad127611a430889310b760c54078403d804a0e9c24e83a1007602d401782ab01b6004401e870d071a02b438e80fb04d6099c34286810c6a18cc7508d3f03ca070c06c803f0dbe18c43be84690082121416c403d906622bc499805f064606cc06f403b805e00941d382ab0742036c24e803b0a3a1c344a280ad0e3a058441b826b0d0a1a0431a86711d4234fc0f28c0f0386040c16e8041008603cc242865501d62c2201dc02f0022393c008802f0076052c1cb8e9b015a127447888b11a961e1c38f803d08e20634083403d822220ba01dc025074e0e8409380e8805f00941d382ab0742036c24e8011016600ec05a808d005e14743868ddb02561074069802d07060c5c43d8d65025a027c1358e37009600f4167402f893a1f0c49980d5036600bc5fd8bef16e60b54498408d894e071201dc0b309d600941d382ab0742027c09380a91b2e03ec01d80ef1b661c341b58d650256034c060808d04d638dc02582cf155a00f634081d9008213f4338803d0bbe2e7c2e885e908a638fa077c025074e049c05983a101d304241cd40b382960d7a008c02502e6043424e83a701b60e8414d8371002202b4093839b0b7203bc0c580b50ba202cc0b9818711e20b046a587850d8a1bfc3b482970c26078407440ef82e6062c6d6401182e6043401283a1074e04941b8829b093a145414a8487015a049c1cd85b9026a03bc05a88911106207c2e8850d02be352c3358011024613543c087850f0e1a9c44a8ce50ed20c442038177016203f43088875082a043c24b40ef89a206244098173031223c440d80ef1a9504d601283a7074204340b98127073616e424e88851135049e0a58302824b166474d839a82230a54268833e821b00941d3810984d62e42083ce23115904060b3836281ff02a473d40fd889e118c673835681df187c3c340e78222207206fcbef1c322bba06dc02502da0e9a06ccbef15a607a45b940cf97d6323c0f08aea81170c3c69c82e480b31de45ae403f910600fc43e404789ce022a020c64109ce39c201fc8651d7a21d201dc4eb005e09cc33082131ac500d618f82f6804b029419d8025128a027c054833d106e0104342826b0746016408880e30b8e19fc07d8051011e1274056803b008e0a8c01a8029007e124426e8dfd0e6a039a014c95f032e00a2023c87510fa037c0024041867a05846d986350cb219443198c0f1d4202ec06c8ec71d2a010201dc0e3004a251407d80510152027c05686850b8e170c135803b008e0cec4a280590cfe1a1404780fb067a20dc0b08db3181e3a843b2803f02620dd44a1877d01763b1c1e5855709ce138c0c688bb064e22dc45c82b318f100ee19d8025128a1a1413580590b8e19fc07180fb00a2023c19e883701521c34056803b007e011e26e8dfd0756039a01fc33b067a05846d9851d181e3a840f281310efa155432d857c807720ec06d884480532e141718c4a804b0cf4071803f06660cec24e80ad008e009424884dd0c6a37f425184a10f2600ec342402581fa033c4a088af122220cc4998931127e00a402f863b004a1d22067c0fd116203bc0c6882b1052033c36b40fd81fe20b2077c8a711560b044568a690a161a74268863b0531011e056849d066600fc19e80e3063a091402384dd0c6a37f425184a10d0a0eac01dcac90076039e1de85c319ae250c75340db8d3a1dd2023c047031623c406d81870cd6057c734851511f223f453488ed024e18ec15982fb0e0a1c2438384931c820c443c188fb080e2ee4092869081b7061c47f40478a2a0a5443c848701ce2244441889b103e21f443a815f0cd6048c26a863b01de164438287090e0e124c18884af0f062ee402380da81cf21e4268850911e2062441082c114d21a7421b403f867a038c1cb87510ad236045c8839d013e170c121833b093a18b407d86490202041c07f80fd007e24c415980e6807f38140c688a1007e21b207fc0ff114d041e415882d104604244134101872e0cf46c0833b0c92038c07d862d093a027c5c885c304861d441ce83710ad204044788107114a23ba083c18b1c0a0384350886a820319240838101102e21f2080c1010312203c4098109854221b2083c8190312220a073c5c712761f0c496846901ce0a8c62285d9090104062e388330f3e2244432815f024e039c36c85d91129037e43280df108503fe0c6893481df19ac159863b01de164207ec8a5126503ee69c8db5057101660e18a3300b205f40468659129103be3828711069903ae60181e11981037e0d982a101bd038e33981670f8e) (q (ReplayFast.packedGroup 6 0xfc0108121031200ec6c083d5072e2e4441b80fb0226158c2a2891b123216a448a854705660c840254043804e008409080a3093e009402b803d00ca018c6a380a700850196028803e80c7009c02b803d0042127c01285090146048408581150c8e33943a68e231202116c4d680bf1371015e364803a809f009c2de8020808726cc05c89ac807f009c010851f131a00fc38686b0807f009c4c687cf007b14b47178e1d172219b46b4862d0b522bea01dc0270fba202c3db4027804200f40c48027004a1a1c09084dd064a00ec74d8635024e06ac07d8775122d00ee010803d031a062409088250f2221240b086db106200ec425403d807e009c012803d0b32233a01ec021007e00f40b9851f004e009435881210682137474d804e807b00fc343889f007a00fc0b086db119a04843d38027004a20c44678cff0f0e1c7c46580210086234c28584670a46133c027c3250c6a03ec3ba4043807e009c01280431d4a2342021c027004a00fc0b086db119a04843d38831119e33fc6d98117023a1e1439b88c9016e23546f080a1017500fe0138ea3004900f644f81ab1021009e01f8027008600f4468403f807e010e059804e807f013c24881210666139c01e88cb0086042c15a811302e206741d38d01007d010e02b80210316204402783330922008409082b50086233c31288c90136191a01ec03d00af013c4a28027004213442848121123a019441284710a461d346728063128a00842688509066204bc2748ce902ae01e40858057122d0196027894500ca1e1c38f8121004213446f180a7123d01960278945004e24740d2849102420ad448d8d4b1229018e0c6889e809f049c027405780a21262027c02109a214240908065131e013c42584710a461d2c2cf8062809f019401389910d0e013c0d58918809f263c335802109a21424243850f0242015c527815f009e148c63b874b095a0344279874f02ee101c71d8994809f113c027406580ca1f4c01084d10a120484034884d08e2148c3a5859f0ece062c48d80e71b6501a634380210356246c0c488cf067a1b2a032c63b004e008426885090d0e048467f83770f0e372c188847108ca116c03281ab00d2029c4d740698042124405389a7123e06245dc88d30162028c03e4065824233fc3c383110f222144429884f19c602c45dc88251b660324063852510221b5c4244027824e009c0108509024224043a5859f00ca1d9c67f897680cb04844c780639a9625d2013c14b128a018c0108509024224043a58027122a0084284812112021d2c0318945004e062c42340278b3e00840908d4b004d018e01085090242240434381ab00c61d3467280210a3e048409383a706760cf419985d701f61ac43ba86cd0595018e010850902420a6c15784a5012e18542e885bb014e1a14360897880b318e401040578e660082028c33d0c4a049c0598533011500f60c48021893a008201dc6d71099008609087db004223644c5803b13320c8401e89bf07aa268c1598d691722360407d836f0b5225f41a7804b98ce161419d857b094900f601088d9131600ec4cc81210dae049c4d1403b8042012c491803d10ae04cc01d89be809700f442b80a30fb600f442b80bd072a00f40d58856807b008446c803d128a222a01ec98b1332008446c81271346048436b89bf0e1a222a010c1271316268c090833d0042046405980fb0a6608f44cc4021867a262c09083510b0e04a4010803c8077236453d83330076010e33f82730d0a029c338801c8077236474d803b134600944be8625131619ac09086f50f02339407889b1030e126a01dce9b056900d61d58ac90a6d0096012849d1375009601a803b1242376c46b80250d3d00d601d8921134200d42648294806b00d40c688d6806b00ec4908ce106e204ac090894506d63abc4cb89bd131233fc15987830f0a1c1c39b80431352012c25281b30069012e19d8ae480871f6401d892109920a5475789bd06d6359405b8cf7136900ee0c58295004b009449087d9031201d446b4025814e139404e80a30fb204844a28de5017625ec4cb89bd018a18744da40119db200445e58251170500461268259187d000e3718b010ee20652000c0a50002127428e8011004a015c15584c5128a02b46d9806901b620dc19780a904d618d4319811f0d0234fc75081e502061df40e180410086121402a8655019d0006008849d0012131401280e300a23a6c1cb80dd000601ac02c8d3f1b56032c02b82ab00d20794025862d0c6600ec29d8041048602b406084851b32020c06d83bf00c62b6c1a3800080c70d94031404b804a01cc025405980ae05c41358aba800701441cb80dd1d36038c00884c5093a009402b82ab00b201a4316863300da34fc6d581e5046e032c01d853b0082090c056848501a601545638065016a07c40018b9f01b6027c1df40b58c86009418c84b901b602d41df8b9f05260a345e9405580aa03cc0a2888c81a7127400880250c6618b401d8041015a121429d8643098a1a0427e84f70a0202a407f86af0126036c1d084b50caa01ec2238b9f11122b1c1df8065013f0a342f88c3080db009400880e300ae016431682ab00d21274004806d00a501ce321802504e61a14581867f1b12170c33780cd03e21722028c05704d6127400880ad004a131407180fb00a2027c02b832f0556) (ReplayFast.packedGroup 6 0x109420f80230cfe011468b80ab0142006c2e0803500de015c020801f003a0e84016817900ee0e6a016c49d005a1314023401f98d234fc00f84c50065011624e833d012500b616580bf005900e620f849d004e01fc0228bdb1b66013a006c02707120f543a88395014e013c3a880a7004e020c1ce839707aa03ec5c8866d0a36107c011800d106e012c02e801c801b0284035800d0071012e3a880a7072a0e240234045949601fc02e403394c20934552402d978632ac1268c36805700b40a7833b010e02040f2804d00660eea007c02b0a3a003c05089730d1601d2006c071001900fe0a3805f045500f66808171020a303a01bc4e718220222019c62f0c6e02bc1e78050804b17f42f880ba803b00945a5401394c2298c2834003802600cc07c80ed007a000405c839d0ea2030c224804b093a028c031809d055e367419980c30172027c0e2801d000600dc2738030803b007432b85aa806f0714001803108061d5c2ea84c100b2008a001c00302b232fc65e85f1197500ce025803d00260e746ce8001007e00dc258848d09f613f427f8cd506d202d40b880050202007c0198d0d049a02a45288a59145a28fc1a4817501ae20b201fc0011b3a13dc27c80b5007d00de01b800100ba19f40b78ad9007a0004019800b0612159419e8e31023d00de01e833b093a00f46e480010cae05c40528053006e1dfc6d9803d0096011432c8494808b00f4009804b000a000404f82ed014a367402a8067008a30dc1268bc2808b00141ce8751000201e41b3804500060ccc3144079898a23c2025c03d0026000407a82150056029405980531be5004e01e8d9d0002012c0b78013029e1d0c525807f088a2b64184855b00f20cec05940798002303407b86090331004e24e803d00260cec025816f1b3a00041d180050e86010c525807f088a2b6405c83090a0e156c3368c0d008a15540f981ed00f601e2009c49d009605bc01e8d9d000202340098837000a1d0c1b3800114962b6422280130116027c05c83090a0e156c2b185650cda0ccc19d8e311a7e07242aa89690d3a259a045c0011496022c000408d807a0cf4000804b006602446ce807f14960b3404a8bdb00960004005816f181e36740198091000a01fc5258ad90092025c25c8e890611010e05882530085013e00286c70091012e01e80011b920e8c6d9877f0ac602641998d690735010e0258abe807b00f4000809f0cfe060402c403d874e158c0008309009e05c428184ff0efe36cc02185630002026433e808d014a39fc73780b7007a024e0248004811b14ec027817102c6059428187430ac6000404c82af01ea03e407680a3093a023c0028449011a1c540188093049a30dc61885f11869024e5e18bbd0be22f02046c4e704fe00d4724404f80861d0c2b18001013219f4019816f011a199c02785ad15b20ce433d84bb015a007c126809301ea03e462383fd0062296a049c0a90182177452d404f809e0002021c67d0ac6000427c81710126199c18484c1098612cc3a180010a7600fc15780f501f20ff434a403f8a3213e427a8517007e200c5508043049a2a0a061c66901310306227803f0896015205fc0bf08ae11ac50440bf9402116c4fe40398072017205ec0e5017a094412c8b7a817b30cc1268bbe817730ec659824d178d02e62d683b3009f158c1844015809e0532005c01500160b3205bc02b0066054a030c061000102d60b88033012102ce0528d3c806b00d46fe40b18a222afa057c06f027502b60048aa480bb091402e4021848a1c9a007c245001d00060008020815309146aa405b848a016a052c2451c41027e12282a8813709141b7401d848a007204cc2451ab5025e12286fc812709143414091848a030a046c2451a05022e1228d5281070914158400d8156003203fc01f00fe09241238a5480ff2a4c1268a4c80fb091429e40798be22e3a02ec03302de25cc685400d801a017203bc00d012501d600680ba80e7003416e406f801a250a036c00d019901ae006807680d300346694065801a149a031c00d08090166006877c80af00341a74053801a33aa028c00d0a8d006e006801a80270cf4009404f809e2f141268c38809f09641288b7c8097092455e404991e20d9c023cd9b102a3944451404394b62974283403f9c8600fc22d845f112100fe721888f08e2289201eccd50122023201dc00d008e0d3a013c0ad00410096029818e803309bc12b8020802f003451e401380de003601283af075a01fc623800d16e20092006c025014a01fc28c800d075e122c00c80170026009c5ed8240804f00840068539004d00960008ec9004a1094295880b013100961d58dfd004a006455d8c0e804b009403f8519001a150c24583ad002e14fc29c803d007e177c6b9803a807f150c02483ad00fe009401e800d0a7e14e42ef8d73015a00840d884c5002100f6012878b0a5601fc00980170196338c275847500ce2e4201dc0ad02ba0084013c1b104ad00960068017000202ba010c021007a009c021803b10b2063446d856f004a1344284812b1aca1f7401f8121083a042c08a8119023601444dc864708ba33e2021c70d007b00ec02c802700861edc01e8924808700ec0138021031621643c8803c8077010c264804f1ad200ec3d38d811722044c2b185a919ba151a01dc0430992013c6b4866d0a36))) (q (ReplayFast.packedGroup 3 0x2840068505014e19bc339867109ee13f40398635098a1904607804902d204c46df8037073a020c0038065044600540428024800b003428280a70cde19cc33884f709fa1274013867d0b8a003c002805b084a109c0cc806d1c6201bc26283a702e2303c01e80490a420ccc0158169026200bc0218037007e00a2007c00d0cfa19bc0538671004e01b4041400d8d02029c24e800d004e107c007851d09f219fc00b801300121314024401389f22a3c0094017820234d41c582250e39003e05580a1083e009c01c800f003604040b38bdb0716364a007c02302c2005c034800f0c9a19ec607839d02b5006e013800d0b8a) (q (ReplayFast.packedGroup 2 0x3424e8e2d00060024001800f05da01840074003800201f40018d8f0002000c3428681157613f427b85010ce20084002801100e618d42628c0f0206002c01d80f9017a001c018400380060bb4002401380fa0002007c019001b001400140099c4e023a003c3cb188d00160028027093a006400880090d0a) (ReplayFast.packedGroup 0 0x3024e026c00040038026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21796 : (runProg 6 (evenMask 217) (s21796,get4 s21796 0) p21796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h87 h90 h94 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u124 (R u96 Z3303 96) 124) 126)
  have good : Claims4 f s21796 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4552,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R Z5620 u90 90),Z1021,Z1021⟩,⟨Z1887,Z7552,Z1887,Z1887⟩,(R u56 Z2853 56)⟩,⟨⟨Z188,Z4853,Z188,Z188⟩,⟨Z1158,Z6426,Z1158,Z1158⟩,⟨(R Z2099 u120 120),(R Z7732 u128 128),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u1 Z414 1),Z5193,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z6869,Z1388,Z1388⟩,(R u109 Z2325 109),Z3546⟩,⟨⟨(R Z774 u80 80),(R Z5431 u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,Z7421,Z1590,Z1590⟩,(R u113 Z2612 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5791,Z1038,Z1038⟩,⟨Z1981,(R Z7598 u94 94),Z1981,Z1981⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4923 u87 87),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u56 Z1208 56),(R Z6580 u94 94),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2203 u110 110),(R Z7778 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3318⟩,⟨⟨Z512,Z5216,Z512,Z512⟩,⟨Z1416,(R Z7127 u128 128),Z1416,Z1416⟩,(R u16 Z2455 16),Z3632⟩,⟨⟨Z907,Z5458,Z907,Z907⟩,⟨(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),Z7442,(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128)⟩,(R u49 Z2682 49),Z4048⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4791,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1093 u81 81),Z6118,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2038,Z7633,Z2038,Z2038⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z331,Z4945,Z331,Z331⟩,⟨(R Z1306 u81 81),Z6783,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u107 Z2235 107),(R Z7836 u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3388⟩,⟨⟨(R u16 Z577 16),Z5306,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1466,(R Z7201 u128 128),Z1466,Z1466⟩,(R u113 Z2515 113),Z3719⟩,⟨⟨Z982,(R (R Z5509 u87 87) u90 90),Z982,Z982⟩,⟨Z1782,Z7476,Z1782,Z1782⟩,(R u126 Z2768 126),Z4232⟩⟩,⟨⟨⟨Z159,(R Z4817 u87 87),Z159,Z159⟩,⟨(R u70 Z1127 70),(R Z6346 u128 128),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2060,Z7692,Z2060,Z2060⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z363,(R Z4968 u87 87),Z363,Z363⟩,⟨Z1324,Z6823,Z1324,Z1324⟩,(R u107 Z2273 107),Z3491⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5351 u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R Z7261 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2552 113),Z3813⟩,⟨⟨Z999,(R Z5541 u87 87),Z999,Z999⟩,⟨Z1862,Z7512,Z1862,Z1862⟩,(R (R Z2836 u87 87) u120 120),(R Z4376 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5633 u90 90),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z7569 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2857 56)⟩,⟨⟨Z193,Z4869,Z193,Z193⟩,⟨Z1162,Z6438,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7739 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3232⟩,⟨⟨(R u65 Z449 65),Z5197,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z6873 u128 128),Z1394,Z1394⟩,(R u45 Z2330 45),Z3578⟩,⟨⟨(R u16 Z784 16),(R Z5437 u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1594 u32 32),Z7428,(R Z1594 u32 32),(R Z1594 u32 32)⟩,(R u113 Z2617 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4771 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z5827,Z1042,Z1042⟩,⟨(R Z1990 u110 110),(R Z7602 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2971 u62 62)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4928,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1222 u32 32),(R (R Z6600 u94 94) u128 128),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2213 43),(R Z7784 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3322⟩,⟨⟨(R u107 Z542 107),(R Z5224 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z7139 u94 94),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3639⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z5475,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7450,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2708 113),(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4800 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1097,Z6298,Z1097,Z1097⟩,⟨Z2046,Z7640,Z2046,Z2046⟩,(R u107 Z3042 107)⟩,⟨⟨Z344,(R Z4952 u87 87),Z344,Z344⟩,⟨Z1311,Z6794,Z1311,Z1311⟩,(R u107 Z2239 107),Z3432⟩,⟨⟨Z589,Z5316,Z589,Z589⟩,⟨Z1477,Z7235,Z1477,Z1477⟩,Z2522,Z3756⟩,⟨⟨(R Z986 u81 81),(R (R Z5514 u87 87) u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u107 Z1819 107),Z7484,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 Z2780 126),(R Z4260 u87 87)⟩⟩,⟨⟨⟨Z163,(R Z4826 u90 90),Z163,Z163⟩,⟨Z1134,Z6364,Z1134,Z1134⟩,⟨(R u56 Z2065 56),(R Z7697 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3105⟩,⟨⟨(R Z376 u6 6),(R Z4978 u87 87),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1360,(R Z6839 u94 94),Z1360,Z1360⟩,(R u107 Z2277 107),Z3498⟩,⟨⟨(R u109 Z657 109),Z5372,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1540 u14 14) u32 32),Z7398,(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,(R u113 Z2556 113),Z3829⟩,⟨⟨Z1003,(R Z5572 u87 87),Z1003,Z1003⟩,⟨Z1870,(R Z7522 u94 94),Z1870,Z1870⟩,(R u56 Z2841 56),(R Z4420 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4736,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,Z5658,Z1030,Z1030⟩,⟨Z1939,Z7576,Z1939,Z1939⟩,(R u56 Z2864 56)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4878,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1166,Z6456,Z1166,Z1166⟩,⟨Z2155,(R Z7758 u128 128),Z2155,Z2155⟩,Z3237⟩,⟨⟨(R Z480 u14 14),Z5203,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1400,(R Z7086 u94 94),Z1400,Z1400⟩,(R u45 (R u43 Z2393 43) 45),Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5445,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1604 96),Z7432,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2652 u60 60),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5978,Z1065,Z1065⟩,⟨Z2018,Z7618,Z2018,Z2018⟩,(R u126 Z2978 126)⟩,⟨⟨Z300,Z4936,Z300,Z300⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6700 u128 128),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2226 107),(R (R Z7790 u94 94) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3339⟩,⟨⟨(R u107 Z551 107),(R Z5242 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1445 96),(R (R Z7144 u94 94) u128 128),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u49 Z2505 49),Z3672⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5483,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1731,(R Z7455 u94 94),Z1731,Z1731⟩,(R u113 Z2718 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4805,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,Z6306,Z1104,Z1104⟩,⟨Z2051,(R Z7654 u94 94),Z2051,Z2051⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z351 u87 87),Z4957,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1315,Z6801,Z1315,Z1315⟩,(R u43 Z2243 43),Z3439⟩,⟨⟨Z611,(R (R Z5327 u87 87) u90 90),Z611,Z611⟩,⟨Z1504,Z7242,Z1504,Z1504⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨Z991,(R Z5521 u87 87),Z991,Z991⟩,⟨Z1833,(R Z7492 u94 94),Z1833,Z1833⟩,(R u56 Z2796 56),Z4324⟩⟩,⟨⟨⟨Z175,(R Z4831 u90 90),Z175,Z175⟩,⟨Z1149,Z6402,Z1149,Z1149⟩,⟨(R u56 Z2069 56),(R Z7703 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z386,Z5007,Z386,Z386⟩,⟨Z1369,(R Z6850 u94 94),Z1369,Z1369⟩,(R u45 Z2309 45),Z3506⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z5411,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1572,Z7406,Z1572,Z1572⟩,(R u49 Z2579 49),Z3847⟩,⟨⟨Z1007,(R Z5591 u90 90),Z1007,Z1007⟩,⟨Z1877,(R Z7531 u94 94),Z1877,Z1877⟩,(R u56 Z2845 56),(R Z4448 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4740,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z5726,Z1034,Z1034⟩,⟨(R Z1967 u6 6),Z7584,(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u49 Z2898 49)⟩,⟨⟨(R u65 Z233 65),Z4893,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R Z6532 u128 128),Z1174,Z1174⟩,⟨Z2178,(R Z7772 u94 94),Z2178,Z2178⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z496 78),Z5210,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R Z7109 u94 94),Z1410,Z1410⟩,(R u109 (R u107 Z2419 107) 109),Z3606⟩,⟨⟨Z894,Z5449,Z894,Z894⟩,⟨Z1617,Z7436,Z1617,Z1617⟩,(R u124 Z2669 124),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4785 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z6006,Z1077,Z1077⟩,⟨Z2026,Z7623,Z2026,Z2026⟩,Z2999⟩,⟨⟨Z320,Z4940,Z320,Z320⟩,⟨(R (R Z1301 u81 81) u90 90),Z6758,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z7796 u94 94) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩,⟨⟨(R u107 Z558 107),Z5286,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1456 96),Z7192,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2509 113),Z3707⟩,⟨⟨Z959,Z5493,Z959,Z959⟩,⟨Z1756,(R Z7459 u94 94),Z1756,Z1756⟩,(R u113 Z2726 113),(R Z4204 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4812,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1113,Z6318,Z1113,Z1113⟩,⟨Z2056,(R (R Z7659 u94 94) u128 128),Z2056,Z2056⟩,(R u124 Z3094 124)⟩,⟨⟨Z359,Z4961,Z359,Z359⟩,⟨Z1320,Z6811,Z1320,Z1320⟩,(R u43 Z2249 43),Z3464⟩,⟨⟨Z615,(R Z5335 u87 87),Z615,Z615⟩,⟨Z1509,Z7254,Z1509,Z1509⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨Z995,(R Z5527 u87 87),Z995,Z995⟩,⟨Z1850,(R Z7503 u94 94),Z1850,Z1850⟩,Z2827,Z4348⟩⟩,⟨⟨⟨Z182,Z4838,Z182,Z182⟩,⟨Z1153,(R Z6414 u94 94),Z1153,Z1153⟩,⟨Z2082,Z7712,Z2082,Z2082⟩,(R u109 Z3147 109)⟩,⟨⟨(R u70 Z395 70),Z5031,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1382,(R (R Z6855 u94 94) u128 128),Z1382,Z1382⟩,(R u109 Z2321 109),Z3524⟩,⟨⟨Z764,(R Z5423 u87 87),Z764,Z764⟩,⟨Z1586,(R Z7414 u94 94),Z1586,Z1586⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨Z1017,(R Z5603 u90 90),Z1017,Z1017⟩,⟨Z1883,(R Z7536 u94 94),Z1883,Z1883⟩,(R u56 Z2849 56),Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1022,(R Z5624 u90 90),Z1022,Z1022⟩,⟨Z1888,(R Z7556 u128 128),Z1888,Z1888⟩,(R u56 Z2854 56)⟩,⟨⟨Z189,Z4854,Z189,Z189⟩,⟨Z1159,Z6428,Z1159,Z1159⟩,⟨(R Z2100 u120 120),(R Z7735 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z434 65),(R Z5194 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6870,Z1389,Z1389⟩,(R u109 Z2326 109),Z3572⟩,⟨⟨(R Z775 u80 80),(R Z5432 u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1591,(R Z7422 u128 128),Z1591,Z1591⟩,(R u113 Z2613 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4768,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,Z5797,Z1039,Z1039⟩,⟨(R u70 Z1982 70),(R Z7599 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2942⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4924 u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u56 Z1211 56),(R (R Z6597 u94 94) u128 128),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2204 u110 110),(R (R Z7781 u94 94) u128 128),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3319⟩,⟨⟨(R u43 Z519 43),Z5217,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,Z7131,Z1421,Z1421⟩,Z2456,Z3633⟩,⟨⟨Z908,Z5459,Z908,Z908⟩,⟨(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),(R Z7443 u128 128),(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128)⟩,(R u49 Z2688 49),Z4056⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1094 u81 81) u87 87),Z6160,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2041,(R Z7634 u94 94),Z2041,Z2041⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z333,Z4946,Z333,Z333⟩,⟨Z1308,(R Z6784 u94 94),Z1308,Z1308⟩,⟨(R u107 Z2236 107),(R Z7842 u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3393⟩,⟨⟨Z579,(R Z5313 u87 87),Z579,Z579⟩,⟨Z1467,Z7203,Z1467,Z1467⟩,(R u113 Z2516 113),Z3722⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5510 u87 87) u90 90),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),(R Z7478 u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2769 126),Z4236⟩⟩,⟨⟨⟨Z160,(R Z4820 u87 87),Z160,Z160⟩,⟨Z1128,(R Z6348 u128 128),Z1128,Z1128⟩,⟨(R u56 Z2061 56),Z7694,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u16 Z370 16),(R Z4970 u87 87),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1325,Z6824,Z1325,Z1325⟩,(R u124 (R u107 Z2274 107) 124),Z3493⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5358,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R Z7263 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2553 113),Z3817⟩,⟨⟨Z1000,(R Z5554 u87 87),Z1000,Z1000⟩,⟨Z1863,Z7514,Z1863,Z1863⟩,(R (R Z2837 u87 87) u120 120),(R Z4380 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R Z5637 u90 90),Z1026,Z1026⟩,⟨(R u45 Z1899 45),Z7572,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2858 56)⟩,⟨⟨Z194,Z4870,Z194,Z194⟩,⟨Z1163,Z6442,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7740 u94 94) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3234⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨Z1395,Z7050,Z1395,Z1395⟩,(R u45 Z2331 45),Z3579⟩,⟨⟨(R u16 Z786 16),(R Z5438 u90 90),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u96 Z1599 96),Z7429,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2626,Z3889⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4772,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1044,Z5846,Z1044,Z1044⟩,⟨Z2002,(R (R Z7604 u94 94) u128 128),Z2002,Z2002⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4929,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u96 Z1238 96),Z6664,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u43 Z2222 43),(R (R Z7786 u94 94) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3324⟩,⟨⟨(R u107 Z545 107),(R Z5228 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1437 u60 60),(R Z7140 u94 94),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R (R Z2486 u80 80) u128 128),Z3641⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5476,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7451,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2712 113),(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4801,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z6300,Z1099,Z1099⟩,⟨Z2047,Z7641,Z2047,Z2047⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z347 u87 87),(R Z4953 u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1312,Z6796,Z1312,Z1312⟩,(R u107 Z2240 107),Z3433⟩,⟨⟨Z593,Z5321,Z593,Z593⟩,⟨Z1490,Z7238,Z1490,Z1490⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5515 u87 87) u90 90),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R Z7485 u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2783 u120 120),Z4296⟩⟩,⟨⟨⟨Z164,(R Z4827 u90 90),Z164,Z164⟩,⟨(R u70 Z1137 70),(R Z6366 u94 94),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u56 Z2066 56),(R Z7699 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u70 Z380 70),(R Z4979 u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1362,Z6842,Z1362,Z1362⟩,(R u124 (R u107 Z2278 107) 124),Z3500⟩,⟨⟨(R u109 Z659 109),Z5385,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1541 u32 32) u62 62),Z7399,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,(R u113 Z2557 113),Z3830⟩,⟨⟨Z1004,(R Z5580 u87 87),Z1004,Z1004⟩,⟨Z1873,Z7525,Z1873,Z1873⟩,(R u56 Z2842 56),(R Z4428 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4737 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z5681,Z1031,Z1031⟩,⟨Z1943,(R Z7577 u128 128),Z1943,Z1943⟩,(R u56 Z2865 56)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4883,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,(R Z6458 u94 94),Z1167,Z1167⟩,⟨Z2175,(R Z7762 u128 128),Z2175,Z2175⟩,Z3255⟩,⟨⟨(R Z484 u14 14),Z5207,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1407,Z7092,Z1407,Z1407⟩,(R u45 (R u43 Z2394 43) 45),Z3598⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5446,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1605 96),(R Z7433 u128 128),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u124 Z2662 124),(R Z3996 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4779,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1067,Z5984,Z1067,Z1067⟩,⟨Z2020,Z7619,Z2020,Z2020⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z308,Z4937,Z308,Z308⟩,⟨Z1255,(R Z6708 u128 128),Z1255,Z1255⟩,⟨(R u107 Z2227 107),(R Z7791 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3351⟩,⟨⟨(R u107 Z554 107),Z5253,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 (R u96 Z1446 96) 124),Z7149,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,(R u113 Z2506 113),Z3680⟩,⟨⟨Z941,Z5487,Z941,Z941⟩,⟨Z1742,(R Z7456 u94 94),Z1742,Z1742⟩,(R u113 Z2719 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4806,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1106,Z6312,Z1106,Z1106⟩,⟨(R u56 Z2052 56),(R Z7655 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z352 u87 87),Z4958,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1316,(R Z6805 u128 128),Z1316,Z1316⟩,(R u43 Z2244 43),Z3460⟩,⟨⟨(R Z612 u80 80),(R Z5328 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1505,(R Z7247 u128 128),Z1505,Z1505⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨Z992,(R Z5524 u87 87),Z992,Z992⟩,⟨Z1837,Z7495,Z1837,Z1837⟩,(R u56 Z2797 56),Z4328⟩⟩,⟨⟨⟨Z176,(R Z4832 u90 90),Z176,Z176⟩,⟨Z1150,Z6404,Z1150,Z1150⟩,⟨Z2076,(R (R Z7704 u94 94) u128 128),Z2076,Z2076⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z389,Z5023,Z389,Z389⟩,⟨Z1374,(R Z6851 u94 94),Z1374,Z1374⟩,(R u45 Z2312 45),Z3517⟩,⟨⟨Z724,(R (R Z5418 u87 87) u90 90),Z724,Z724⟩,⟨Z1583,(R Z7410 u128 128),Z1583,Z1583⟩,(R u49 Z2588 49),Z3854⟩,⟨⟨Z1008,(R Z5593 u90 90),Z1008,Z1008⟩,⟨Z1879,(R Z7533 u94 94),Z1879,Z1879⟩,(R u56 Z2846 56),(R Z4452 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4743,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1035,Z5727,Z1035,Z1035⟩,⟨Z1972,Z7585,Z1972,Z1972⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z239 65),Z4897,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z6534 u94 94),Z1201,Z1201⟩,⟨Z2179,(R Z7773 u94 94),Z2179,Z2179⟩,(R Z3262 u128 128)⟩,⟨⟨(R u78 Z498 78),Z5211,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1411,Z7115,Z1411,Z1411⟩,(R u109 (R u107 Z2420 107) 109),Z3608⟩,⟨⟨Z904,Z5453,Z904,Z904⟩,⟨(R Z1624 u87 87),Z7438,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u124 Z2674 124),Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4786 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z6007,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2029,Z7627,Z2029,Z2029⟩,(R u43 Z3018 43)⟩,⟨⟨Z323,Z4941,Z323,Z323⟩,⟨(R (R Z1302 u81 81) u90 90),Z6779,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2232 107),Z7803,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3359⟩,⟨⟨Z559,Z5287,Z559,Z559⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z7193 u94 94),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨Z960,Z5494,Z960,Z960⟩,⟨Z1768,(R (R Z7460 u94 94) u128 128),Z1768,Z1768⟩,Z2734,Z4208⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4813 u87 87) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z6326,Z1122,Z1122⟩,⟨(R u56 Z2057 56),Z7683,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u124 Z3098 124)⟩,⟨⟨Z360,Z4965,Z360,Z360⟩,⟨Z1321,Z6812,Z1321,Z1321⟩,(R u107 Z2270 107),Z3465⟩,⟨⟨(R Z616 u80 80),(R Z5339 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1510,Z7255,Z1510,Z1510⟩,(R u113 Z2549 113),Z3797⟩,⟨⟨Z996,(R Z5531 u87 87),Z996,Z996⟩,⟨Z1851,Z7507,Z1851,Z1851⟩,Z2830,Z4352⟩⟩,⟨⟨⟨Z184,Z4843,Z184,Z184⟩,⟨Z1154,(R Z6416 u94 94),Z1154,Z1154⟩,⟨Z2093,(R Z7722 u128 128),Z2093,Z2093⟩,(R u109 Z3150 109)⟩,⟨⟨Z398,Z5037,Z398,Z398⟩,⟨Z1383,Z6857,Z1383,Z1383⟩,(R u109 Z2322 109),Z3525⟩,⟨⟨Z767,(R Z5425 u87 87),Z767,Z767⟩,⟨Z1587,Z7417,Z1587,Z1587⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨Z1018,(R Z5607 u90 90),Z1018,Z1018⟩,⟨Z1884,(R (R Z7538 u94 94) u128 128),Z1884,Z1884⟩,(R u56 Z2850 56),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4628,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5626 u90 90),Z1023,Z1023⟩,⟨Z1889,(R Z7560 u128 128),Z1889,Z1889⟩,(R u56 Z2855 56)⟩,⟨⟨Z190,Z4858,Z190,Z190⟩,⟨Z1160,Z6430,Z1160,Z1160⟩,⟨(R Z2101 u120 120),(R Z7736 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z5195 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6871,Z1390,Z1390⟩,(R u109 Z2327 109),Z3574⟩,⟨⟨Z776,(R Z5435 u90 90),Z776,Z776⟩,⟨Z1592,Z7423,Z1592,Z1592⟩,(R u113 Z2614 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,Z5818,Z1040,Z1040⟩,⟨(R u70 Z1985 70),(R Z7600 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2946⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4925,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u56 Z1214 56),(R (R Z6598 u94 94) u128 128),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2206 u110 110),(R Z7782 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3320⟩,⟨⟨(R u43 Z522 43),Z5221,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1427,Z7134,Z1427,Z1427⟩,(R (R Z2483 u80 80) u110 110),Z3635⟩,⟨⟨Z921,Z5463,Z921,Z921⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R Z7444 u94 94),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,(R u49 Z2694 49),Z4060⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4798,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z6182,Z1095,Z1095⟩,⟨Z2043,Z7637,Z2043,Z2043⟩,(R u107 Z3037 107)⟩,⟨⟨Z335,Z4947,Z335,Z335⟩,⟨Z1309,Z6787,Z1309,Z1309⟩,(R u107 Z2237 107),Z3395⟩,⟨⟨(R u16 Z582 16),(R Z5314 u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1468,(R Z7218 u94 94),Z1468,Z1468⟩,(R u113 Z2518 113),Z3733⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5512 u87 87) u90 90),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u107 Z1815 107),Z7479,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2777 126),Z4252⟩⟩,⟨⟨⟨Z161,(R Z4821 u87 87),Z161,Z161⟩,⟨(R u70 Z1131 70),Z6350,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u56 Z2063 56),Z7695,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u16 Z371 16),(R Z4973 u87 87),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1326,Z6829,Z1326,Z1326⟩,(R u107 Z2275 107),Z3495⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5362,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R (R Z7264 u94 94) u128 128),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2554 113),Z3818⟩,⟨⟨Z1001,(R Z5561 u87 87),Z1001,Z1001⟩,⟨Z1866,Z7519,Z1866,Z1866⟩,(R (R Z2838 u87 87) u120 120),(R Z4400 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z5642 u90 90),Z1027,Z1027⟩,⟨(R u109 Z1918 109),Z7573,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2859 56)⟩,⟨⟨(R u1 Z206 1),Z4871,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,(R Z6446 u128 128),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3235⟩,⟨⟨Z469,Z5200,Z469,Z469⟩,⟨Z1397,(R Z7073 u94 94),Z1397,Z1397⟩,(R u45 Z2334 45),Z3582⟩,⟨⟨(R u16 Z795 16),(R Z5442 u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u96 Z1601 96),Z7430,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2628,Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z5970,Z1063,Z1063⟩,⟨Z2006,Z7608,Z2006,Z2006⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4931,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u96 Z1241 96),(R Z6670 u128 128),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u43 Z2224 43),(R Z7787 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3328⟩,⟨⟨(R u107 Z547 107),(R Z5230 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z7141 u94 94),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,(R u49 Z2491 49),Z3652⟩,⟨⟨(R Z932 u81 81),Z5480,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7452 u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2713 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4802,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,Z6302,Z1100,Z1100⟩,⟨Z2048,(R Z7643 u94 94),Z2048,Z2048⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z349 u87 87),Z4954,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1313,(R Z6797 u94 94),Z1313,Z1313⟩,(R u107 Z2241 107),Z3434⟩,⟨⟨Z599,Z5322,Z599,Z599⟩,⟨Z1492,(R Z7239 u94 94),Z1492,Z1492⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨Z989,(R (R Z5516 u87 87) u90 90),Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z7488 u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2787,Z4312⟩⟩,⟨⟨⟨Z165,(R Z4829 u90 90),Z165,Z165⟩,⟨(R u70 Z1140 70),(R Z6368 u94 94),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2067,(R Z7701 u94 94),Z2067,Z2067⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u70 Z382 70),(R Z4986 u90 90),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1365,Z6846,Z1365,Z1365⟩,(R u45 Z2299 45),Z3501⟩,⟨⟨(R u109 Z660 109),Z5392,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1543 u14 14) u32 32) u62 62),(R Z7402 u94 94),(R (R (R Z1543 u14 14) u32 32) u62 62),(R (R (R Z1543 u14 14) u32 32) u62 62)⟩,(R u113 Z2558 113),Z3842⟩,⟨⟨Z1005,(R Z5587 u90 90),Z1005,Z1005⟩,⟨Z1875,Z7528,Z1875,Z1875⟩,(R u56 Z2843 56),(R Z4436 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4738 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z5682,Z1032,Z1032⟩,⟨Z1949,Z7578,Z1949,Z1949⟩,(R u56 Z2866 56)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4884,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1172,(R Z6460 u94 94),Z1172,Z1172⟩,⟨Z2176,(R Z7765 u128 128),Z2176,Z2176⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z486 78),(R Z5208 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,(R Z7098 u94 94),Z1408,Z1408⟩,(R u45 (R u43 Z2395 43) 45),Z3601⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z7434,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u124 Z2663 124),(R Z4000 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4783,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1068,Z5992,Z1068,Z1068⟩,⟨Z2021,Z7620,Z2021,Z2021⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z309,(R Z4938 u87 87),Z309,Z309⟩,⟨Z1292,(R Z6739 u94 94),Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R (R Z7793 u94 94) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3352⟩,⟨⟨(R u107 Z556 107),Z5263,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1448 124),Z7160,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2507 113),Z3683⟩,⟨⟨Z957,Z5488,Z957,Z957⟩,⟨Z1754,(R Z7457 u94 94),Z1754,Z1754⟩,(R u113 Z2720 113),Z4192⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4807,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,(R Z6314 u94 94),Z1108,Z1108⟩,⟨Z2054,(R Z7656 u94 94),Z2054,Z2054⟩,(R u124 Z3092 124)⟩,⟨⟨Z353,Z4959,Z353,Z353⟩,⟨Z1318,Z6806,Z1318,Z1318⟩,(R u43 Z2246 43),Z3462⟩,⟨⟨(R Z613 u80 80),(R Z5329 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1506,(R Z7248 u94 94),Z1506,Z1506⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨Z993,(R Z5525 u87 87),Z993,Z993⟩,⟨Z1840,(R Z7500 u128 128),Z1840,Z1840⟩,Z2807,Z4340⟩⟩,⟨⟨⟨Z178,(R Z4833 u90 90),Z178,Z178⟩,⟨Z1151,Z6406,Z1151,Z1151⟩,⟨Z2077,Z7706,Z2077,Z2077⟩,(R u109 Z3143 109)⟩,⟨⟨(R u70 Z391 70),Z5024,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1377,(R Z6852 u94 94),Z1377,Z1377⟩,(R u109 Z2319 109),Z3519⟩,⟨⟨(R u16 Z732 16),(R Z5419 u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1584,Z7411,Z1584,Z1584⟩,(R u49 Z2590 49),Z3861⟩,⟨⟨Z1009,(R Z5597 u90 90),Z1009,Z1009⟩,⟨Z1880,(R Z7534 u94 94),Z1880,Z1880⟩,(R u56 Z2847 56),(R Z4468 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4745,Z35,Z35⟩,⟨Z1036,Z5746,Z1036,Z1036⟩,⟨Z1975,Z7594,Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4921,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u56 Z1205 56),Z6552,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2201,(R (R Z7775 u94 94) u128 128),Z2201,Z2201⟩,(R u56 Z3272 56)⟩,⟨⟨(R u78 Z503 78),Z5213,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,Z7118,Z1413,Z1413⟩,(R u109 (R u107 Z2421 107) 109),Z3613⟩,⟨⟨Z905,Z5456,Z905,Z905⟩,⟨(R u96 Z1656 96),Z7440,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2677 u120 120),Z4028⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z6008,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2032,Z7628,Z2032,Z2032⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z328,Z4943,Z328,Z328⟩,⟨(R (R Z1304 u81 81) u90 90),Z6780,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2233 107),Z7805,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨Z565,Z5297,Z565,Z565⟩,⟨(R u124 (R u96 Z1458 96) 124),Z7196,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,(R u113 Z2512 113),Z3715⟩,⟨⟨Z962,Z5498,Z962,Z962⟩,⟨Z1780,Z7474,Z1780,Z1780⟩,(R u56 Z2750 56),Z4212⟩⟩,⟨⟨⟨Z141,(R Z4814 u87 87),Z141,Z141⟩,⟨(R u70 Z1124 70),Z6328,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2058,(R Z7688 u94 94),Z2058,Z2058⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u16 Z361 16),(R (R Z4966 u87 87) u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1322,Z6819,Z1322,Z1322⟩,(R u124 (R u107 Z2271 107) 124),Z3488⟩,⟨⟨(R Z617 u80 80),(R Z5343 u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1513 u94 94),(R Z7256 u128 128),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2550 113),Z3799⟩,⟨⟨Z997,(R Z5536 u87 87),Z997,Z997⟩,⟨Z1853,Z7509,Z1853,Z1853⟩,(R Z2834 u120 120),Z4368⟩⟩,⟨⟨⟨Z185,Z4844,Z185,Z185⟩,⟨Z1155,Z6418,Z1155,Z1155⟩,⟨(R Z2096 u120 120),(R Z7726 u128 128),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z404 u80 80),Z5042,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1385,Z6863,Z1385,Z1385⟩,(R u109 Z2323 109),Z3536⟩,⟨⟨(R Z772 u80 80),(R Z5426 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,Z7418,Z1588,Z1588⟩,(R u113 Z2604 113),Z3880⟩,⟨⟨Z1019,(R Z5618 u90 90),Z1019,Z1019⟩,⟨Z1885,Z7540,Z1885,Z1885⟩,(R u56 Z2851 56),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R Z5632 u90 90),Z1024,Z1024⟩,⟨Z1890,Z7567,Z1890,Z1890⟩,(R u56 Z2856 56)⟩,⟨⟨Z192,Z4868,Z192,Z192⟩,⟨Z1161,Z6434,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7738 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3211⟩,⟨⟨(R u65 Z446 65),Z5196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z6872,Z1391,Z1391⟩,(R (R u109 Z2328 109) u110 110),Z3575⟩,⟨⟨(R u16 Z782 16),(R Z5436 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1593 u32 32),(R Z7425 u94 94),(R Z1593 u32 32),(R Z1593 u32 32)⟩,(R u113 Z2616 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4770 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,Z5823,Z1041,Z1041⟩,⟨(R u70 Z1988 70),(R Z7601 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4926,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u56 Z1220 56),(R (R Z6599 u94 94) u128 128),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2212 43),(R Z7783 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3321⟩,⟨⟨(R u43 Z531 43),(R (R Z5222 u87 87) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1434 u32 32),(R Z7137 u94 94),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3637⟩,⟨⟨Z922,Z5473,Z922,Z922⟩,⟨(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),Z7447,(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128)⟩,(R u49 Z2700 49),Z4064⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4799 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,Z6296,Z1096,Z1096⟩,⟨Z2044,Z7639,Z2044,Z2044⟩,(R u107 Z3041 107)⟩,⟨⟨Z341,Z4951,Z341,Z341⟩,⟨Z1310,Z6788,Z1310,Z1310⟩,(R u107 Z2238 107),Z3417⟩,⟨⟨(R u16 Z584 16),Z5315,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1471,Z7224,Z1471,Z1471⟩,(R u113 (R Z2521 u81 81) 113),Z3735⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5513 u87 87) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),Z7483,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u126 Z2778 126),Z4256⟩⟩,⟨⟨⟨Z162,(R Z4825 u87 87),Z162,Z162⟩,⟨(R u70 Z1133 70),Z6356,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2064,(R Z7696 u128 128),Z2064,Z2064⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u16 Z373 16),(R Z4974 u87 87),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1327,Z6833,Z1327,Z1327⟩,(R u124 (R u107 Z2276 107) 124),Z3496⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5368,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1524,(R Z7282 u128 128),Z1524,Z1524⟩,(R u113 Z2555 113),Z3823⟩,⟨⟨Z1002,(R Z5567 u87 87),Z1002,Z1002⟩,⟨Z1869,(R Z7521 u128 128),Z1869,Z1869⟩,(R Z2839 u87 87),(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,(R Z5646 u90 90),Z1028,Z1028⟩,⟨(R u109 Z1930 109),Z7574,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4876,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1165,(R Z6448 u128 128),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7754,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3236⟩,⟨⟨Z475,Z5202,Z475,Z475⟩,⟨Z1398,Z7076,Z1398,Z1398⟩,(R u45 (R u43 Z2383 43) 45),Z3585⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5443,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1602 96),Z7431,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u56 Z2647 56),Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,Z5972,Z1064,Z1064⟩,⟨Z2017,Z7609,Z2017,Z2017⟩,(R u124 Z2975 124)⟩,⟨⟨(R u70 Z296 70),Z4932,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u96 Z1244 96),(R Z6672 u128 128),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u43 Z2225 43),(R Z7788 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3333⟩,⟨⟨(R u107 Z548 107),(R Z5235 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1444 96),(R Z7142 u94 94),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2495 49),Z3653⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5481,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7454 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2714 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4804,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z6304,Z1102,Z1102⟩,⟨Z2049,Z7649,Z2049,Z2049⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z350 u87 87),Z4955,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1314,Z6800,Z1314,Z1314⟩,Z2242,Z3437⟩,⟨⟨Z605,Z5326,Z605,Z605⟩,⟨Z1503,Z7240,Z1503,Z1503⟩,(R u49 Z2526 49),Z3761⟩,⟨⟨Z990,(R (R Z5520 u87 87) u90 90),Z990,Z990⟩,⟨(R u107 Z1830 107),Z7489,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2795 56),(R Z4320 u90 90)⟩⟩,⟨⟨⟨Z172,(R Z4830 u90 90),Z172,Z172⟩,⟨(R Z1143 u94 94),(R Z6400 u128 128),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2068 56),(R Z7702 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u70 Z383 70),Z4997,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1368,(R Z6847 u128 128),Z1368,Z1368⟩,(R u45 Z2300 45),Z3505⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5402,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R (R Z1545 u14 14) u32 32) u62 62),Z7405,(R (R (R Z1545 u14 14) u32 32) u62 62),(R (R (R Z1545 u14 14) u32 32) u62 62)⟩,Z2575,Z3843⟩,⟨⟨Z1006,(R Z5589 u90 90),Z1006,Z1006⟩,⟨Z1876,(R Z7530 u128 128),Z1876,Z1876⟩,(R u56 Z2844 56),(R Z4444 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,Z5701,Z1033,Z1033⟩,⟨Z1955,(R Z7579 u94 94),Z1955,Z1955⟩,Z2893⟩,⟨⟨(R u65 Z232 65),Z4889,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1173,Z6476,Z1173,Z1173⟩,⟨Z2177,(R Z7768 u128 128),Z2177,Z2177⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z492 78),(R Z5209 u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,Z7104,Z1409,Z1409⟩,(R u109 (R u107 Z2409 107) 109),Z3602⟩,⟨⟨Z883,Z5448,Z883,Z883⟩,⟨Z1611,(R Z7435 u94 94),Z1611,Z1611⟩,Z2664,Z4004⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4784,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1076,Z6005,Z1076,Z1076⟩,⟨Z2022,(R Z7622 u128 128),Z2022,Z2022⟩,(R u124 Z2986 124)⟩,⟨⟨Z310,(R Z4939 u90 90),Z310,Z310⟩,⟨Z1293,Z6742,Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R (R Z7795 u94 94) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3353⟩,⟨⟨(R u107 Z557 107),Z5280,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1449 124),Z7191,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨Z958,Z5489,Z958,Z958⟩,⟨Z1755,(R Z7458 u94 94),Z1755,Z1755⟩,(R u113 Z2725 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4808,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R Z6316 u94 94),Z1110,Z1110⟩,⟨(R u56 Z2055 56),(R Z7657 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u16 Z358 16),Z4960,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1319,(R Z6809 u94 94),Z1319,Z1319⟩,(R u43 Z2247 43),Z3463⟩,⟨⟨(R Z614 u80 80),(R Z5331 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1507,Z7251,Z1507,Z1507⟩,(R u49 Z2531 49),Z3767⟩,⟨⟨Z994,(R Z5526 u87 87),Z994,Z994⟩,⟨Z1849,Z7501,Z1849,Z1849⟩,Z2813,Z4344⟩⟩,⟨⟨⟨Z181,(R Z4837 u90 90),Z181,Z181⟩,⟨Z1152,Z6410,Z1152,Z1152⟩,⟨Z2079,Z7708,Z2079,Z2079⟩,(R u109 Z3145 109)⟩,⟨⟨(R u70 Z392 70),Z5030,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1381,(R Z6853 u94 94),Z1381,Z1381⟩,(R u109 Z2320 109),Z3521⟩,⟨⟨Z750,(R Z5420 u87 87),Z750,Z750⟩,⟨Z1585,Z7412,Z1585,Z1585⟩,(R u49 Z2591 49),Z3866⟩,⟨⟨Z1016,(R Z5601 u90 90),Z1016,Z1016⟩,⟨Z1882,(R Z7535 u94 94),Z1882,Z1882⟩,(R u56 Z2848 56),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,Z5789,Z1037,Z1037⟩,⟨(R u70 Z1979 70),(R Z7597 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4922,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1207,(R Z6568 u128 128),Z1207,Z1207⟩,⟨(R Z2202 u110 110),(R Z7776 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R (R (R Z3287 u32 32) u60 60) u62 62)⟩,⟨⟨(R Z509 u90 90),Z5214,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1415,Z7125,Z1415,Z1415⟩,Z2435,Z3620⟩,⟨⟨Z906,Z5457,Z906,Z906⟩,⟨(R u96 (R (R Z1672 u80 80) u94 94) 96),Z7441,(R u96 (R (R Z1672 u80 80) u94 94) 96),(R u96 (R (R Z1672 u80 80) u94 94) 96)⟩,Z2681,Z4032⟩⟩,⟨⟨⟨Z88,Z4788,Z88,Z88⟩,⟨(R (R Z1091 u81 81) u87 87),Z6110,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2035,(R Z7629 u128 128),Z2035,Z2035⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z330,Z4944,Z330,Z330⟩,⟨(R (R Z1305 u81 81) u90 90),Z6781,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2234 107),(R Z7807 u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3385⟩,⟨⟨(R u16 Z576 16),Z5298,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1459 124),Z7200,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2513 113),Z3716⟩,⟨⟨Z971,Z5502,Z971,Z971⟩,⟨Z1781,Z7475,Z1781,Z1781⟩,(R Z2759 u62 62),Z4228⟩⟩,⟨⟨⟨Z158,(R Z4815 u87 87),Z158,Z158⟩,⟨Z1125,Z6332,Z1125,Z1125⟩,⟨(R u56 Z2059 56),Z7691,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u16 Z362 16),(R Z4967 u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1323,(R Z6820 u94 94),Z1323,Z1323⟩,(R u107 Z2272 107),Z3489⟩,⟨⟨(R u45 Z634 45),(R Z5347 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z7259 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2551 113),Z3800⟩,⟨⟨Z998,(R Z5537 u87 87),Z998,Z998⟩,⟨Z1856,Z7510,Z1856,Z1856⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4372 u87 87) u90 90)⟩⟩,⟨⟨⟨Z187,Z4848,Z187,Z187⟩,⟨Z1156,Z6422,Z1156,Z1156⟩,⟨(R Z2098 u120 120),(R Z7729 u128 128),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z406,Z5050,Z406,Z406⟩,⟨Z1387,Z6866,Z1387,Z1387⟩,(R u109 Z2324 109),Z3540⟩,⟨⟨(R Z773 u80 80),(R Z5430 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1589,Z7419,Z1589,Z1589⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨Z1020,(R Z5619 u90 90),Z1020,Z1020⟩,⟨Z1886,Z7543,Z1886,Z1886⟩,(R u56 Z2852 56),Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21796 ok21796)
