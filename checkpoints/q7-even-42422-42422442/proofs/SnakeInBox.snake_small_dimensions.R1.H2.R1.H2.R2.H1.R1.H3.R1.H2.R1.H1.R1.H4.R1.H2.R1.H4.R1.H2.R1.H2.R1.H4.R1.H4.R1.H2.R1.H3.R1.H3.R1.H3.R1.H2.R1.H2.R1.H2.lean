import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114833147) (lf 9445534687845413175316) (lf 57349)) (node (lf 6509813777) (lf 79171280199696) (lf 6509813777) (lf 6509813777)) (node (lf 9224227823600260169882) (lf 112156629106716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901717) (lf 1071972721200316458) (lf 8120901717) (lf 8120901717))) (node (node (lf 40134926082057) (lf 8658067577) (lf 9445804912619148918820) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 107214866743354) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8657559613) (lf 139646433230888) (lf 8657559613) (lf 8657559613)) (node (lf 1892581) (lf 7674485120582419595272) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365067) (lf 3227955) (lf 7010609522600271380530) (lf 87420906365067)) (node (lf 12819226767) (lf 927820694518611984) (lf 12819226767) (lf 12819226767)) (node (lf 8560262142083443753096) (lf 1144014369366736950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 9445804897225986129928) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3408225) (lf 9003074071839315427408) (lf 117110136316053)) (node (lf 16443220149) (lf 113254932480028) (lf 16443220149) (lf 16443220149)) (node (lf 53331750363153) (lf 1044951121422778380) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941737) (lf 8707908114877520871436) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1335435) (lf 114852675792889672121417788) (lf 9445831925420820168724) (lf 1335435)) (node (lf 1400995) (lf 107214597963804) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 138546787581980) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 1044951124644003900) (lf 1810643) (lf 1810643))) (node (node (lf 900803498022609030) (lf 3178761) (lf 8707709970787567370278) (lf 900803498022609030)) (node (lf 33538124898317) (lf 139648916504672) (lf 33538124898317) (lf 33538124898317)) (node (lf 125907840344261) (lf 7600977387255553949740) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600842271574581174410) (lf 3506491) (lf 9445831941913494585394) (lf 7600842271574581174410)) (node (lf 1417361) (lf 927825091356753944) (lf 1417361) (lf 1417361)) (node (lf 114912724082885) (lf 1135017065582624840) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 6567779557548658819084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282175639) (lf 3342697) (lf 12282175639) (lf 12282175639)) (node (lf 12282388631) (lf 1135001672419213340) (lf 12282388631) (lf 12282388631)) (node (lf 696403) (lf 950362885400789012) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 9445471634152094990350) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 9445872513900345000124) (lf 6936777502612443775012) (lf 9463472261)) (node (lf 1026919682161262724) (lf 13087211548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228341807) (lf 819742000042917918) (lf 4228341807) (lf 4228341807)) (node (lf 6510321749) (lf 1153044112905076798) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3293461) (lf 9003074048749571244070) (lf 1155085)) (node (lf 12684992677) (lf 918813493921284112) (lf 12684992677) (lf 12684992677)) (node (lf 15503843527) (lf 837765196256067630) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 8707628889501600137224) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956873) (lf 3260741) (lf 9445669817824467091516) (lf 9731956873)) (node (lf 102816619585683) (lf 783709904489005080) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707800064226900869260) (lf 1144052852273938552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 6567806579146423091212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 3277173) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 927840484519739420) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 1004406082002976804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 9445579720543152078862) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9597689991) (lf 140204578824383) (lf 7674728330355460833316) (lf 9597689991)) (node (lf 1035923583015338118) (lf 810742501865848876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 105015911309487) (lf 1144008871808172072) (lf 105015911309487) (lf 105015911309487)) (node (lf 1040479) (lf 1153051261139943532) (lf 1040479) (lf 1040479))) (node (node (lf 774698310208405636) (lf 3227943) (lf 8707718980185845383210) (lf 774698310208405636)) (node (lf 61026049810447) (lf 1143993478645350416) (lf 61026049810447) (lf 61026049810447)) (node (lf 110514274869385) (lf 7527109350565335220276) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 7674701293364533772296) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3293521) (lf 9445669818923978719294) (lf 12013723795)) (node (lf 64325524299797) (lf 837756396002066460) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405532717199) (lf 1062972116733624328) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 7674692288364302270476) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 3506557) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 918836583665713180) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777863) (lf 1004407181648838694) (lf 1777863) (lf 1777863)) (node (lf 70926621122665) (lf 8707601874500905631764) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 155659) (lf 17114816755) (lf 9002857866071852417044) (lf 155659)) (node (lf 237585) (lf 107212585041944) (lf 237585) (lf 237585)) (node (lf 4094124061) (lf 954876376337989660) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 950362887414054962) (lf 8120901705) (lf 8120901705))) (node (node (lf 79791760605869319544422404) (lf 17249067261) (lf 7010528451209908797478) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 109964249989192) (lf 129205167038635) (lf 129205167038635)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 6051198663690790535176) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431687) (lf 3391797) (lf 8781496953679609561138) (lf 113809185431687)) (node (lf 96218744414351) (lf 1134986279256850448) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 9298113878533520130106) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 7674485122781442850828) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250813074) (lf 3514795) (lf 8781713156148537688168) (lf 954862087250813074)) (node (lf 103915996881045) (lf 138546786926620) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 1153037512479866892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1908945) (lf 8781713105571002810380) (lf 1908945) (lf 1908945)))) (node (node (node (lf 7158066364012550996100) (lf 139105067245805) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 109964249595932) (lf 29140078338053) (lf 29140078338053)) (node (lf 95509714816837451367415836) (lf 86867861372958) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827027) (lf 1098994320172548156) (lf 1827027) (lf 1827027))) (node (node (lf 1812045835) (lf 3326217) (lf 9445588740936546369574) (lf 1812045835)) (node (lf 59927477723173) (lf 684626310076760080) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 954857685445673004) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 9445471630853560107016) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3326269) (lf 9002866895261339729980) (lf 9346855575561)) (node (lf 32439284424723) (lf 1143997876691763224) (lf 32439284424723) (lf 32439284424723)) (node (lf 130305886871693) (lf 1144026463994839116) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824868412175078228012) (lf 8560027917512914272268) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282224791) (lf 3260781) (lf 12282224791) (lf 12282224791)) (node (lf 16577454263) (lf 837765192095219740) (lf 16577454263) (lf 16577454263)) (node (lf 1990867) (lf 950373880517230612) (lf 1990867) (lf 1990867)) (node (lf 68727597867061) (lf 6936741461720796839950) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10000375941) (lf 2089087) (lf 9002812838871671652388) (lf 10000375941)) (node (lf 30239724199943) (lf 139651063988252) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 7600959365160463040542) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1098994320709419076) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3440925) (lf 8707664936990316838954) (lf 42334217805837)) (node (lf 15906349229) (lf 79172890492944) (lf 15906349229) (lf 15906349229)) (node (lf 1646665) (lf 7600977388355065577518) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8560090965708674318344) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 3408201) (lf 8781713131959281877052) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 7822320290746845429784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1695823) (lf 1004392885984198664) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 7674611223571009454092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671579283) (lf 3408249) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487963) (lf 1135006070465789980) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002017000365523092) (lf 950373881590972452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 9445669792535699652622) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10134610055) (lf 9445881521099733975230) (lf 8560226089090658467876) (lf 10134610055)) (node (lf 57727112241189) (lf 95668451147822) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866543) (lf 1144009971319816232) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826975) (lf 1153055659186454644) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3457321) (lf 9445615764733333897258) (lf 918828891447050372)) (node (lf 61027123585039) (lf 783705506442493968) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107132035269) (lf 7822338320538517733428) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 3424597) (lf 9445831948510564352062) (lf 46732801122323)) (node (lf 11363716799950764785684) (lf 954849988058529820) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8781650092566125265038) (lf 950349690724188172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 9002857861673805905932) (lf 16040714415) (lf 16040714415))) (node (node (lf 105014032031887) (lf 3408255) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276715) (lf 102262634922012) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 1153044111294464038) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 6936723450620822208532) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 16846250171) (lf 9445615752638705991700) (lf 1204357)) (node (lf 794649) (lf 13086556188) (lf 794649) (lf 794649)) (node (lf 33539064438813) (lf 1144027563506122780) (lf 33539064438813) (lf 33539064438813)) (node (lf 761931) (lf 1062972119552196658) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3219847) (lf 9002776811174164250662) (lf 110510650499207)) (node (lf 8633913991695816810658) (lf 116554675683395) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1663171) (lf 810742497369554988) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3359031) (lf 9445588747533616136242) (lf 96217938911371)) (node (lf 105015105872015) (lf 83565568294936) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 1135009369001230394) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3228003) (lf 9445804952201567518828) (lf 1237015)) (node (lf 1499191) (lf 819749693805658140) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 950352989393338382) (lf 14027448521) (lf 14027448521)) (node (lf 7852679219) (lf 9445831921022773657612) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483101701) (lf 141304224719037) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 113262784528412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 7822203200455068467230) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728715) (lf 1153024867290570812) (lf 1728715) (lf 1728715))) (node (node (lf 10403029131) (lf 3293453) (lf 8560226090190170095654) (lf 10403029131)) (node (lf 11611234469) (lf 711647907975233552) (lf 11611234469) (lf 11611234469)) (node (lf 8412634141899923931268) (lf 1144008871808598060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3440961) (lf 8707746011679214305340) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 7526983234382605828120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301325) (lf 1144027563506270286) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 9445471633052583362572) (lf 15906726061) (lf 15906726061))) (node (node (lf 84122774184073) (lf 3211631) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 954858784151683100) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 1153037513016737812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64328208916533) (lf 6936777490517815869454) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13221666949) (lf 115457138711704186097745982) (lf 7674692301558441803812) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 107212987695134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341855) (lf 954849988864278558) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1062972121565462608) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136398098442) (lf 3178789) (lf 7674692304856976687146) (lf 81000834017453136398098442)) (node (lf 130304812884109) (lf 711647912404434960) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 95665565466670) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7231970428395444469768) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3457357) (lf 9445831947411052724284) (lf 1204243)) (node (lf 33538661834789) (lf 83570937561112) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028197556239) (lf 1004406080123928584) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538450182190) (lf 9002776796880513089548) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12550627467) (lf 3506553) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 918834384642424860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 679959) (lf 1062965521542905892) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 9445795893325266255886) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13356032135) (lf 2105473) (lf 9445669804630327558180) (lf 13356032135)) (node (lf 1333122667058085896) (lf 1135002774548742190) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 140200551833759) (lf 918844280247222312) (lf 140200551833759) (lf 140200551833759)) (node (lf 106390194929471084095537232) (lf 6936606350433440595976) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 43432789811215) (lf 3260715) (lf 9445669807928862441514) (lf 43432789811215)) (node (lf 11142328850567594819598) (lf 9297969740255699828752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 1144013269855305780) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 8781587002582412951560) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83418980840614172431630340) (lf 3359063) (lf 9445777908613570691140) (lf 83418980840614172431630340)) (node (lf 12148170901) (lf 1144001175226662940) (lf 12148170901) (lf 12148170901)) (node (lf 53331750412365) (lf 1004396184787566604) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372022478413690945710) (lf 9445588726642895208460) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 999903581552427150) (lf 3539327) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 138001528610987) (lf 927851479636181020) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 1004406082405629994) (lf 1826967) (lf 1826967)) (node (lf 8523849851) (lf 6936741465019331723284) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204359) (lf 70926889492541) (lf 8707908119275567382548) (lf 1204359)) (node (lf 352291) (lf 107214061027356) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 1144030862041055260) (lf 4094074909) (lf 4094074909)) (node (lf 1007691) (lf 1004407183125233724) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3293443) (lf 7010609516003201613862) (lf 110511187435657)) (node (lf 1417261) (lf 8053850179) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 837764095133827116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 6567779555349635563528) (lf 1990851) (lf 1990851))) (node (node (lf 113811198828687) (lf 3359035) (lf 9445669812326908952626) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 819738698689249304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 927851480844189768) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691175943) (lf 3211625) (lf 3691175943) (lf 3691175943)) (node (lf 11437512784544503578646) (lf 927836086473162780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912724066449) (lf 1153044109683851278) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846348531) (lf 6936714440123032567822) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 4630618117) (lf 139104664395965) (lf 8707628904894762926116) (lf 4630618117)) (node (lf 125906229436549) (lf 10939531292) (lf 125906229436549) (lf 125906229436549)) (node (lf 1135011022429913260) (lf 810734800788160542) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663131) (lf 1044957721847988286) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3391763) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 103915460059301) (lf 810727101253779472) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302198343) (lf 6863008546213539004462) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 6936741458422261956616) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957261) (lf 3547567) (lf 8560226102284798001212) (lf 5435957261)) (node (lf 100617462112403) (lf 9371657641756916432920) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886822541) (lf 1144030862041153620) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 8707610877302113878028) (lf 16980484301) (lf 16980484301))) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (node (lf 1491124) (lf 1144009971319816220) (lf 1491124) (lf 1491124)) (node (lf 119311307415701) (lf 1004396186398179364) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 7674692289463813898254) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1006706695) (lf 141304358985919) (lf 9002857874867945439268) (lf 1006706695)) (node (lf 127005875364007) (lf 10939531304) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705583) (lf 1134993975838244894) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 1153049062116687976) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835723) (lf 3309861) (lf 9002857878166480322602) (lf 112711552835723)) (node (lf 25841409253391) (lf 918813493921382416) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485877768) (lf 1144009971320422446) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 8781496930589865377800) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 3490127) (lf 8560226103384309628990) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 774706000279355420) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 1004417075240370184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 8707664920497642422284) (lf 17114718443) (lf 17114718443))) (node (node (lf 4093878285) (lf 3375485) (lf 4093878285) (lf 4093878285)) (node (lf 105016045559979) (lf 100063611633692) (lf 105016045559979) (lf 105016045559979)) (node (lf 974871) (lf 1153037514090479652) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 6567779561946705330196) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40134925950983) (lf 70927023808609) (lf 9445777891021384646692) (lf 40134925950983)) (node (lf 58827831894059) (lf 107214598504502) (lf 58827831894059) (lf 58827831894059)) (node (lf 1144019321196298398) (lf 112156629106728) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876647) (lf 8707493781512778776584) (lf 876647) (lf 876647))) (node (node (lf 81604190059559036492267526) (lf 3359023) (lf 9003074050948594499626) (lf 81604190059559036492267526)) (node (lf 16040452267) (lf 9371783738148436525072) (lf 16040452267) (lf 16040452267)) (node (lf 7969930299079227113608) (lf 918834385984782390) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 8781695088973470040072) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 3391835) (lf 9445831951809099235396) (lf 117108257235091)) (node (lf 99517816152213) (lf 100059182333980) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 950363984375562252) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958121) (lf 8560226075896518934540) (lf 1958121) (lf 1958121))) (node (node (lf 6509813789) (lf 107212047613968) (lf 6509813789) (lf 6509813789)) (node (lf 9224227824150620029098) (lf 1135017065582231580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 950373881993625642) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833459) (lf 6936777493816350752788) (lf 8523833459) (lf 8523833459)))))) (node (node (node (node (node (lf 90117) (lf 16980599027) (lf 7674692292762348781588) (lf 90117)) (node (lf 794655) (lf 107212048171024) (lf 794655) (lf 794655)) (node (lf 1548349) (lf 112158239719452) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 1098994318964588586) (lf 6510288969) (lf 6510288969))) (node (node (lf 79790579942186610048679940) (lf 8658067553) (lf 9445831934216913190948) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 1135009371618508858) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1056831) (lf 138546787581992) (lf 1056831) (lf 1056831)) (node (lf 1925349) (lf 8559928836122088685576) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3277107) (lf 7674692309255023198258) (lf 96216999387275)) (node (lf 16040583343) (lf 954842292282884112) (lf 16040583343) (lf 16040583343)) (node (lf 5302231115) (lf 918836585008037946) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 9445831918823750402056) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283269) (lf 3440993) (lf 9445795929609149972560) (lf 117110136283269)) (node (lf 12148056213) (lf 116553870016540) (lf 12148056213) (lf 12148056213)) (node (lf 12396576851988690042896) (lf 1062965519932293132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105581) (lf 8781695091172493295628) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597579) (lf 114852675792886373586534460) (lf 6272640672762163413028) (lf 1597579)) (node (lf 1466531) (lf 102265520603164) (lf 1466531) (lf 1466531)) (node (lf 33538661785629) (lf 139646433427484) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810635) (lf 1044957721713770556) (lf 1810635) (lf 1810635))) (node (node (lf 900803498022609028) (lf 3211529) (lf 8781496947082539794470) (lf 900803498022609028)) (node (lf 59927477723179) (lf 139651063988320) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842271574581174406) (lf 3522875) (lf 7674701321951836094524) (lf 7600842271574581174406)) (node (lf 11678351504) (lf 83569326391320) (lf 11678351504) (lf 11678351504)) (node (lf 114912724082829) (lf 954875277631717452) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590572) (lf 6936714439023520940044) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546515) (lf 3178861) (lf 10671546515) (lf 10671546515)) (node (lf 16577388723) (lf 1144008871808172060) (lf 16577388723) (lf 16577388723)) (node (lf 679955) (lf 1004406080929234964) (lf 679955) (lf 679955)) (node (lf 68727597867123) (lf 6936723447322287325198) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10000343173) (lf 9445872513899808129212) (lf 7674647265562168016932) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 138549404860444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 9371765731446508404766) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 950373883738456132) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957921293) (lf 3293467) (lf 9445795906519405789222) (lf 24740957921293)) (node (lf 11611185293) (lf 927820693310242832) (lf 11611185293) (lf 11611185293)) (node (lf 13893165191) (lf 9371783754641110941742) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 9445498652451324379144) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3293509) (lf 8707908141265799938108) (lf 114908697059465)) (node (lf 133603213631667) (lf 7379535382582227583000) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132620) (lf 950336496316022792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 6936741460621285212172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3959660571) (lf 3309941) (lf 3959660571) (lf 3959660571)) (node (lf 34638710399027) (lf 954862082686615580) (lf 34638710399027) (lf 34638710399027)) (node (lf 8117540287063797563540) (lf 950363985986175012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 9445588727742406836238) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134560903) (lf 140204310388927) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 1035927981061849222) (lf 94568939520044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911309471) (lf 927837185984806952) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 1153051261945249900) (lf 778271) (lf 778271))) (node (node (lf 918813498284261508) (lf 3309863) (lf 9445588743135569625130) (lf 918813498284261508)) (node (lf 34637770711055) (lf 774698307187736592) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 837768493180338228) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 8560145008904202862600) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3342673) (lf 9445777905315035807806) (lf 12013756563)) (node (lf 64324987297813) (lf 900806791724777500) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297862) (lf 1153037512211431432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 8560136003903971360780) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228112399) (lf 3539325) (lf 4228112399) (lf 4228112399)) (node (lf 138001394393267) (lf 927843783054671900) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023641) (lf 1044957720237375526) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950943320) (lf 9002749779680795328532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816747) (lf 9445579723841686962196) (lf 77978150488493595035746308)) (node (lf 6509797393) (lf 89620801110044) (lf 6509797393) (lf 6509797393)) (node (lf 8389107771) (lf 113256140750876) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1004407182454145074) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869320014209030) (lf 17249059068) (lf 7674611237864660615206) (lf 79791760605869320014209030)) (node (lf 102816082649227) (lf 112163273048140) (lf 102816082649227) (lf 102816082649227)) (node (lf 581699) (lf 783720899605282860) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 6567707497755597504520) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3424565) (lf 9002857882564526833714) (lf 96217938927759)) (node (lf 131403384971431) (lf 1143993478645809168) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772278987) (lf 102262635233338) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 8559928838321111941132) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 3539297) (lf 9003074085033454960744) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 139646432772124) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858317001) (lf 1153044109549633548) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105553) (lf 9003074034455920082956) (lf 2105553) (lf 2105553)))) (node (node (node (lf 1089541) (lf 139105067245757) (lf 8781397866791225835556) (lf 1089541)) (node (lf 55528894341157) (lf 112155286593564) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 774706003769131038) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827019) (lf 1099000917242314812) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3178765) (lf 7674728331454972461094) (lf 2885787659)) (node (lf 59926403915789) (lf 5829855753602429288464) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 954857687056285740) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 6272640657369000624136) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973581) (lf 3350935) (lf 9445588753031174275132) (lf 1140973581)) (node (lf 63225878470707) (lf 6346391613663047041048) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510062301381) (lf 954876377143345230) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944442740780) (lf 8707601870102859120652) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12282159239) (lf 3309933) (lf 12282159239) (lf 12282159239)) (node (lf 12282290327) (lf 900815587817930780) (lf 12282290327) (lf 12282290327)) (node (lf 1728659) (lf 1062965520469164052) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 8560054940210190172174) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 11074117765) (lf 70927023726655) (lf 9445534696641506197540) (lf 11074117765)) (node (lf 56628540203047) (lf 86867861331998) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 900806793335734302) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1153037516237963332) (lf 8389369941) (lf 8389369941))) (node (node (lf 80999653353768227677749252) (lf 3490077) (lf 9445534699940041080874) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 1134986279256293392) (lf 15906218125) (lf 15906218125)) (node (lf 57729259986953) (lf 918829987938271278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8707664918298619166728) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3424585) (lf 9003074060844199149628) (lf 14026940557)) (node (lf 8929061900174174208146) (lf 900803494800850968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806795) (lf 1004393985495842824) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438291503) (lf 8560054939110678544396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671579275) (lf 3424633) (lf 10671579275) (lf 10671579275)) (node (lf 67624059232307) (lf 1144013269854748700) (lf 67624059232307) (lf 67624059232307)) (node (lf 729159) (lf 1004417077119418404) (lf 729159) (lf 729159)) (node (lf 1135041811574325428) (lf 8707908115977032499214) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208351879) (lf 9445881521099197104318) (lf 8707800041680603316260) (lf 11208351879)) (node (lf 57727112241161) (lf 107214061436974) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866527) (lf 837768490630152232) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321745) (lf 1153055659991761012) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828891648401540) (lf 3162411) (lf 8560226092389193351210) (lf 918828891648401540)) (node (lf 11142112669538808283150) (lf 7600869285471334072336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455598217) (lf 98964100350004) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500754985) (lf 9445615746041636225032) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801187861) (lf 3473749) (lf 8707800059272789360708) (lf 46732801187861)) (node (lf 11363716799950764670996) (lf 86867861291036) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8781650092016033906830) (lf 1004392886252634124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 9445579719443640451084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999886538786652302) (lf 3441023) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911276699) (lf 1135009369000722460) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 950357389318963242) (lf 1728663) (lf 1728663)) (node (lf 13872528070710259417176) (lf 7674593213570546450452) (lf 13872528070710259417176) (lf 13872528070710259417176))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 8781587009179482718228) (lf 1335429)) (node (lf 794641) (lf 94568939094044) (lf 794641) (lf 794641)) (node (lf 68723570860077) (lf 116554675683356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007709) (lf 1098994319501459506) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3227907) (lf 9445498668943998795814) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 116561319559252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 810742498980167724) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955787) (lf 3408183) (lf 8707746006181656166450) (lf 113810124955787)) (node (lf 131404458746023) (lf 774702701744455704) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710733) (lf 918844281589432392) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 6272559594774731063308) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 3260771) (lf 9445831973799331790956) (lf 3691192343)) (node (lf 34638307680295) (lf 837764092583575580) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858284177) (lf 950362884998135822) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 9445399576558056931342) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 141304224653501) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 116559171977244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916332548268) (lf 783713203023888414) (lf 103916332548268) (lf 103916332548268)) (node (lf 2056403) (lf 1153044112770859068) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3326221) (lf 8707800042780114944038) (lf 11476770955)) (node (lf 12684992683) (lf 79167521783824) (lf 12684992683) (lf 12684992683)) (node (lf 8412670170696942895236) (lf 1135001672419835948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957263) (lf 3473729) (lf 8781532987974186729532) (lf 5435957263)) (node (lf 92487031319405306755432466) (lf 711652310450946072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323533) (lf 1135020364117508174) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 6936723446222775697420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893333) (lf 3244399) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 95663954444316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 1153044110086504468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389300) (lf 8707664921597154050062) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 13221798021) (lf 115457138711701987074490430) (lf 8560136017098110894116) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 107212987891742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 954849990474891294) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369885) (lf 1153037517043269712) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000834017453136196747268) (lf 3195173) (lf 8560136020396645777450) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 783705503087001616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 1135002771931267118) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 7674692286165279014920) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3359055) (lf 7674728344649111994430) (lf 3422724115)) (node (lf 33538661834773) (lf 1134990677303361560) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 1004407179635572744) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 9445498654650347634700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 837756402512576650) (lf 3539321) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 927841584031383580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778263) (lf 1062972118612672548) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 9445804900524521013262) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7305658333200028598407) (lf 70927023841401) (lf 8707908128071660404772) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1135014320159031342) (lf 1400875) (lf 1400875)) (node (lf 140200551768223) (lf 927851479636181032) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 7231754255613330292744) (lf 843877) (lf 843877))) (node (node (lf 43433863553039) (lf 3309867) (lf 8707908131370195288106) (lf 43433863553039)) (node (lf 11745452199) (lf 819734303461523472) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013001) (lf 837769592691966006) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 9002947931467330224136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 9003074065242245660740) (lf 83418980840616371454885892)) (node (lf 16443154611) (lf 94560953106460) (lf 16443154611) (lf 16443154611)) (node (lf 44535523155985) (lf 950357387305697292) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248936173) (lf 7674728317161321299980) (lf 17248936173) (lf 17248936173))) (node (node (lf 8191210140077751713934) (lf 3211649) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 954873077803057180) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 950363986388828202) (lf 2023623) (lf 2023623)) (node (lf 8389615731) (lf 7674611227969055965204) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1335431) (lf 68727329366077) (lf 9003074038853966594068) (lf 1335431)) (node (lf 417827) (lf 98966985670684) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 8053850140) (lf 8389107765) (lf 8389107765)) (node (lf 1007643) (lf 950367286131720252) (lf 1007643) (lf 1007643))) (node (node (lf 684626317392527492) (lf 3318163) (lf 7231970444888118886438) (lf 684626317392527492)) (node (lf 33538124898341) (lf 13087211616) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 7527172396562072010796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 8707908135768241799218) (lf 6420178585566483398790)) (node (lf 11745468561) (lf 837753097467166744) (lf 11745468561) (lf 11745468561)) (node (lf 59928551661581) (lf 109959216627784) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9445399575458545303564) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3228009) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503480342) (lf 954857684640038940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14027432081) (lf 950349691261059092) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483200005) (lf 139104127525053) (lf 8781415881189735350308) (lf 2483200005)) (node (lf 810742502000967812) (lf 6442999836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 138551150149804) (lf 810734802398773278) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056347) (lf 1062972120357503038) (lf 2056347) (lf 2056347))) (node (node (lf 11476885643) (lf 3178773) (lf 8781695105466144456742) (lf 11476885643)) (node (lf 95119232770189) (lf 819734300642738192) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893181639) (lf 819750796135940142) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 7231889363602151653384) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957257) (lf 3178821) (lf 8707800054874742849596) (lf 5435957257)) (node (lf 133602945179827) (lf 837753097467265048) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960629901) (lf 138546787582048) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 8781397853597086302220) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 3482023) (lf 14563877013) (lf 14563877013)) (node (lf 12215287960) (lf 837768490630152220) (lf 12215287960) (lf 12215287960)) (node (lf 134705007206597) (lf 950357388916310052) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 8560136005003482988558) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 141304358953199) (lf 9445579732637779984420) (lf 2617319431)) (node (lf 127005875298439) (lf 13087014952) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638307647519) (lf 1144001175227203614) (lf 34638307647519) (lf 34638307647519)) (node (lf 138553297895628) (lf 1153049062921994344) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 112709673787525) (lf 3326245) (lf 9445579735936314867754) (lf 112709673787525)) (node (lf 61026049810471) (lf 927820693310341136) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 9002857859474782650376) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3178833) (lf 8707800055974254477374) (lf 10134659219)) (node (lf 64324987412501) (lf 783713199668314140) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644899552838074382) (lf 1044951121154342920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 9445534683447366664204) (lf 16040943823) (lf 16040943823))) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 1135007169977434140) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038938879508502) (lf 1153044111160246308) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 6936714443421567451156) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 22541666230281) (lf 8658083961) (lf 8781713118765142343716) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 900822190994817082) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1144019321196232862) (lf 113256140750888) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 942187) (lf 9445363544462503018504) (lf 942187) (lf 942187))) (node (node (lf 81605370723237347941498886) (lf 3457327) (lf 9445795908718429044778) (lf 81605370723237347941498886)) (node (lf 12819226791) (lf 7527172381168909221904) (lf 12819226791) (lf 12819226791)) (node (lf 8560226109437932765320) (lf 927841585239539766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 9445777875628221857800) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283283) (lf 3490139) (lf 8707908152260916215888) (lf 117110136283283)) (node (lf 134702322573477) (lf 102258474024988) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 1004407179904008204) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 8707800028486463782924) (lf 17248936145) (lf 17248936145))) (node (node (lf 253977) (lf 89619861667856) (lf 253977) (lf 253977)) (node (lf 9224227824150620029082) (lf 1144024264971190300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1044951123436044330) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 7674647256766074994708) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 548869) (lf 16980599019) (lf 8560136008302017871892) (lf 548869)) (node (lf 237593) (lf 89620398440472) (lf 237593) (lf 237593)) (node (lf 4094124085) (lf 1135019264605519900) (lf 4094124085) (lf 4094124085)) (node (lf 8120967257) (lf 1153037514493132842) (lf 8120967257) (lf 8120967257))) (node (node (lf 79791760533807327459983364) (lf 8658034785) (lf 6567806593440074252326) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 918844280247222307) (lf 102816082665643) (lf 102816082665643)) (node (lf 1056829) (lf 139646433427496) (lf 1056829) (lf 1056829)) (node (lf 1990885) (lf 8781289765007005958152) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431691) (lf 3309875) (lf 8560136024794692288562) (lf 113809185431691)) (node (lf 16040452239) (lf 954842293893496848) (lf 16040452239) (lf 16040452239)) (node (lf 13893214411) (lf 927843784262795322) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 6051171644292049518604) (lf 7449960491) (lf 7449960491))) (node (node (lf 810731505810817156) (lf 3473761) (lf 9445804936808404729936) (lf 810731505810817156)) (node (lf 16443154597) (lf 6442778652) (lf 16443154597) (lf 16443154597)) (node (lf 12396644407632502292496) (lf 1062972117002059788) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941713) (lf 9003056020057410568204) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1335443) (lf 141304224768245) (lf 6936723459416915230756) (lf 1335443)) (node (lf 1351717) (lf 107214866432028) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 1144052852273938460) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056413) (lf 1062965523153518652) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3227913) (lf 9002857875967457067046) (lf 1138699)) (node (lf 59926403964941) (lf 138551552344184) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 918828888426643500) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574514024582) (lf 3244349) (lf 8560145037491505184828) (lf 7600842271574514024582)) (node (lf 1466419) (lf 83570937004056) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 112158239883340) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 7010501415318493364236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159251) (lf 3195245) (lf 12282159251) (lf 12282159251)) (node (lf 12819292327) (lf 810743593928343580) (lf 12819292327) (lf 12819292327)) (node (lf 1745107) (lf 1004407180440879124) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 8707610878401625505806) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074084997) (lf 9335178535360133824700) (lf 8560090981101837107236) (lf 11074084997)) (node (lf 1368103) (lf 138551552344092) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 837756398552432670) (lf 8523341883) (lf 8523341883)) (node (lf 8389402717) (lf 1044951125180874820) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143965709) (lf 3375389) (lf 9445804913718660546598) (lf 42333143965709)) (node (lf 15906218149) (lf 954842291477118992) (lf 15906218149) (lf 15906218149)) (node (lf 15503777927) (lf 7600959373956556062766) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 6936777487219280986120) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026940559) (lf 3342661) (lf 8781695117560772362300) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 837753100017549336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854107422429315212) (lf 1004379691844468744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 7010528436916257636364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3959676955) (lf 3252619) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 98962489376796) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406036) (lf 1004407181514620964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 9445615749340171108366) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208302727) (lf 9445881521099734106334) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 107213927219244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 95663954444328) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 1153052360651571310) (lf 1827023) (lf 1827023))) (node (node (lf 7527046280383705464964) (lf 3326247) (lf 7674728333653995716650) (lf 7527046280383705464964)) (node (lf 61027123585063) (lf 6715398548333900709904) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 837768494790950964) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9445588724443871952904) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 9445795919713545322558) (lf 7748434236364146507923)) (node (lf 11363464594523139899412) (lf 918821190502694940) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8191291231262545068174) (lf 1153044109281198088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8707709956493916209164) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572064459407374) (lf 3359103) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399583387) (lf 954865381221548060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777815) (lf 1062965521677123622) (lf 1777815) (lf 1777815)) (node (lf 13872528070710259515496) (lf 9445471637450629873684) (lf 13872528070710259515496) (lf 13872528070710259515496))))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 9445588731040941719572) (lf 1106053)) (node (lf 794653) (lf 107212987154460) (lf 794653) (lf 794653)) (node (lf 33539064504349) (lf 113257751363612) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368537) (lf 950367285460631602) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869320014209028) (lf 3162371) (lf 8560054953404329705510) (lf 79791760605869320014209028)) (node (lf 129205167055019) (lf 113260637192270) (lf 129205167055019) (lf 129205167055019)) (node (lf 1614019) (lf 9371729710346070769708) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 6936642379230459625480) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3506485) (lf 9445579740334361378866) (lf 113810124972175)) (node (lf 131404458746027) (lf 1134986279257047056) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893197963) (lf 1135009369001033786) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 8707502790911056789516) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087049461892) (lf 3162467) (lf 9445795942803289505896) (lf 954862087049461892)) (node (lf 134702322458773) (lf 783720896249823260) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448525) (lf 950349690858405902) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362330144976) (lf 9445795892225754628108) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 872488965) (lf 139105067180221) (lf 9445480653445977653284) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 112163272884252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 6715398556030482104350) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056415) (lf 1153024867290472508) (lf 2056415) (lf 2056415))) (node (node (lf 2885804043) (lf 3195149) (lf 8707745999584586399782) (lf 2885804043)) (node (lf 59927477723149) (lf 6862873421732043227152) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670172896167502018) (lf 94566053838892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 6567788562548890320904) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3375425) (lf 7674728343549600366652) (lf 44531361898509)) (node (lf 92484965266054652776169490) (lf 6420178589958019465240) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 113257751511118) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 8781388846397831544844) (lf 16980484331) (lf 16980484331))) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (node (lf 16577388711) (lf 918829986595848220) (lf 16577388711) (lf 16577388711)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 8707628892800135020558) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221601413) (lf 115457138711704186634747998) (lf 7010609514903689986084) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 89620801650718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 918821191845249054) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1044951125986181200) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3359007) (lf 7010609518202224869418) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1143993478645252112) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 927837187193028654) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9002812823478508863496) (lf 7449944167) (lf 7449944167))) (node (node (lf 14026940553) (lf 3457353) (lf 9445795918614033694780) (lf 14026940553)) (node (lf 8929061901273685835922) (lf 918817893310365720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806735) (lf 950352988990685192) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 8707628891700623392780) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12550660251) (lf 3449251) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 837769590141796380) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 1044951123033391140) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 8781695092272004923406) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 9445881518900173848766) (lf 8781587017975575740452) (lf 13355835527)) (node (lf 57727112224777) (lf 95668451344430) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015642808479) (lf 900822184887795752) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510288977) (lf 6051162634893771505672) (lf 6510288977) (lf 6510288977))) (node (node (lf 1171471) (lf 3195179) (lf 8707800044979138199594) (lf 1171471)) (node (lf 11142328850567594852390) (lf 810727104206766096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906181) (lf 1135006070466150452) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 9445669822222513602628) (lf 83417800140907063963435012)) (node (lf 12685058227) (lf 86869471903772) (lf 12685058227) (lf 12685058227)) (node (lf 1712209) (lf 950350790235832332) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 8560145011103226118156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459926) (lf 3473791) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528610995) (lf 1144016568389681180) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 950362886877184042) (lf 1827015) (lf 1827015)) (node (lf 13872528070710125199448) (lf 8707610881700160389140) (lf 13872528070710125199448) (lf 13872528070710125199448))))) (node (node (node (node (lf 1597573) (lf 70926889558125) (lf 9002947938064399990804) (lf 1597573)) (node (lf 303139) (lf 107213926793244) (lf 303139) (lf 303139)) (node (lf 68723570860061) (lf 116556286296092) (lf 68723570860061) (lf 68723570860061)) (node (lf 761883) (lf 1153037515030003762) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3252619) (lf 8560090982201348735014) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 8053850147) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9445399573259522048008) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3424567) (lf 8707800049377184710706) (lf 96217938911367)) (node (lf 131403384938639) (lf 783709901133414424) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 9298077857433082495048) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175955) (lf 3309923) (lf 9445831974898843418734) (lf 3691175955)) (node (lf 11437260579116744491030) (lf 900814488306286620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14027448465) (lf 1062972117136277518) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 6125057700878335901710) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409392645) (lf 141304224522429) (lf 7674611236765148987428) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 116561319460892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138551150198964) (lf 9371729702649489375262) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728667) (lf 1004410481794383934) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3293455) (lf 9002947947960004640806) (lf 13624254603)) (node (lf 11611234445) (lf 774698303697944592) (lf 11611234445) (lf 11611234445)) (node (lf 8412670172895966150788) (lf 7822230230848925761582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 8781397851398063046664) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957193) (lf 3506497) (lf 9002893916859104002108) (lf 1140957193)) (node (lf 92487031319406406267060242) (lf 711652312061558808) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130306960629957) (lf 1144027563506466894) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 7674593209172499939340) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (node (lf 12282405017) (lf 95665565057052) (lf 12282405017) (lf 12282405017)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 9445534684546878291982) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7231862348606289805445) (lf 115457101795695841518534718) (lf 8707709969688055742500) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 95668450738216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148511) (lf 9298113863140357341214) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 1062977069569114216) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017453136398098436) (lf 3227941) (lf 8707709972986590625834) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 837748699420753936) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 1144009971320225838) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812127763) (lf 3440975) (lf 8560172060188781084734) (lf 1812127763)) (node (lf 64325524299827) (lf 1143997876692320280) (lf 64325524299827) (lf 64325524299827)) (node (lf 100948774286038799349235726) (lf 950367282642059272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538449985582) (lf 7674647252368028483596) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1946329101) (lf 3187075) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550600218) (lf 954863182198259740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974919) (lf 1098994318561935396) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 6125057704176870785044) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 70927023841377) (lf 8781695104366632828964) (lf 1122313)) (node (lf 32438747504683) (lf 98966986031156) (lf 32438747504683) (lf 32438747504683)) (node (lf 860289795624386718) (lf 954873077803057192) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 876645) (lf 7674476113383164837896) (lf 876645) (lf 876645))) (node (node (lf 43432789794827) (lf 3326251) (lf 9445777894319919530026) (lf 43432789794827)) (node (lf 12819226795) (lf 7379535378184181071888) (lf 12819226795) (lf 12819226795)) (node (lf 128107132035209) (lf 837769594302578742) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757367775272) (lf 9445669789237164769288) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 83418980840616371656237060) (lf 3490135) (lf 9445795923012080205892) (lf 83418980840616371656237060)) (node (lf 103915996995749) (lf 95660598951964) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412361) (lf 950362884863918092) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958125) (lf 8560172032700990390284) (lf 1958125) (lf 1958125))) (node (node (lf 2080612377) (lf 89619861569552) (lf 2080612377) (lf 2080612377)) (node (lf 138001260109995) (lf 109957605818396) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 1004407181917274154) (lf 1630359) (lf 1630359)) (node (lf 8389615723) (lf 8781415872393642328084) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1597575) (lf 114852675792889672658419772) (lf 9445795896623801139220) (lf 1597575)) (node (lf 1351843) (lf 107214463729692) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 138546787385372) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 1004410481660166204) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900799099506311300) (lf 3350935) (lf 7674692302657953431590) (lf 900799099506311300)) (node (lf 24741897609229) (lf 138546787385411) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 7600959372857044434988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 9003074055346641010738) (lf 7600770206283894702214)) (node (lf 1433773) (lf 900803493189877784) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947140) (lf 1135017065582428232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 6125057699778824273932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671562903) (lf 3260777) (lf 10671562903) (lf 10671562903)) (node (lf 12819292339) (lf 94564442800156) (lf 12819292339) (lf 12819292339)) (node (lf 14027399313) (lf 1004392886789505044) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 8707601871202370748430) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630683653) (lf 9445872513900345131228) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 1026919682631049378) (lf 13087014940) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1099000917376532542) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624500363) (lf 3227925) (lf 9445777892120896274470) (lf 13624500363)) (node (lf 130303739125925) (lf 837748699420655632) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 819750797746552878) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 7674611221371986198536) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3195205) (lf 8781587031169715273788) (lf 79724190736521)) (node (lf 102816485367955) (lf 774702705234247704) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898132676) (lf 139646433427552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 9002758782482003574796) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877001) (lf 3178869) (lf 14563877001) (lf 14563877001)) (node (lf 1491096) (lf 900818886352863260) (lf 1491096) (lf 1491096)) (node (lf 121510330671253) (lf 1004400584444756004) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 8707709957593427836942) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617368583) (lf 141304358953151) (lf 8707718976887310499876) (lf 2617368583)) (node (lf 819750800901554310) (lf 10939727912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216672815) (lf 1134993975838441502) (lf 69823216672815) (lf 69823216672815)) (node (lf 794719) (lf 1099008065611399276) (lf 794719) (lf 794719))) (node (node (lf 112711552868493) (lf 3162407) (lf 7674701312056231444522) (lf 112711552868493)) (node (lf 34637770743823) (lf 79171279978512) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455614661) (lf 6863008549512073887796) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 9445579717244617195528) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 3211601) (lf 8781587032269226901566) (lf 10403094675)) (node (lf 33538661720085) (lf 810734797835190300) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 1044957718224109576) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 7010609501709550452748) (lf 16040943791) (lf 16040943791))) (node (node (lf 33537050976269) (lf 3416479) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528627387) (lf 1144014369366392860) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40133852274697) (lf 8658083937) (lf 9003074047650059616292) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 918836589504331834) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1144019320927797406) (lf 8053850152) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942147) (lf 6124958618387998687240) (lf 942147) (lf 942147))) (node (node (lf 81605370723245044590043146) (lf 3506479) (lf 9445804915917683802154) (lf 81605370723245044590043146)) (node (lf 11745419407) (lf 918813495263854608) (lf 11745419407) (lf 11745419407)) (node (lf 8560262138234951729288) (lf 100063611977782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 9003074032256896827400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516071190661) (lf 3318163) (lf 9445777915210640457808) (lf 99516071190661)) (node (lf 12685058213) (lf 109955994943516) (lf 12685058213) (lf 12685058213)) (node (lf 44535388905489) (lf 950367282910494732) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105583) (lf 8781587004781436207116) (lf 2105583) (lf 2105583))) (node (node (lf 6509813785) (lf 79171279937552) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150619963546) (lf 927853678659469340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288981) (lf 1062965521945559082) (lf 6510288981) (lf 6510288981)) (node (lf 8255332411) (lf 8707664924895688933396) (lf 8255332411) (lf 8255332411)))))) (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 8707709960891962720276) (lf 90119)) (node (lf 6509797401) (lf 107212584484888) (lf 6509797401) (lf 6509797401)) (node (lf 4094124077) (lf 1144026463994478620) (lf 4094124077) (lf 4094124077)) (node (lf 6510288921) (lf 1153044111562899498) (lf 6510288921) (lf 6510288921))) (node (node (lf 79791760605864921497911300) (lf 14167680482238421467232) (lf 6936741474914936373286) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 109964249792584) (lf 102815948431499) (lf 102815948431499)) (node (lf 175930450886716) (lf 1144052852273938472) (lf 175930450886716) (lf 175930450886716)) (node (lf 1876163) (lf 9445372551661757775880) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 3375413) (lf 8707709977384637136946) (lf 87420906365063)) (node (lf 105015105904807) (lf 79172891050000) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772262603) (lf 954865382027067450) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 6936615359831718608908) (lf 16040960235) (lf 16040960235))) (node (node (lf 954846693886673028) (lf 3490145) (lf 9445831958406169002064) (lf 954846693886673028)) (node (lf 16443154581) (lf 8053391388) (lf 16443154581) (lf 16443154581)) (node (lf 12396644407632502259728) (lf 1098994316951322636) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105577) (lf 9445777877827245113356) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1597587) (lf 141304224768189) (lf 7674593222366639472676) (lf 1597587)) (node (lf 29140078370853) (lf 109962102112284) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570745373) (lf 900806791724859422) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810587) (lf 1062972120223285308) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3293449) (lf 9445579733737291612198) (lf 1006739467)) (node (lf 33538124849165) (lf 139651063988344) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853765) (lf 927836087681400876) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3277117) (lf 8707718990081450033212) (lf 1187857)) (node (lf 32439284441139) (lf 1134990677302804504) (lf 32439284441139) (lf 32439284441139)) (node (lf 112713566560397) (lf 1144026463994642508) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 7674584201973245181964) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10671546503) (lf 3244397) (lf 10671546503) (lf 10671546503)) (node (lf 12819292311) (lf 819750793317302300) (lf 12819292311) (lf 12819292311)) (node (lf 1728707) (lf 950367283447365652) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 9445480641351349747726) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13221568645) (lf 9445872510601273245884) (lf 8707664933691781955620) (lf 13221568645)) (node (lf 30239724216359) (lf 139648916504604) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 9371783745845017919518) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1062965523690389572) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217707533) (lf 3391773) (lf 6936777505910978658346) (lf 42334217707533)) (node (lf 12684992653) (lf 79171279880208) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 900815589428756526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 7674647250169005228040) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940489) (lf 3375433) (lf 9445777904215524180028) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 7527172385566955733016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854109071898083468) (lf 950349690455752712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 3375481) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064487979) (lf 98964099989532) (lf 33539064487979) (lf 33539064487979)) (node (lf 9002984002601856041108) (lf 950367284521107492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 8707800029585975410702) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 9445881521099734106302) (lf 9445615761434799013924) (lf 13355786375)) (node (lf 22542605918217) (lf 837765192699297838) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911243935) (lf 1135002771930857512) (lf 105015911243935) (lf 105015911243935)) (node (lf 2089183) (lf 1153052361456877678) (lf 2089183) (lf 2089183))) (node (node (lf 918828891648401546) (lf 3424553) (lf 8560172049193664806954) (lf 918828891648401546)) (node (lf 61026049777679) (lf 6862972500923845558288) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 9297996781644673400884) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3391829) (lf 9445804926912800079934) (lf 1220629)) (node (lf 11363716799950764785700) (lf 927828389891653660) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8781650092566125297806) (lf 950340894631034892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 8781496932788888633356) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421577519247) (lf 3383707) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393259) (lf 102261024309276) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728711) (lf 1153037514224697382) (lf 1728711) (lf 1728711)) (node (lf 13872528070710259515480) (lf 6272640663966070390804) (lf 13872528070710259515480) (lf 13872528070710259515480))))) (node (node (node (node (lf 1138821) (lf 16846315707) (lf 8707745989688981749780) (lf 1138821)) (node (lf 204817) (lf 10939072540) (lf 204817) (lf 204817)) (node (lf 68723570860085) (lf 1135020364117164060) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564270233) (lf 1062965522482430002) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432583) (lf 3187075) (lf 8707628905994274553894) (lf 84122371432583)) (node (lf 6862972516324592599178) (lf 113262784675918) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 7674512142180183867400) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3522869) (lf 8707718984583891894322) (lf 113811198713999)) (node (lf 131403384971407) (lf 711652306021744664) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634004080183119200394) (lf 1144016568389992506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 9445372553860781031436) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813060) (lf 3195235) (lf 9445804950002544263272) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 810742494416699420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858316945) (lf 1004392886386851854) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 9445804899425009385484) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409359877) (lf 141304224719085) (lf 6567806592340562624548) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 113260637044764) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021037) (lf 6862972508620426952734) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826971) (lf 1153037515701092412) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3244301) (lf 9445615762534310641702) (lf 9597722763)) (node (lf 11068532865973856010252) (lf 684626314640162832) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7822338331541218279556) (lf 1135001672419639340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 6936723444023752441864) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973577) (lf 3408193) (lf 8560172059089269456956) (lf 1140973577)) (node (lf 92487031319406406334308386) (lf 6862900447727854010392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 1135020364117311566) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 9002749775282748817420) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677893641) (lf 3162479) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 927837185984806940) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1098994317488193556) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 9445498655749859262478) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074183301) (lf 115457138711704186634616894) (lf 7231970443788607258660) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 86867861594142) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341871) (lf 927828391100006430) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1062965524495695952) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 7231970447087142141994) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 6641539514444890226704) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 954858784957300782) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 7010609499510527197192) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 3391821) (lf 9445804925813288452156) (lf 936828446616682632)) (node (lf 1482805) (lf 927825092565123096) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 950362884595482632) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584176538450182222) (lf 8781415867995595816972) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12550627475) (lf 3473785) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 900819985864507420) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 729111) (lf 1044957720103157796) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 9445777878926756741134) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 9002947946860493013028) (lf 11208417415)) (node (lf 1333088032240467976) (lf 107214061633582) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 140200551833775) (lf 102261024309288) (lf 140200551833775) (lf 140200551833775)) (node (lf 8657838161) (lf 6272523563778688778248) (lf 8657838161) (lf 8657838161))) (node (node (lf 25839664226315) (lf 3244331) (lf 8781587021274110623786) (lf 25839664226315)) (node (lf 11142328850567594852366) (lf 810727105817378832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502109321) (lf 1144013269855109172) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757368004680) (lf 8707800026287440527368) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 8707908145663846449220) (lf 83418980732527781374738436)) (node (lf 12148170917) (lf 1134993975837704220) (lf 12148170917) (lf 12148170917)) (node (lf 44535523156041) (lf 950352989259120652) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773255855) (lf 8707718963693170966540) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 999903581552459918) (lf 3506559) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911211163) (lf 918844280247222300) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 846770194809847850) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 9445480644649884631060) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 70926889558077) (lf 9445669795834234535956) (lf 1138823)) (node (lf 319523) (lf 95668450738204) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 1135023662652096540) (lf 4094074925) (lf 4094074925)) (node (lf 1007699) (lf 1153044112099770418) (lf 1007699) (lf 1007699))) (node (node (lf 110511187370117) (lf 3285391) (lf 8707664934791293583398) (lf 110511187370117)) (node (lf 8633913991695749628042) (lf 10939727968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734412128261) (lf 819749696624312364) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 6272631650169745866760) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 3506487) (lf 9002947954557074407474) (lf 113810124955783)) (node (lf 131404458745999) (lf 810731499300290584) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 9371864833728054919240) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8559955859918876213260) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 3178857) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 918828887084204060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14027432137) (lf 1153037512614084622) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 6272631653468280750094) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 139104664527037) (lf 8560054952304818077732) (lf 2483134469)) (node (lf 99517413499013) (lf 6442737692) (lf 99517413499013) (lf 99517413499013)) (node (lf 138551150198956) (lf 7822230222052832739358) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056395) (lf 1004417078864248894) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3326223) (lf 9445669805729839185958) (lf 11476787339)) (node (lf 15906218155) (lf 783705503086903312) (lf 15906218155) (lf 15906218155)) (node (lf 1630279) (lf 810743596881182766) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9445480638052814864392) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3522881) (lf 9445615774628938547260) (lf 44531361882121)) (node (lf 102816619602099) (lf 9297870665461944008728) (lf 102816619602099) (lf 102816619602099)) (node (lf 121509793800333) (lf 116556286394452) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 8560036924712169029644) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876937) (lf 3309935) (lf 10268876937) (lf 10268876937)) (node (lf 12215287960) (lf 1135002771930857500) (lf 12215287960) (lf 12215287960)) (node (lf 134704738771141) (lf 950352990869733412) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 7010609502809062080526) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1105927) (lf 141304358985967) (lf 8781496945983028166692) (lf 1105927)) (node (lf 100617059360903) (lf 98966985670696) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705591) (lf 86869472444446) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353237) (lf 1062977070374420584) (lf 16980353237) (lf 16980353237))) (node (node (lf 112709673787531) (lf 3260709) (lf 8781496949281563050026) (lf 112709673787531)) (node (lf 34637770743847) (lf 900799095143464976) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135164195684672269221896) (lf 1135002771931463726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 8707709954294892953608) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 3457359) (lf 9445615775728450175038) (lf 3422740499)) (node (lf 29140480991253) (lf 86864103194652) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 950373879711924232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538181550126) (lf 8560090967907697573900) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559987) (lf 100062001020956) (lf 105016045559987) (lf 105016045559987)) (node (lf 581655) (lf 1099000915631702052) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 6272631656766815633428) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 22541129293831) (lf 8658083965) (lf 9003056033251550101540) (lf 22541129293831)) (node (lf 32438747488267) (lf 107214598307894) (lf 32438747488267) (lf 32438747488267)) (node (lf 1144019321196298414) (lf 109957605818408) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 942181) (lf 8559919828922833928200) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3457325) (lf 8781713122063677227050) (lf 43433863667727)) (node (lf 11745452175) (lf 837748701971038224) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769540) (lf 9371783759039157452854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757233557544) (lf 8707908112678497615880) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 99516071190675) (lf 3359067) (lf 9445804930211334963268) (lf 99516071190675)) (node (lf 134702859460787) (lf 98959536488476) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523123217) (lf 1004406080392364044) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248936169) (lf 9445615748240659480588) (lf 17248936169) (lf 17248936169))) (node (node (lf 253981) (lf 79169333723152) (lf 253981) (lf 253981)) (node (lf 7010609527555859234970) (lf 109959216431132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 9445498659048394145812) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204363) (lf 114852675792889672658288700) (lf 9445804903823055896596) (lf 1204363)) (node (lf 1368227) (lf 100066497314844) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 139646433230876) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 950373883201585212) (lf 1827037) (lf 1827037))) (node (node (lf 900803497552822404) (lf 3514795) (lf 8560136018197622521894) (lf 900803497552822404)) (node (lf 59926403964965) (lf 138551552344160) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 900814489917128748) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 7600842263877932630150) (lf 3473723) (lf 9445795913116475555890) (lf 7600842263877932630150)) (node (lf 1433745) (lf 918817891967795224) (lf 1433745) (lf 1433745)) (node (lf 100344237589254090412032012) (lf 1144024264971386952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 6272631652368769122316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 3309929) (lf 10268893319) (lf 10268893319)) (node (lf 12282388647) (lf 94566053412892) (lf 12282388647) (lf 12282388647)) (node (lf 941365585509941392) (lf 950352989795991572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 9445872513900345131196) (lf 9445498667844487168036) (lf 4630814725)) (node (lf 1026915284114751620) (lf 10939727900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1153037515835310142) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3277077) (lf 8781713119864653971494) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 900799095143366672) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512007) (lf 837765194645454894) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956877) (lf 3227973) (lf 9002947960054632546364) (lf 9731956877)) (node (lf 133603213615283) (lf 6715398552731947221016) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117504253868195217548) (lf 1144052852273938528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 9445480640251838119948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 972861642219094152) (lf 3195253) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1474712) (lf 918833285130780700) (lf 1474712) (lf 1474712)) (node (lf 134704470204565) (lf 950362886474530852) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 8781496933888400261134) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4765048839) (lf 141304358887615) (lf 9445588739837034741796) (lf 4765048839)) (node (lf 1035927981531652258) (lf 13087211560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216607263) (lf 94564442800168) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 1099008066416705644) (lf 778319) (lf 778319))) (node (node (lf 112711552835717) (lf 3211559) (lf 8560145027595900534826) (lf 112711552835717)) (node (lf 61027123585067) (lf 1134986279256391696) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147973) (lf 819754094670823476) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 7231979435594699227144) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3244369) (lf 9002947961154144174142) (lf 12013707411)) (node (lf 64325524299813) (lf 819741997224149020) (lf 64325524299813) (lf 64325524299813)) (node (lf 113813078204559) (lf 1062965519663857672) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 7231970430594467725324) (lf 17114718439) (lf 17114718439))) (node (node (lf 85837127663780156267462668) (lf 3441021) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 900822184887795740) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827033) (lf 1004406082137194534) (lf 1827033) (lf 1827033)) (node (lf 1144050111280365750) (lf 8560027921910960783380) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 40134926016521) (lf 70926889590881) (lf 9445795905419894161444) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 102265520914490) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 516157) (lf 138546787385384) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 6936615357632695353352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81605370723245044590043142) (lf 3162419) (lf 9445831937515448074282) (lf 81605370723245044590043142)) (node (lf 16040452263) (lf 9371864802941729341456) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443769480) (lf 1135007169977778230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 9445795890026731372552) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3375457) (lf 8781713142954398154832) (lf 117108257235077)) (node (lf 12685058197) (lf 112155286634524) (lf 12685058197) (lf 12685058197)) (node (lf 53331750395921) (lf 950373879980359692) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958097) (lf 9445669791436188024844) (lf 1958097) (lf 1958097))) (node (node (lf 253969) (lf 89619862126608) (lf 253969) (lf 253969)) (node (lf 9224218816401005428890) (lf 954875276826345500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 1062972119015325738) (lf 5973385289) (lf 5973385289)) (node (lf 8255266875) (lf 9002812830075578630164) (lf 8255266875) (lf 8255266875)))))))
set_option maxRecDepth 524288 in
private def p39820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c21c8e9f042a19dc77986bd24ae4664339824f07220e4c76382230f2e466c3e18347085e2c1292bc4391d3e495613492518f023bb2398c60b0bf119de21c87311d3d0cbe46884391d3e00dc77092571dda0cbc7638677069e4952398c35f0e230b2476946778db6087c21c8e9f042a08d434f86ad0d621acc7778ef31dce1e5c24687310d390cbe92b8eed0db6087c46884391d3e00dc10a83cd24a208d433b86ad0d621acc19783331dde3bcc773839102a6098c747800d0e7a1c42928d2571dda1b6c4d1893b08723a7c1a7835106ae0d647698e8f1de61adc37e84c924b23b9c92885bf0e7a1f2c77788130e061ab4391525988723a7c01b84890d66486c24d8eef0b5a20dc3e552579346234421c8e9f006e08543538235249e0b247778703069e1c9490d85111dce49447639255873e0ee2929c07104c5494621c8e9f06ae0d647478ef300a21c42927c34f043e10e474f8ed3160a0d441af8ec71de60e7c3cb919a933727144cd524d83a2073c01448ad93ae22b2925ceef2493206c394524793ce271a922c8ef11c2475a446c88d0015490e0e783faa4831e5c779523f82da06b41dd523d8e2a18f291dc9c5134d48e641d882d233d48de2d685af1dce48d62468539096948ce24486af0b5e1272918c5350a4a18f2911c37d244523fe4ea88fea45f0e741dc522d8c6e150a915c7b502e6270e44d89c2908f1c0436687230cfe268c4ea898c907f20fc3128846a453123425a522780e217e2912c9b51381488e10e804b059a08ea90dc703043202ac28d921aa44301ac130521f84ba097c00b868b052d4876362821d070a08f290dd1db04fd227644e89aca433275446e5217843a014c3638240a42b1aa424480390a3612743d78728a427268c392521184a2017474048e1912a23828f2d1e51d79483e381827ca41b1314014488f8f2e1f0a21cc88f0871482e4eb88ec8a8f08741799209047e1a043418546a413003400782610d160a4a903c2f305210cb60a9832ca3bf1c143818ef10eea3bba481c2d723be3af244bc8971205477e16a82e505c6477a902d1f71155480e24680530d8e12c2460c48d00a61b1c259489b913623028fbc9d511d5478e32a853c8a8f098400b82928a83151c3118540911f087416282c105860ac47778ed31cea3af48fb91e31dce1b1c4478240a40314242a1488fa3c63b9c36382c51dde0b0476982c31cea0ac475e91f70e060a641a783831d1e223c1b78ec6a3ff034c8fec9ab116325f4458488f806a077424680ab04320f1c0a9828111d6223c45588bb01a605cc28885ad0969478e1618e7505623af405582c51dde1c0c10c82c11da60a64355851b0072478c8fe8ec7078e0a04475888f1156268c069872903ba206c747838d1de547f601c848906f20dec7478ef303ba16bc069849d23f722bc8fcc9c5127d478e1618e7500720b14777851b0d5612241608ed305623af48fb80ab0e06086414c821d04821a143628ef310361ca44d189a7111e2254475893f050212741e083c70b5e3b1c8f18e8ea3ef02ac381821905320874008802b00a608dc0278ee71d1e1224355851b03ba034c45588af111e2254475893f050212741e083c70b5e3b1c77989bd8f2e0d2a21cc21d23e63b9c4de800f0056012c0278e751d1e10e411e834f06de0e141be8ec71de63b4c10d81530f2216bc0ee81731176223c47f833307820f1c1e18ebd1dc247d617a828e8873013c747804b1cea00ac008800f0912087434186850d3e1aec36086c504723bb47778ef30a3616bc24e893b127e223c44a88dd11d6263445789a723ea3af410c870301560a9414080d30e520f040ee881308723b4a8fac29305aa0be417b82f31de23a0475887010d9a017410b867f04aa1e441c883491d8d26f68f98ee7043a08ec11f834f07060dbc1c2837d0d061a7c3608e8f1d8e3bcc7698eef02a616bc10d879110361ed44de888f11fe0ccc1e083c707863af477082f5052147ce10e80530d8e08fa8f8c2c323df012c07051ed934e47ae4e288d4a3d31ab401d8234a3cf1c5c05e8294a3cb0f7c76951e382be0d2a8f0c895132219fa8efce811de2477605b87130525476e39291d991d627544d151d78432017416c8250919b279c46641238d7e20f2090c121002e048a582ce9f1da60d747474aef95de2c143d78b0ca3ab016c3678250a3a71e5c35b87c0a3a302e431e51cf939627344984e93939e25364dd894c9d133a2474983571d4d3a261ad83591d11473633291c2a39702cc15a80e09af713b426f85f89af335e46bd85f8a3931c5414951c79022203c34e51c5a35607cc280c1cb005113ee28085e109f51c4624685bf0d8612d2387c7110e1e18f24acc9810def27744b346f58dee19cc37a48c992d22734464451f8a06147a44fc89f12b1470e25d8568a383203443551bf900e21128dec5050a7946ee33387db101a21bc8dcc30f07f946de3898296a36b1f6c23d51b3838610341e951b18e2e18f24aec4cf093216241fcc93d13ae25721fbc3f90c760fda8d7c7030e4546b636687050ea546ae0d181c903e546a68d48be7080e2e728d4c409083a32628d3c1cd03d9469621f91a3864e0e628d0c327080a0da259acb3518ae07ec5a84b358422080c59a519f816202d431e519d84320b7c1e2827ca337057c1a45199842a08c28cbc04901c5) (ReplayFast.packedGroup 6 0x10e474f834f06be49041a4432f856e3af41658e75015610e474f803705920a649284005800a05cc1ef8ed307d20cba240d21911a10cbe770878309023bd2002d1df02e6088c21c8e9f1aae3af4002800d001e0cbc14d829d1da639d41b683d7009a01241a48ee11dce3a3c34286930f2e22543a28ef310760d8c2d780e70b920c7c65a432f800a00ac0068ebd02e60f04111886708723a7c10a87810eea3bb4778924f0e0a23444ea88eb04fa0b5416d832e90cf477c0b9822308723a7c1b683d706923b84342868d0d261e6c13187451d6220cc3c087751dea219c7768ef1109609a463040059d7a477c0b9822308723a7c6ab8d5924d2005c002836d07ae0d2477086850d1a1a4c3cd889504c61d1441d883324721dd431e8ef510ce39d477880b910960a7418c8c8c800b49a40528ebd02e60f0411184391d3e0854769829b0f021dd47768ef10d4e1c14366828111de271446a8991249e001401d867f1d1e1e3c1b8919aa49f10e474f86a7042a493a934cebd24d203a473a5269a4d205cc1e080ab08723a7c01b8ed30536494610a87810eea3bb477892510e0a0a0447789c511aa493e11a8231249e3222934c173078210e474f821507ae3b843c087830eea3bb477a8ef101d2212c366870505be39d43a8829d137209f449588f48a7714a429d863ca4a310e474f86a724a1499e25e84fea3bf05cc19e83b8991309a47584b058592270641b843a920710e474f8215046a23444ea88eb241e09f413d8eef0e0a02b41648ef11d020c14644489585aa0b5c197c25d1d6105ce11184391d3e08540b98895065e0d1c1a286850d321e3c3cb801102be3bcc74786b100760d8c11a88d511ae27144da89a71382240c7698433086a0acc16488131d7a3bbc3da87030b5a16bc39491df1dcd240e21c8e9f02e6088c19783470f2e3bcc1a2815f1d1e0d8c44a82150d6200ec11a88d7136a22fc0b1815112060eec0ee81ad1cea2c140b8432f912a05cc21c8e9f042a0e741cf8ee11d62498c21982c705660b2473a8ebd1dde0b5c38180ab065e49968fb827e8cef0efc3e187c70cae19da931c39d24c33b8423f8ed298d731ac2048b76a4bf057c92ec049030919de30686770b85496e3bc87810f0e3bc47778ef50da21c04172923f90961d42481c89502e6088c21c8e9f042a0d1c1a2879702a2057c7798e8f0d6200ec1b1823511ae26d445f923e912b05cc11184391d3e0a6444a8ebd0536240a44ac299112a240e2198ed2912b10e474f82a70552225473a4173844610e474f836d1da605cc153829b055239d475e88959dde1bfe059870d242905ce21c8e9f06e63bcc35883711d1e00ec1b68ed3069e088c10a823511a2275446e88eb112a1bfc0b9834d07220e741cf8ee11d62496475e82b50166485414789030e260bdc7788e810da2017412a525985ae0f1413e827b0cf2001c12a417388723a7c10a86b1069e00ec11a88d7136a22fc111815102c62c140eb8172960b009c008801f1aae35642d685af1dce49645828ebca4b30ad490a91e70d061c5425a85370c792c162d78ee708723a7c10a86b1007608d446a89c5134e2c1435f8eef246f206c8d74b058b5e3b9c2d68027002210e474f86b1096a48dc2888eef10361c1e38187288dff225421c8e9f042a0dcc77986b1069e0dc4747803b046a23544e289a711a22754475836d1da61c1c75886ff04d22c12908c6d70d39477e28884b48e0f088c1cf834d0032097417f82fb05e63bc477087111d791bfe73a83711d1e0db476981dd112a10e474f821506e63bcc358834f007608d446a89c5115e269c46889d511ba1bfc38391df0d9e2c165828eeca3bf088c21c8e9f042a477c14b801f016e0d34740839100ba094a8efc4391d3e085416a82f724211c1e73a88eb08723a7c10a8ebd0156032c093870723be09fa925c7751de11c1e75e843905aa0b6c77883230eea0b4a37fce7506e23a3c1b68ed303ba225421c8e9f042a0dcc77986b1069e00ec11a88d7136a22fc46a89c5115e269c46889d511d6237437f924b0a224964065812724b63af413f82d505b63bc438382d30645496e37f84391d3e1ac43868eef10361c8a92cc6950d0610e474f803b044608540038009015605cc75e85ad0b5e1c4c7738ef1096a1b44008825307220d32925c6ff08723a7c35880d301563af4386924aa42b0ad414a4895869e0dc4747836d1da60dcc779921508723a7c10a86b1007608d446a89c5134e2c1477687e11dea1df43c18894a4af12fc01452158f1e10e474f82150d6200ec11a88d7136a27043d9881710363bd43c18eeea33b02ac0694b0588723a7c35887790f0222567788eef10360e4a448c4890b5e126a388c705233919ce1b684391d3e1ac4779879708723a7c34f86ad1dde20dc3e143938e021c8a197c0ab08723a7c7708215065e09fc13d8703078a1c44777432f91a210e474f8037042a0cbc11a86ad0d4e4944777432f91de2254480832f1d6223b444888df134624ec46884391d3e00dc7708d571ab20d3c1c98eef0e061ab48cc82691dda19cc779835906c648547638e8f1dce1ae41dc83bf07420e8c0dd86779af617e436c86fc8ce73ac421c8e9f11a200dc356919904d23bb41a789a30d6e0ee41df81a10ce63b1c1d983570fae3a3c90d87c70b7e3b9a339c6b70f2e1f0c40991ae8727)) (q (ReplayFast.packedGroup 6 0x276e96389daa3bb493c49751bb901a11940e692d507fa46ec8ee52d7a57a1f9a96ac669035207340f952d38cae2112968c5050c794b3e31c8544a59b05e401452cb8f6e1a72964c17d00514b1e4ee89c89197232c4c489e0a58b1fdc3d492c3881e207a960c6250c4e0fea91cc669247135662328d58a57f183494152718c4e187c93852bd8dee272295dc095011e00a295cc7ad0fcd4ade3e79236a56b0e64489c3d312264ace4ee891aa563168424a85b09223279c488476b8ed64aaa957c7e7248f491c48852ada4d2271a4b8c9e712e2176a955c7d50fb21a722e2c60d0b8924de49c8936a55327b44abc9bb12ad4a9e39c859b0a854a963df8657108146ce3d487e6a3471f448d14157872e0e6c0ab833298bf0c9c8d94b7396e6083462f52a38cd211ac8d352a18302171294fc5a90c794a768cf8028a53716542b452998d7608f294bc63b10814a561af904a922b273448a529393ce4a42779cef313c94a464968486a51f1d942b1528d9016202434e528b8092061400f80e8a51316a4404879ea50f199c406846b10dd4a160868564a507169432a85c4a50316942e2527f893e170293ec5a50b81261e4c489868147199c239876710d90286050800d01451db63b5876d0d3949ee19b83f6a4f31fdc205881ea4ef0c9c8805275866e0fea939c7590ebe1a72938c1a903d949be0e5810103d5259e8fa8966a4db1c34149526b92fe49a64f389e4a4c7201c930c6590e72210a773c4211dcd496e33087d30896213a92ac2590765494e3e9844b246d494625d84fea49f27744ed524193be49042da496992d2207c4e689dea497259c4ee8948a48327344b4523988c606a48d352378cc21fc443b8ee7109e276c8fac9dd13d1479636a8864919f262446748c793ba231a8efc98713122742779c9e712593b9e43b87f1103d3ac60ce91a69d1f072c0f64231807e08c2740c655093e170a46ec08711ba27544504d7b8dca1b8c2fc4d59901a32d63ed8868992b1a8c3f086f098c3087c372925284f7087c1dc83ad0bf21b9413d46978d2e1a2c0328260935b012407449918092467c0704927850a10ea492c6c30b7e1f2a481c6b91af61bf2476c12b01990fae09f80e085a30b441f548eb817618f246ac2f50e1a0a42075c0b323e9039e073800f01d52256386920690cf1b0c3e147118e0a0b84056827e8cef0bf436d92208ce701a42fc43f3936a249a1f1c0ad05b209fa197c22305f60ebc12f427b80e209820b9c0b7065d00160b99263000905ce002839f1d620e74770817306820d0c1d183a1066e0f0411184391d3e08546ab8d590ce60f7c1f183e11d7a0b5c1f9827b1dde1c0c90788ef11ea271449588d5135a1c4473a82c710ce19dc024843b01d2063432b919e8cef10e474f82151aae3564747803b23d20d8c1188ef304d23bb435b867690cf0b1c2888729102610ea388c4391d3e08547708eb105ae483c47689d7136223bc4e288d5006e08c4134925b1dd909ee21c8e9f042a355c6ac82c90e22219c73a803718c209ec47789c511aa495411848678a760faa388c4391d3e3a3c582803b1de60d8c48143f3800a0e74770817307be3af419b84391d3e0a6414f8eef087620cc2418ef487d701240749239087500160b984391d3e001477783eb05520a7c8f243eb87d63b4c1b683b887d710e474f83eb1cea00dc0028eef23be323477986b102e60f0410a8867103608d446a89c5124a26421f5c0051dde10e474f91df191a3bcc3588173078208541f582c7056a3b4c75e886710361c0c1f9823511a223544ea89c511d6269c49282810e5210a405280ad0a223a0409f80e30092075c74743f388723a7c01d8e8f06e20ee21f5c0051dde477c6468ef302e6088c21c8e9f1aae35641f5802b007e00ec7738e8f091a0dc48cd86850f3a0fcc76988671036325442286590cae12d21f9c37107c210ec0c6865707db18f48cf83f287d7477c6468ef3044610e474f8d571ab20fac1f6834f10ce0d8c1a48ed31d1e1e74024818d030a10ec0dd86570c7a467c2e083f38a4e03a21f6c4391d3e477c6468ef30d6205cc10a823507da3af41ef83e924c10fb646a89c5134e23444ea88eb000a3bbc21c8e9f23be323477986b102e60f041118215241e225477083d7246e3b4a1f5c0051dde10e474f91df191a3bcc35881730782088c10a83e107e60fac7698ebd1dc2219c3818895046a09f48fb88d0800b10e474f91df191a3bcc35881730782088c10a83ed000a07441f083f3039a0fac7698ebd1dc2219c14d8895196a08d446889d511d61c4413d8ef1015602b473a8e81059604fc18280e1001a046a65ac4391d3e00ac01f80371dce39d429c82cb01d1323611183730f2e0d2244ac2dd05ae2254740806b1d610fb68ef8173044610e474f82150f3a0f8c1fa83ed06923b4c75e8ee1069e0dc41b9829b1d1e3bcc01d86b1046a23444ea88eb0e22492a002d1df02e6088c21c8e9f1aae35640028511246214ec7738e750d6600fc6308cb5191a0764769836d05921ce421d494392fa250a65ac4391d3e0a7415391e4991b0f0411184391d3e085406988af115627144ea88d511d608d41a7886706923b4c34683df07ae3af4770827b05aa0b5c12f8eb098c3029405580a71d7a3a0415b870d065f0bdc149400582e60f0419780049323076421448678446) (q (ReplayFast.packedGroup 6 0x253a484c9dd1211230e4f388c29233279c48c48f993ce23e2495c92b137125ee49589a092c724ac4b14945925625120e3c97d038d25864be8960916b25f445a48a792fa229a45fc9b5117d25de4ea8976911b2754446497993aa26ba33fc9930cfd25de4c6867e92eb265433f4973931e19fa30ec97b0c39230e4bb861c917325e430e45db92e6176a449c9750bb5071e46181c682b322e40ac400b9126002a932c2a30e06086440c91af24ca268a9a8c6cf04a7085c129416186e61e5c0b083a1069149fe305865524fd4c760ce81ec90a7198442945c18cae17028f2c66723c94bb6307931ca38716448e1523390024bb2747c6691d1d488601e92328e2308643884173844205ca8e4c21f244126f611189bca38308848e451b78cce4702763c221236d090e10e82428483087412044ad891a12b2259c48d09651e7e2d4879e82cb16ac0b2423d843a08f211fc21d047d08ee10e823a84c7087c1314265843e0992147c221051d098610f826084bf087c12f425d843e09722e4c5a50b91170e2d285c28b8f16942e3450f8922143a257c48d095d12c624684b08acb19942b244c7891e131a14bc221052d0a461108290852b088414a429384420a4a2b3c6650acd158e33285628ad319942b4456b8cca15aa437c66710dd2196333886490d7199c4354e9f88723a7a002c0051d8d0d2e111834a869b088c1a6434984460d221a2c22306890d1e1118346a337088c8cd41f18cd207c20f5c66903d507b633481ec90d3199c434486d8cce21b296ac46325a94a263ea92888dff088437f4677843e19da8f3c22123cd151e1588546a35719a48d5534f833606fa984c57d26114d36023809aa69706a423681f38cd207ca9a4c4bd0bf14d1e91c83b6a68b12ec2c984fea68714142a15341a47600a299fc10b039a119c0f7c66903dd4ab695687e6a67b010404d533b88e249c299cc193073517062d287bb0b8147963ec91e4a66f1eec3db9272a66b1cb495553338dae1bf2937c665097617e2920c26b204948ee334926e884b1ebc212493fa47624fa212c5a10ca6109440f816b24814cc692584d4a65f04040838028a65b167404c932b837e17d427f53278c0a21fc99353298fa21f9a993d2c7103d4c964e487e2a39f473c2435299843a4a62991c937090d4c6630486ed0fd54a8640288030d394a4e2c7853ca377189c31d8844a15724c44a5c9cd1295251e39a90aa896b12d49508b73237612d4949820d25ca222440085e30bbe21943b287470bf6183464f8cad14c629946548ca70dda197c25c9319194a15bc28184950aa6251c26a53199112200432c9322a5274a4c950c60f25c94a4e1069319193d12d697284b525d542ae396869c896b46ec8559293111208345328801196a08249928ae30132167498e83b925420dfc0be8387107e1cd43c084b509f54c760ce92e7813206fa8e1c76923854a4e94992e6a5d707dc9755293841a32648d48cb10cc21fec222887b0f9e213c4f2d29313c942ae10690ab193d4c6e2b78ca4a593200423992eca1574c6c44488010cce2dcc8dd820d03ee08246158ae3235232b40ce8cb5260a1bb46539325194a15bc98e85e90be61f6496490aaa64b222440086590e72498441e838108654b260ce8a6514c60c7c12f814503d607240e592c8a63f06fc85ac37f086542ae64b8a6316e60c7c645825f048e42c484e86fd0d721adc219837f0b8e42ac85a8feb0b5e32a298ec889194e200465a8c9714ca298c3338b7310ca028c3af8c8b04be091c98e877f263e15bc65293238e72498441e843326431ee43de9272a63f1de4858531d8c42189c2fc81eb00da131a98dc20d193e2dcc8dd9319993232b465886ed0c1221ec98bc7cf0ff6111498ac7eb138e4c4e4f3866113ca213a480c9c5120147d63fd866108ae1f4c427491ba3ea246a988c7fb08ae317a987c1c90a014c36333876510ca21ac2f987db08ea043c94d52858cd212ec2c99284a6171f443f553098dda01fc24a84daa5934aec0df807325920ee2983c60d254132d6334847119694c163348765021a21942f9929a928f254c4a351c38cd2470a981c0db0051470e08c91c28b6716842d944d9897213628ddc1f723752266005897d11314bfe40392fea5431efc95045c58b4a195c2e2530183a2142431e52ff88d24bb26acc6671ab14bf60df81a107714a3e25d928e9d6b17d40df496d931225b2752cef91d4a09a475a495393ce254a93ac807085a49d297dc04101c149b6110926ca5e3117497051bba3764baa976c66725e146ee97691baa5f30e6c488892ca5ef173c2e6839aa5eb1684300816b0f5a19342da527f8b4a49fa740c5a51d014bce376860900fe12e42bb84d8a5cb083497252f191121d9c43552eda4724bb2977c6590e7220f2976c42d07714b7632c883ca3774b74975880708d607341fd822323763ac41de45c1894a17028ddc7db23764a1a758c46b0cce3ac296ed2dd25cd4bae1068c2aa5d319a475851a78cd2469a973c20d19594b961028b3ca5c7428428c8f32a543169432b92a0a5bb4b741068cb0a5bb2dcc3e7887b25b94b86123839aa5bf16448e652dd8cc20824106820518562b8c59e8669039a48e40ce8eb103d6325c21e846701da04346458ca7048e1d3442982f113da23ee4dd88faa5b71ce432c8844a5b3169495052c78fce) (ReplayFast.packedGroup 6 0x1972089c117022600a2a24c04d288f02bc0715361a6c21bcaa22c04f0b91510e02780530b85483e421920f1081510635e87c2a87f1f0c36185c2a87b4a849d7543b8ece21b443585e30fb218942e192810d864a32132cd7b04c950e62fa81a70aca50de2868028a86b15a42b385f50c7207ca740c60b1d011c2e385850ea867182c27f535b809201342e148558e9a12e4281935b10a94cbea0f932ea8634a84421520f90024cd4907532fa65e1406a0f81f103de069c28051678e9a459aa17d2ab10d94fde02593f6a85b1fdc40f542b815e047a3b5c8690ed621aa998c685068d253e379894992f6236a28fc4b9266213544a4894f03aa147aa14c7fb2625509e31b853ca84b07340f754238b3213ea084c4c302121592a10c6930f8d4fa63e793e8a83f07240d181eca77b4ef424c541d983a21cc60f529b83924a6aa0dc7e713b6208aa0cc659121b1d0c421440d8f5a4bd40b5840d064e2432a0bc6f3010e4c46453899e92374c4448d91f4a82b010407145578a06155aa09c73b1085504640383faa6ab069c9aa4455864e115448991a2a81f1f443e78bdc93a327443f5540d8e7620fa8d1c19708aa468aa05c87f0c8a4b1aa04c80b10dd501e2da890d921a0da2a02d1eb115d4b1e3d492c6a8071b14121540180a248a29ffc6490b691b5e36c86d70bf10c5e18b8564a7fb19042da4317862e158a9fdc6c50f8d4fe695093df8d6e4f7a9f4c87927e94a569f493f9252a44329fcc35506b2416a9f4d08327d24542989d3130cb94fde36082cf04854fd632092d695e31eb457853f38f524ab63f892ad0cc14fc63f391dfa3be19729f7c7cf0fa234029f6c00f05250afe15f926ca7d702cc3418292a7d30d44890496d850a0ff2486c96d12194b1e96392c4a7cf1ef441f53e58ece21b29f1c73923794c4e989897e831f196439c853c8313063c0088188a7c31e9c3f353df8d6a20fa9eec1190ad510963f88424a7b725dc49d53d98e260c2c14953d78ff6116433053d581660a4a9e9c76927a316342b3533d80ca4cf29e7c04724514f36248863ca7971d9c8db53c98eca158a9e3c7af25854f169468864a787012c12153c18f9e1f9a961c7f7258525d64ba894309314efe40683faa77b251446d53bb8d7e12c29dcc1cb022607aa9dbc4c70bf1274644989d0a76b1a343e153b38d8612b2491c3d31246278a9d8c5090a894ebe3ca87c2a75b1ce439a84b0a75702bc07053a9901a21ba9d3c5f309fd4e9625d8562a66b1cd499a53a38bc617dc0df53a1809a12ba9cfc6390a854e76026939b8d8612ca9ccc4b924114d5e32085fd0af612549ab539789661afc2a1539583e60456088811500514e4e376930aa723201c2168844a37b16348de521392ee484a1a1c3430f3d4cb63e9932ca71f1b1c914498592ae26129c6c47103d94e2e39c85970a7a18dc42252d7a5ae16d29c4c04d09614d9e2c89366a70f18dc2a253858fb611c4437538388d64dfa9c0c01903094dfe4068868a6fb4a8431e537b8bb21f9a9bcc047008215029bbc04901c10cee3eb833b0f3d4dd630c884ca6e70a2c1fe53718d3a4dbe285875b0ac54db638086a10de61c949b5c98d13314da60e681f2a6131a343e044db89b6492e92585b0834b069498445618e1e15842875367897615929b2c5090a7d4d8e25c8554a6c325cc4cc535f808e12ba4f3c5070c7906ae0d589e692b325642d8482d905a18f29aec97d0fd54d6e9548552a6b324448d153578b661bdc4c0865ca663192424a93310b654d560d18028a6a71f3c996c7f10cc14c9e31c856aa61b07ac0e68476a6130ce40b253058d8612c295ed2bd0b611f2e28285628ab312e42ac47c58f961a143e252f18d4e466294dc1a302c90f2e1e588c2a51f20044354899913225d292cc6b90961487e32987f7082a207a3f1d21f0fc522ee44688baa47f014c3638242a43f175426a521b8eca48564008864a41f4cdc43252098a06154a903c051096147a635c84aca3ab142401451c5897613da773c043008e170a033c0670bf12c1602785c693cf069401449dd87022c124aec48912b9275e322932693ab4c1498649cd842e49624e5c66923892716307932c937f17fc98449bb8fa64bc24dcc6cd247d26d6152921a935f164494749a58cca4a6a118c6b3046126863298ee6912b087c44a49958442487a1c9c6a1072503ae15a80ea91ab088446a43e384424852196c21707c5086e10d832c932709ac8ea49898432483a49cc2212411213e10f92068ce308548f4424d842e093219ac21b06690cc610d83308667086c1994251842e094212ac21704a9093e10b824e84ff086413f428184320a0213ec21904f90a0e10c82828933122424c449b8912126a24ec489093908be10a822e846b085411a45558cbe15522dac5a10b6916c62d085b08cbb197433846618cc2213a0f2c66303c921463308850909b198442648558cc221522adc65f0ab5156632f85588aa7197c2a945578cbe155a119c215046508b610a822c924724e4491490f9272243a30ec9890c39224e4c488928017271400548bd938a22f2452c9c5114925ce4eb8972931f275c4df493d93ae24f2469c9d711a526364eb89a492a326ec4a848f7937623da474c9bb11d1176e4e685da91cf2734473497d939a272a485c9cd121522e64ee88b882b327740ac494f93ba)))) (q (q (ReplayFast.packedGroup 6 0x199c33488771106307c6f0c1f718b517be6d1837d0f0617bc6ed8de1085a536a6f0cda306fa17bc4828dc5186b0f2c33386692a4917be6d189050c3e0dfc1c085df25020db4a8c834f0bda17bc2f88c35086e204ca6e88d5112a35e46d28e0b1c7a378401b81d502a61ac43c8922b29ea16bc13382691c6a354ca518e38a9bb24141e58b3d0cce19a4a6e9525863e11eaa6ec5ed0bde17c42ef8d79053a37d261acda30f06241459e842d186a0f64a6d8e1c986b536c72049059b460dfc1c0836d06fa2cf41a78669090653746ed8db31c2e39ac6c58e1d03aa00d40a98791055630d473183c129760ccc6cc890503c6226c5b5821102d953766d18b3d0cce1e0ca6e8d71186a10b44454c35887a30d46d154dd9b461e0c21e837d167a35ac6e982a51b7253742168c35986a53bc1799524840f17b42f785f10bbe081c6bc4d71aa8a35c414f8d84aa8b0a741558dfe9c4735ac6dc82a51ba53876703829d1b15368e70e8b3d1aee368c6e0829d1be22d4c333866929ea551470c82f508fa0e943c08ddf04d2388aaa2ce1d167a368c6bb8b5309061e0c7194e2b840a08345994e1d9b462cf42428e1d1ad6362c15487831b0938765a982a70f06376a6d1cb3d1b4635dc20e95449b47187ca8c86690bbe551c1c183852502368c71591f303aa38742d78b690406304aaa3c1d92a8b2cf420f862f2a3218b4333866906de0e14aa281fb040646a459183fb07fe0ed417a847caa8b187c316866916de2104aa1c78310892cf6a8c954296572cf4595821118552cf60fd82031679550e33492eb2a832d641018b9caa7f0e94a9ec6db04bd54ee3c88332aa3700dc25a951aaa730aac7314c85990a21ec43e8c7c990b199c6408885190954de35d9532aa6b0c1c23e5533808a08fa5a9cb5305560a9c713553192f2265aa97c8d92a5b229c041552b810e229c46c4b539b820ab46e94207855638ea0fec1fb16b107d60fe866903ea31641038b3683eb07d40fc8b52aa5307ec5b5551ba9da08d2a6dc66729b6546c44188771a79549e39d8844aa4b17bc2f8952386da0eca4dac6ab1369548636d806504c5547e381827eaa27544ca87d50f1865544e0fb951283fb19a45938b6f03fa3072a8ec901134d546e33394db1a8221f469d551986420f2a8ecd1af23b21c42a8bc6e104bd2cb61748b2caa2b01ac12e54dd8cce222a61ad4dd1869544e1018bb299871c043924c358cce19a461a8cc308a230ba61ac6670cd2110c2228c34aa2315348d64b2d8cd22cb2a87c20d16b5543643a950b90e63342a75c6db29d554260328260aa0f019412e550580ca540e36d8260aa0318b430f9412a9ff53fc43a887318f953fe641887918fd53ee24094d0879719a4a7d43c987920f2aa7dd4f729f653f6106820915a153eea7b866929f32dac1098ab0a9ef07fc0fb8203158d53d633494f3a9ce53a23d9c6b10f221ecaa77c66929de53c6228844b088a30faa77c6670cd253bc67b8443188553be3338669087e112462354eda80a032aa75c261003a1a72a74cb57041a30a2a73c1f704062e12a72c1d50195538e02d94cca9c31b8413054df85ba02b413f54dd8cce19a4227844d0882311a129c05b04a5536e333887b29b322144408d3ea9af1b3437954d5824e038aa69c3a508f9534602e82e72999533e38088190e4553363688250a99702dc76354c984a2531e37994c592f623921cbc6e123910e561cb85d90729530e05b83090525530601c849923f60332a5fc031233152f6038806b0ac952ee38682b702e552e635694b3296f47b439254b58d9a1a9c4a794b3806e4662a58c4eb240552be4a288a8a95b1d3442854ab897215d42aa54a98f2e0d22a23c041027a511aa53c7610982158aa52c6550a0a163439b84a90a794d4e4399352a6fb19649be54a389e21ae402384b2a943180c2ba865ca93f180ca4ec6450cb9211e35088468fd31f4437687e88b9727b44f78957130e154c2e5865ca937183404a817f037d526602386b909e212c2a4bc6ed16e5525632b86592451524e35f86c3107d524636283850f8d523e38993d4a12b3d5c8cd8f169d933b2413682691d593b2684a82671d915236021809e965b078c6198b2d040e2d6aa45d48b20a20a747b0548b85420a6c7935471a1a23d241539034a22b4454a388f43053e3c8aa38c2a528e144567b29055053a43527a6cf4d05420a9c81c4f4d9e9a0a6c7954f55a2063d541569114a9130a9489d5487801e007c0c35485801a00640c35483a1ea0a6c83c5481a902520c87082a11edd520e15182ad1e89520689390cd054a3d72a3fc01b003a4aaaa3ec6c128b208faa3dc04528f31b0411f50dfa1be0f341e190d2a1bf44941e390dea8ef0c2c12f54759ed60a7486d54738d8a08f2487c7ad121d51c61559030a8df012c11d546d8e260be4149546b84ea42224b7c01301c1048e32b87bb024649f2487d2f502d60dae4b7890f06d540861ac9020a3bf477c3f55469996e09d467154678e260a42a32cceb1a160c9c67e54638e260be4148502fa05e518c14f829d1eb1518e82382a51e4140be864902f05563d02a30c01f0319517e8cf935b01c15176360823ca8b701240c654598026005495554578ca203240ef545580a200a2a29c6570e6a1eec41e545190d621b43ec928ca89f0294014544d8c861972a25c6430af6) (q (ReplayFast.packedGroup 6 0xff2acfc6c504814fce3e793f2ab3b130c2b5559b8ed2043c2b355998cca12ec39852bd8dda192424a92bcab2f181432187ad12b1565613a90daab171f5c34d958aab1356244ec559388b24c4aac8d14121e20a8c8c1558f8fe24c4aac6c065013925662bd849512b21972ac5c4bb24de04140d55589a4d24d4aa10c683284153c613a83d499ef3b9c0df4c478892110c67b4c43a9e2310c623558788361ea440f5585890e477440e510f86960eca7d6cfbd1f3a0a6c7d650c9a192438488783c7224d4326ac290d507864322ac2c3cd078a441aac1c2950d06090aac0c48f0b4e17e2abfd5790ae22fc24fcc9f9042628f2abec6670b4a195c400919eaaf728341018a3ca69f18340bc934eaaf315bc2bd8c0aaaef28e41018a0aa57b180495e54f9a9ee53e2abac2ff05f621baab9cf9106b23d6aab8c33d2ad94ffe2ee85eb037d0dae1b593feaadf1a0c34586fcaadb066c0b2556b833e01caab4c60f01324bf2ab3d45d047a1b1441e5565892a1bb48b855639dca458c136905e9d6b178475a5561897e01ca621c4431885557e27f84f90d7248a2aaec06100820272aadc4690ece4ea2aacc8010ece555e4448864aaab43c488c83c72281554e30092b8aaa3522c3fd8405064e27a495983d2aa9f168432488b8a49728cc51a80288fdb288450f8028811b182432784950f4e492c26a408b8116000404647e58fca17343f6554d8f9e193c3d4841b246d552e4e392692915155e42992a90aad4af695e87eca55f1f4495791a2aa93067c04981beaa8f119c8d355458f9e114491b55358fb61f541a45525888a10fc5ee5519835211b40f854ff880e121aa77c63903d5310e21f8445188553ae1078b3384222b1a555caab03fe080c5574aab9666084c55554dd843e53aaa5cc2ab29714fa630293e888ab071422a45618c4615829c5c6592715168e0d181ea82b3168c0ac548b90f6522a6f1c6411bc5208e361882287a31fc41e854778dc251daa6dc04504754e360d4938c935f199c4d74231842a08c244ac2b7112903ae11080ea91ab0adc46a45c18c161702a45c7fb088a1982a3cc33f251119863e78660a86f15a42b384c3286d51c63ec87d5251a49cc43547318b4a1cc22a9c5750972154a2b0c0b90ac150a60e68669100e196431e502b839a07aa77cc50329552a964418885154938467088dd306b2397a2dac7af0b6925a62fe864b0f4e21fc2dac9690b693a9677c8ea504d609b481553eb891a1a64343860d0b8649f40c087c2836306c42fc533d8f9e50a293ac0150d0e08fa85dc63b10853be677c90bb04ce41d271ac59d1c693b261a88ec8a4d7522ca385235802a008c07080e9031f166c0c751c5844a44541548f4c9c7b0fbc31e4de98fb637a271cc58d031f1234248818e9c6b123424780990c1e13e270cc5951bfd2a9e442887d154d37fe248848f279137c639d8431107d37a60d085f88a1b28241028a3c87c702cc1f14105820a14342b24de38bfa19726efc5912389208e2df84b287a321dc92d43cf87a2186c1e7481d903a184c4114db58cba49ac4284da3802e03826c2c00d1aef005c0724a73809a1afc91a475d8ec61d7434e4a7194e229cc34e4d5d8db61aec11f800d04c1352e3898172990f0a3c148800f186932161d2825c96a72d4c6bb8d6b055236124c9d4ff190d0afe05982be920b088c11083fe8bdf17bc6f8829f1c4d17be14d82a91bfd11e638c869c860f085c4c941f5920a321418384790bde0f2c18f81471a9612140fa8d519aa237041338dde920b17bc6d189051a960c1ca7a8d53965a1e1c6f48ddb04ce35926a5c4790bde5464317862d06fa012c1b7823f27d60ffa596cb2d1b6a373c1358d48965b2cb46a582691ab92cb6133826d1bc50c1e23c85ef2a3218bc31686670cd20c1c71e8323027e051ca7a8d53165a49d423e825f04ba1a2c00b82931c71354e2f7951908f238f4191814708f212142418d5303eb38d40fa4d5388f2199c3348d531c32399e19b847c83eb17c42ef842d06fe06fc0fa4b2d9c7a376c6b28d9904da396c3bc86db1cce097c1d283b5165a390293ac4790c5e199c1d29275111538f6317862d05f60bcc71cc3fd06da100271bc14726793876032809a9c1717c42ef81be9beb1a2c1494d538c5e18b4333866907f60ffc1d29534860f11e42f795190c5e18b41be804b06de08fc1fd83ff0d0602cc1838292967b25243784b2b802603a223cc6690cce387423c85ef2a322cac59e8d531c761bfc6fa829b1b8a369602594789aa70a8c1548df51b8a02cc14a804b186b1a0c11f4b2b88fe11e623c8b2b1c312ce6059828e966b1aec597c04b047d11e623c8b2ba9de0ed43338b2b165e080c2288b54965f199c3348b2f088a2ce2595c6670cd208440fd8c45088a316a23cd5190cce19a459a8c3508f20ed45954c35966a0e041b6837f06fa0d3c6e28da51c1638f401d81530d6208d446b88bf2a320d3c33492eb02da08440fd8c2a966b0df42f79519186a37141e58b351c760a7c6fa80b3063e0a3a59acc350bde368c6a9837f1b4a0f2c0d7814b1c6e177c2f881bf0cce19a43c18e410cde2cd443d8b549c3b241423d4da3828e0f2a482c31f079517be3338669167a368c1be83cb120a17bc70e9525040f081c6e24e1d920a368c1be8b3d0cce10b4a6d888b1c82376c1ec8e1c9c6b) (ReplayFast.packedGroup 6 0x304c30087ad2aa64b5c4e386132b75153e60f87cf1c6a0c7c5d983b90cae0dac2e085a51472183c04c859d06425934243892d24d2214c3a3874d18164d14ac593a50df2142c34e4497ac1a4c1c18f81f70132183c1da93ef0cc6307c5c28c1317ae2ecc2d08601032e125c4dd44a782ee55c202fc1f704065894b28805f2c1a129cb0695e10771129eaf08bd70c1e02649838c130b421804a7387d1032e198c97f8bb308b6125e48b89111126271c25b930b0dd258ea1b5c60f02fe129a07ac223043e0eca02fd6252c1a198cb2880990c1e080cb2981c50886017c0fb8c1f0f9e1feca4589e913d627bc4f8897d119e24dc07a8bd7032e55440f28bc5260e304c2d086010bb61fac25b86e9268a13fc60585990a9e553c60040f5876a583c5e2405fac4a594410196532c1a07840fb957706d62f5c8d18c13255e2f1402f8c010b32196407a8403282646a207ad65306d62f5c8d18c13255e2f1430087d10886183c04c960d01ea17d427f84870dd24d7449840f59002183c04c81bf070e0dfc444884080bf017c19091a880bf07dc0f0957723460dac5eb96532c1a017c2fb960680bf304c32485110c0216843e88197147628dc22181c50c1e026433181bf02ce05f496b85930f4a1eac6058503090e24b449788cd122225c446186f703ca0e641cd86d300be1ffc2d980f50652125c44c51a386d62f5cb2984432c1a4c1c5e2840523462444948436bac1a2004b298443076a2f14202836b18022224abed2612aaf0c84219436b8132183c0d081bf02ce0ed45e28b852aae304c30087ad06d6089cb0b55578fb6068440086670c1e02642d2934f29361cc493784b724ae302cabe8503090e24b44a995ef0ab61d1caab55ef81da03dc0a78bb30ada57ccaf756558e7610cab29c1f717cd4abe30087ad255d311e2288c46aca307dc1018bf4ac9f1edc1a1564d978a105c5ce564b844608841fb52d38f7e4b4ab24cbe30ae22f82b23d2ef07024982b22c88910024bbab21c10f0ed22692b20c109249958fe23491b6a5c34d3c014445b832e116c970563d8f524ca2b1dc59d09fd58e6485891c8ce701b4339563780c200a2b06c64f2c1958ce307859909fd193e327820303ee58cc5eb56358816121ab19c44903ee0784a7c82032c66121c20f9616ac6707dc10181e129f22e140cb84490fa224b4488839b048e0c7c5d953938c124e4a327d625076a193ab18c031046558be60b8bf9092a3012ab8c1cf2ae14e5e9cb853e986b14bc9d042bb809602cc15d8c35052558b63d39278ac57166c2a05629a3fa1c9265cc687005124862268cb88c3b187449056278a0a163c2a156138d4e08d29f0c60127c157e63598234ab0b01ac08d53b5892a4ed49cc44a7894e3b9c9ad944300a94e662b793988c9f5614327960ca847080c60e53f38dda1f92327d6250c9e1ea40fb82032c2657e49f989eb12fa1f9437494f70c1218046098c0117ea127c04c9422ac27080c0fb9613183d4fce22893f2ac27561410181f72c263072b0ac5e70c79584e1dc820303ee5854b09841b18262f9c325844323ba4b12b09c8492c255856b12841b0f52193cb0a962329ee166c10181f717ce2e1422191cf0fca1ba43768bf5093e026427d561584062124b0a562583f6080c0fb8b22ac47080c0fb8c00ac4324f44d8561f8a0e0a3438c53af8f8a18dc31293af09521af429e53f18c0a4fc2b0ec7672bdd586e20c8beaaa8b0a2c200537b8b9e4dea327d585040607dcaa28be7183a110c20587f70c9e58668ee958690cf170c4339280aa8b5514ac2c1f704062f12aa2c2032c1a106c32787a92a8a07840fb94f92c2a2f5c22495852c2f0c845ce55f78b9e57dab06c2032c1958560fb9613983e11966ac84650fb61df49d4560d83ee30729dad3b52c19584624a960cac1f101424350aba15613522aac5030aa9583630086490b614d263ee9348ac171afc25647e38c121f8ab04c88913a9581e40088892ab211d44345605888653fab01d1cf261547768ee8486a8371f44a0d45938976164caaf56018c9e49e2affd111201a0d5c82f49518f7a1ee434e451d92a21472afec7690acd1f8e2d8896b0dee25344e487e2abf71c5c28755f988a24d4aafbc97d26f524ce896851b1ec115562b9855491ef23dc49955f5874217e29e5c4692795495e2479256abe71d1c90455f18d7e1ad427b48a3915a228aaf7c7db08de21baaf6c7db08de4f92af5c7db10c957a622884491a01579e45380869ccf0ffc73383fcabcb1d9c43755858e3e5612af1c4c50dcd1d063dd8741108957864448d58a82720044449412a76b255c4b552c38d024ed2491c9232585577e34386990f855776318856aabb735ec13155d98d1e1a643ef9580abaf180496b477b8ad61dec2b255d580c2046aae9cddb1b660d5c70b538f80a64e3aae8c6ed00fe3beaae7d493095957361c195cb809e0902ae4c04f0485571e057811aab8b057c1a555c38f261f0c34087deab83097412f806f1af556fe05e8296ab7b1c3414a55bba4d2198292cc4e924b115762ae863cab731b0412055b780c2026aadac6830d261f02ad9c6c505862cbaad1c2b52b4556c6361804d245156be3ed886c8bbf177c31e55ad8d7a1afc2e455ab8a0615c43a685cb10a556a63868290ab4f261cad2c5712899090e3608242ab4702cc07255a1850e))) (q (ReplayFast.packedGroup 6 0x7b24e8c45913a15b06b2e87db072e0eca4bac48912e94916922832cab5b56b42e492810a72182c9c444798b4e16a4318863308f1537e38194dead7f14542678498ad7b15342c156b18bca0eacb584d359a6a221469856bb855219c2b5cc1a10c1e4d22b5bc2c106fa08f2b5ac70305015ace39e8540ad633184131806f0bf133c6678888519dd5abe1b18670ad5b47b411a56ab953e220454d54fd89e25a5aa7dd4fb1106220466854fb99ae2214669530da9f608ca82cd30d08f941260709041816207aa7ffcc57041a2db27fcc88523bd193e440864e9fc753dca7e94f89fb7005c007809c9fb33f64b558ff906be0d447ff4fd99fb23f6c82c835b20813f6e1a9836120913f667ec8fdb06aa3f8a7fcd6ab1ff20d6480456ab86c60d741ab910aa22b005c007809a9e9b44547a682ad05463c7ab54c03f00764042b53c1470082472ab52c6b106c600ec11956a3815a1c44b50c0fb116a23cab4fc6a704655a76128800704fd5a6e0d4965d2d3318ec0f956978d721bf2b4ac60f24ae00a404984f8a6cb4d9463e569380c250aab48c1c903d54d961068b86955f067c08381ea86d702643078655093e3a042cc836b09f205e492b80d726c9270e1068209155d250614f87068f6b08241068aec82e3054c2d7879102e2270c3da449d82e2250424e568f82a605b2b46d68d2d1e3f941a9904aad1f0d741a89000ad1b416c805835722195a2e76e84d1226d5a2600c801f023d55260068019031a55220e9c15d03a55a1e28d94b88c8f1904321864717fd5a1643f8879184935063e88d40a3bf18148ef5683816e0a5ab40c46b039a4dfc8db85f71a9607caa57c6a509a2022ca57849893c327844c38de2acff277c4be93e09973087465c8240acfb0114b3dc6bb048159e605b828eacef16ac2d2818c905b20ec4164cf78c1a05fc67b56758f2e0d1aae5c801111232d2965c65728a64b2c41e438d871a572ab39c059005a04a404356718d421b3c26986f2acdf1a94183966d893224f446f52d98c1a4b62b35c13d015e026c01495d5039255b2b34c7150529585608592d4a87f183432a943f2505560e00b826086eb0dd415c83df2c2a0d2c00f9582ac2f0ae4b0b5667806a07740655665870a567a674c5af06c633a29dbcd7b276d22ee38a829082df22ec0b756638fa621f498956618cae200441e565f82ba06123e4c5a50b521f2222dc7d108b559763ed886eacb735643ed82970e2a2192b2cc5f503d5595e0ce81f0aca72034432564d8e0a0b7c13e5643802200341a4868d04c5502e1d2940aac2f0f6414756158022003c1ef82b9052a1a4c1a5560f805a1a8428d960d89a21262af7c2a31311502e188825ca46f173491b47178e2e0a4a6a0c6052815311e4418d409887311c62154eb840a53aa3f4c6090fd1158631c8560a7fb17f49fe4341839e0d02a38c5fd28e10d0e3eb8342aabb04f4aae55498c1e55222d1c1c90b4556fe38b95bea8bf1694a2f48558ade2152a1cc1a328714fd630093f489b717fc26d495d8066257298ac5070e3131b603d8c6ca53f141440389050e721634af7929f108a1b0c98a56098e7a165c2a15607897a13da6a0c87d1a81581623493a88b6b19142fe85b4abe716ac2d4834885170a2c05f559d8a0a5672af7c8110eb657a633285050b1a58543e5558b8df6562aaddc1291dc9117e22f9352ab571914962558b8df21a72abcc509017d55c639e85430a82141cadf921705a54f362d393cc898f200444488650eca1d7c33385a50c1a4cdc2fc801b098d555e81f907f054a3cc2aa9c7390b2e14f21a0c3412ad955462c7954f8a0a159aa73c7431089250645f8940a8e319042d853e98a0a16342a153d18a0a4f42968c66525a112ae25585c2a53f1994282858d294e46f439b872f253d4f4e28293d2a6e7450440d9182a6bb17cc03953458de61264990c93d1331162e282858b27494c5633294a7253f1a748e3929ea5af14144d752bd89822692957c4bb2c854a9e32c92a6a1633bb4834826721611b4e36989e8a53b57842198920a4ab17ac0cf929ca48f13042fc51a38846515a8b1c7ad27d142ae32195aa93ab4a2493949d18ff6164a4d4d24d26e600a24b8c46124a92486400888924c1245e40088892c8a4c8443248e590025822467d19f01d12336400888928a61faa449c7a12781208e94085c90c16480a3f5d47110d11b4e95983d48cc71afc914461b809e063230bc051104512de2248920892f0fcc4d441e5925623920cbc5c3260a4a0202fd4e703ee125c02f86ed0c12198c36988930406307c9f785930fd6186c30b89c7119a49a4429874717ae065c4e881e5096e12e407689a51815224e10195e88da7125c02f86ed2c4a18241018c1f0f9e11443f589d3126e121cb0b8299076a59322c9c7cf2629125e0fb960d00be080c24b86ed0c12578497f8bd717661f44985924708b5153e027823a892f080cb06805f0dda1324444849717ce2f1420285930a9e555c8a345938cae19646098c010f5a4af22a7c8891002479437e87350d6e20f224bd60d100222244ea82032c4a017c376860903c24c1c5f38c130886125c8b183b5063e11d224bcc0b0972222440084c923ca1bf49ef86b708624bbc5ce8c012c0a55e424a90aa80bf5894b28820300be07dc04c860f092e4bf40b3960d183e2f143e784510a9e) (q (ReplayFast.packedGroup 6 0x9024e8c045013d07660ec81d71e2d16c65c9933f1719115e22b8ba1173a5d9c2d88b9f0c0a2e8c5098cb3063e2e348558b9b06d62e549428b93292e2742942d239077142ae2d88b8f173e2e8c32c87ad0c820c7c5c687cf0c0a32cc22793590fce059c4e392ed24d22e54a4588530cc24dd45c987470fde2e640e695e88b632e8c5cf90ab0e72284c50a8659196616c49c88b93291627ac4be821116260c7c1da8b9108ee2dcc0f6932f27265c3c5ca45b18f7e2e6cbb386410f421f3c3028cb3063e2e341da83870fce4fc45c88b7325da27244e78247172a1bdc47486ed0b62133c13851f58c6e18ecb7a92a6a1570674bb34457973e115c6598b9d17222e8c5cb86052e5206a491c87cf0c862e345c987fb08b25b5c9898b990af604345ca845d83d618e4942445799661f445ce8ba3172e115c5c9933f171a11748558b99021a5b8cbb34457972e190c30287d1196647d43fd845713d64c4c48a85710af62e645ca810d250a4abc31c8b8d16e607ac123819107355e062169262aeff13fc27d84a324ad5df608c93d2aa5b00b4a96571f8f725c7abbdc6390a794fd60c085c6995f1eb43e893f497432e841068caeaef311cc0859656aeef0674aa3541b8c021e9ca0d4481890252fabbac4712b5d4edea219402a44f489c9db577385ee59e28d8d1b108014f8e32c93e2aee3189438c438b871651cabb7c9112349465e0579196ac1b00ccb06576d8eb21c62bb5c63b03d95da61899516aecf08445895765874a545abb1c051095d244e4898394aec3097ca8b87d924295d7e12f951504ba1a3c0068500aebb16449d244db8c92136abadd45d28e620fa659d75b196612d44428b9caeb732cc25a8b9ea88b51cca22823aaeb31464a5c5277887e49da98dc843070220f2659ccb3195a22046574cb3910632ca907c6571002483a659ccaf110a32ca64fcc9f0aea4c6a64fcc9f0ae2326ababc3d706da0d1a1edc3db07ba14ea8ebc2d900ba475c07c88b511c5319e633888318c95d562979258aea7052c29780e687db01341f657518d724e22b50c0ad05c21534b508282ae9f0bfca7054c58d9e5312ba6c6cd0de6265c90c82db060d531637994c523ad5d2e368854d01f61d4c49588b6adfb016401986ab099e5afc09896fc911b08640568059111912762d786ab02a605c438f849cae93183493e54c784d6531aba3c13f05fa0c8aba2c041028e4eaaa63c6cf09a21aaca638306912300f4448574380c606d404d54c984d21b3c02e94c8ae830bfc130553b82a654ea1f5c0af07d55c163679704ae7f06dc1df573d808e4eeab9dc6a30fc21bbab9cc517026e2beab9bcab90f522b2ab9ac38b280548ae2d7803d02a61e441ad922aad931cecb644d279a4e301ab99c11513955cc645880ce9a4f083469354f1880e53c2b97c2fd2b095cb630580a0a88b014ca22572ba71a18ec9c2572982165462b93d3550bf15c963fd88508ab718642ad5323a646262aa55c8790c0a15d4b9294ab12a6255c4bf89ed0cba184c33057258c0a1f3c30c861126255c8e3e7937484df091c137572190fa21ec67552ad8f4e1f3c956566b80c20104b35571f90060cea9bad4a10e9a25fc4a9926926ea154a954d2a924115c760e6863cae37119c9b45719802e038ab8bc6570c79232e46581deae2b124c3d09470ae2721f422790aaadaf190c2b896d6ae2317cc27c570f8c72189c2cc84a301b614fab86c6c507ee0dec447438d8d8a0e32b06c6a52c195c2e0e6880d08d60ff2b4ec6d10e0a0b6cb4e5709a1a6427c16c8fbaae0f5c1c813826b21615c1e112826d21615c1612894c50de1463e780918f09a245da872c87b0f9e214a75ed0e509a23af27fcc6ed0f9e3fe2b81d0b705ce3f22830c4d120c15c0632a849f0a795bfe8a790db05b6429aafbc473023221bc31b863b0ad617d40f953598f9e21ec97952b78c961e9c95b464f9026193a979c7ad2bad4b1e05880e2a56b006c010811e9d271c0c9224c37985a30da62ec2230442100262ac5a90695314e74992f2987f06740f54c3d8fee1ea420d83270fa230f430a9587258e27642e79358987b1f441e992b52bee2472207c7af081d30ee6168c3a986f30dc61e4c2f8172047a616cc2d18ba1ebc6294c2d8f521eb462a44b7896e30bc61f8441185930be21f8447185d5bf64a288a9010947ee8fd80d2adf71344a604c378f4e30da6f4c6671bd12bc6134930c896f110c25b4aef95de2bc456256318d6258c2b7cc1a1033a11d292ac19b24a92bc63d38af08abb07a42ae56f79ab222eca338864adeb04fc0f556f3839607aab78c093012e5686014924d2b41136e2be849509b54f9e39a93e6addf1d6c9d256ed800e09dc12a56e9836e5ba2129c03104a612048cc56eb8582536ab74c043028256da13dd5c1075609eab73c3df06955b9635682ab29655b8e0ce902aadc3254c93492090baa2132b6fc04303195b760e1841129e142a699a8775242938fe71f95c121515b6e3fb841329e15b663fb841503860f4ab6bc74d0a06172ca5656d5996a5b4e31d938c8ab717542ad49e793ce1a72581c07104c12b16581820d1589248e2d485f8881f1fdc193840f12455b46123892d12220e52b67cef323e95b368a6905b053e436ab65d2ab24295b26403842f10855b1e39b869c9dcf3b9c0cb56c581b2037c01456c38352) (ReplayFast.packedGroup 6 0xccb3754af806652ba94fc659253d245e71c8916a32b00fc8ca4a8f85722a3a915c6af245554ee405976ca9e31f6cb7b54cb8d565afa3d9c3590f65530e43f95aa92831ab44a049598c862562a19c3132ec94fae1ad953aa79b0e74bab53c786ba5aea9dec50b2ddd22463578890a437222490d524b901e492a2b0c6310ac14eee0229664a7070b0c59a4da5859e369299dc0bd2bf51c5e05e87169bff37fc00a4e199c32005271cce3900294c9e18491c90d16530a94fce39253d46ce44091b2a62f2204ac352af8cb2554a956c64b278d492e3eb964e92e31f744b851e3833a526c997441580824eaa1a1c80f06850a0638180ab1276250c4a291f7135622cc1408729082a034a8cac6b3277a08c2841c0652e9d3eae8c6907f04da3bfa77cc04f070608ea1cbc04d14e614e4a1993ba862b0c541cb4e838d5a4662715c377280a5b921bbc0370a3204b4067416386ee0f840b189bc953f29c432d95fb15012a4e1ab835b210512ae32a84aa951f0df45324a87821659e2540c6690c7a17ac0f64a718442003c01180b70a01299611e823b0d06003c14a4a45acf20a3c0e581ee946b1ab4a5f4a318bd618f2516c60f012e06fa187c30f299528a6646923913792876b128e2b161e08445b549d98ede57da34ac76f033a11cc08c95f703e617cc99345fb90022224435450d8f421e9c9fa8ac4891b12343d087a90f4e28749fa8a34802b00540f081f72af5023602f8fe2802b00542868695151202340ce80150cd229bc51884910b4e2a8c3e7887b24725ddc97495d914d610f42fd860d0c1e3bb43a68a93150e27b49568957153e4e64538469595123ac4046c015011a2a0200aca89011a299400a8e7d0cd228a40ce860d24725762013c657151d00565168e7d154e29bc51880150d2a1a6401380230d1e1a1c00e89d911161f04bc9820d148a492c3d38e8305aa1d343b891949d0717947414eed8e9a113c42949d98922169ca148a2d1cfa5e4c4ec8a6f0f9e28c4b8985e5041a3a0eaa38a18945b39f4334820d247257640ce8a2c9cfb4a8c2fb93830efa4a1a545ca8b250d2a9e4428a6e954b4e0c545c5f725452a26506820d14a129de22792b693431e9c44087cf2cfe2682538d429151529961068a24930b15c432185cd0baa19744c29208909b03b4b7145cb8c86140c2e596e1109a25fc2e6865c94b71f3c30287fb10f2564a504c7cf27e1281eb3f962c93f315c4957481f8816192c30087f711021e9c40f408d811a25544fc820d141238d45034a09842227e60468955147a081471a8a0892ab255410689f89483183c6f44a2d8422281a514c211279928462a2814b0a79063e83f8f8d053a43ea08ec10b187d02360468a29041a2a1a046c08d041a02340c78a31023a2904abd86032b4a25fc934948b1492254c9cc87471df203b44c1897d002a009c011801d264a1fb49c98a10831f02341068a31011a27e418f857514b6063c4ecc20d1459063e34a83c100460a5c24686990d1e1a1c0c7859b14a629c45228437174210244ec4a5b8d2a0f040118297091a204c205820d145a166c5298a19142a10dc4ecc27521a1023608e848d153602345458955031e166c54f8a3d0fee102c0e18a5314ca296c4ec8919063e29ac52fc44129e1296e32987f7091a124490f88210f4e1c6c8f18a9294a7166c06e96b2811b28c408e808d12ab280c1048a3c929b1bb426cc07f1dd9023654d86090d1e1a1c37e8a5b0dda017c528895527321d1c04693171545023654d8a5b0dda15bc30484b9011a5cac5498a772726273c4a684d900ea0204504860d033a06fc0c083b892ab2a6c376856f0c1212e44aa895712fa252c4f6930b09b21354a458a7701021254551933b2b9628249f58a92811b1bb42469565011a222454f42018c1a195c2e1411d94620054011868f0d0e007437e8a5f1512049c04e811d040222145438a5b14a21bb403f80f11d05080654d820114a52a2652f8a891536080c5294a8994be1a1c34786fd110a280c5438a5b0dda0c7c52883c114621a54011801d052e29ac09280f715123eaa52fc6870d1e1bf41e086950046007452f8a6f110a21ec50196ab150e296c55192c92b961bb414b8a6b04c229dc123908d151309d453cc321196529be54d820d1481297e518801500461a3c00e8127013a5e6454d8a5f15122a9c552969b00fe4b241318a7914de047c07982471cf95e6600a801d024e0274343868f0dfa28c4011888510f65aac5438a5b15464b24376807f023e29ac0798e82af2f165c39e9700ad372a9cae58aa4a64b11c4b4d481f903e493c99251c5835207c285fc471196a06a4b4c49598bfa25627a6d1c51e993e9685f90b30a9a3e92bcac63b10795e4e1068a48a79b08345034a8f900e4f32518ca8f041a28c2bc8c60d0b854f3633481cd27994fd630693f4af1f18cc31685f8af1b1c04356978b8e4647b4a5f50bb8c4e42eaa6cc8072f151d5e18f8fe28eab33542208d0e8cf31d5433c8756988f53646238d3ca7f34fe4421578ba582210abc4c2c107155e1e32b927caf0b0bf48e45783925623d2ba5c7012e950e2602783890475022e09d84d301155c3e35184d111214e46158953293c319144f093c6a6b306047404cdb97562eb424a8bb099af335c43c887f19b5335e66c887519ad4cc643992aca55f1e849f850aba662))))) (q (q (q (ReplayFast.packedGroup 6 0x35341198c351bf225cc6c88131191e11e435a86b91bfa14f46fb84f90a2a133c57d44798466353465182671bba1b6c10f87810ef211e2651cc8f186a37e46a689731b2204c402c85e70c621594018899d15b62b7446c85752bcd323e190822e92e730d46fc82331a9a00c433b8ddd04ce016c4ce88d9114e25cc093813f0106021c0d784c9099e367c6fb8051272d25ce6a682330cee37741338031133a234490c897311b6227446c8943186a37e411782990c6618c42d485a70b4a179c3c087791bfa38042b187190d5a532c66192b52b1637dc28891e8986b1e241194a9d876a5522119cd4d1bf62a7461a8233191d30d66fd8d4d006209b44ce88db12f61a9c61a8df90efe535c7004c35953a3534018826d133a236c4bd86a7045e04dc0988d6f1b220b2c6fe96711869323e09a8d6e953b3534018826d133a236c4bd88d9114e1a9c6478df9153a1dfc7004a9d9a9a00c4353826d133a236445388db12f6323c6fc86cd0f162a72647c4d3010e016402d8d91186b3774bc286cb0de52a7670286330b52169431086f3192a13242688e031bee1b0c9d987c10f8e14b498d499d845e0a648cc822d0d621a9c1a78e032c2237ea4b9c2d5060a0bf470094e31bb908ce2d28c34845f2674117897316e6323c6b78a9d1a9a00c4bb286b1195608cc46d897b0f0e37ec652974a953b25cc117899d2eca1ac43d086330c422dcc6478d6f00825d143c1877d1b2221147008a9d19565bbc9868ddc991f0aac1538dfd106637b24b9c22f133a5d943d086330c42323c4b99542991f1e1c4ce4973845e26744198dfd2eca18c42d286211bf609a41368ddd1a9a25cc6cf8a9d0082011c6b78df70a8a0aac2d7851b19452a764b98065043e08bc4ce88331bfa18d42d385ab0bd600a40528a9d2e8e051cb704a9daeca367c1b1822f0d6235bc15581d52a36084c5ce49738b4a16ac1bf96de845f26743c38dfb12e634d49128df9111637f44ce877d1c021c0465297650d6218cc2f4884910de4bbc11796bb1bda2a7446888db12f225ec3a785750de508bebb285a51742323c117881b1bd94bbe31985e904d209b46ee8d4d2aea0e94a8352258f16267269ac783133925ce4ce878312e53296366877d1c012a76b5296e51b3e35bc548c37f2ded25ce6fe9765153a206c6f6899d0f0e37ec35882150c6618c42d485a50bd21884445877d0f162124700886f1bf21c0436693cd1bd61e445488973136234d46b78543055614646524a9195321e9c5484d359bf21d443a782d50a9a3644694c13f06452a766fe899d0f0e37ec5d096bb153a37b4bb28ba1055635bc6558ced06da37ac694884906fe367c01d8791133a21c435882150c6618c42f385e90efa1e2c700886f1bf2158c38086cd087a34bc4bb8973090e153446889b1125a5a7c3a888f904d20baa694c88b133b3814bcf8c472f3e5e746f68e052eca1e8431986310b5216942f38621102620f43ba92ef0f0a1e047008df90ac637ec36687e11a52212c6f993cd1bd61ecc912899d2e761324266960b1bed34a669a8d290ae234f2bcfd7650f4218cc2f4862110ca5e7c3ba883caf3f5d9431985e910d2219470287750ef237f46fd9433102a1f8464182691bb9554e2689552aecb380cbb296a31bda1e0cbcec4851c095e662d485a50f8d5a8e1c096a2aecb380cbb296bb1bda37f41558d6f07025bdc31a85eb2f325e747f18041275607aabcec5eb0bba5e6e0df89c2af3318d42f585dd2dea051cbc9c1bf14395db67ed80e0ac2316a42d29610aecb37f4701976507020e1c6f68d9f00764f1c46b88bf0c6618d4701838106e60ffc6f583871b3e37b41a7976d0816108464c82112d1d5db67018381070e0dcc6f586330c6a0ffc6cf81531bda2e84bb6834f096a05b2bb6c21123515d966fe86310b52169431087c50f8e1a0435b86c31bf637dc5b99765096a35bc2a2851b172d5d96134826d077237746a697852a12051cbabd5191fc532ae1a783632dee367a647c7af0f5232aa117c6b10b4a08bc46888ff191e5d5c1b68deaaeaf1694647837f1b3e204c9f58c93878210da647cc930f4e323aba5c6f30f16134c6fc4c35899213442698df7186a37e2b9cc5af1c055bde0249676ad4720dcb5153978c6216943109397095d5bbe31a85eb006235340a393ab2dc307ac7f156378082169c2d580af2c6d5afeb5d8dd1054636dab5dc2a9053637f22efc5dd0bbd0fe624c83f90b05576609895d8a9d704b4a7555d98a2a5762b59c6d129a25ac60f28752929f1b34018826d09a6253c8cc56ab8a36390ab51c6bd0f914ac628c8e4689b71bb426d411b803a008c08d45ff8bfe4ac2b4dc3a707525e3a690cd211106346a431c5f310c6158ab37d66f1eee45b428c9174acff133cb9c455f8cca179c2af863c988f311c43e887b10ee34eab37d66f2306145c7c6566f8a2a146c7bf564f816e046ab12c4752bd611ea917c34f245e3f62b08c6b70f8d57ee44e8728abef1b44129427d8e0a0b6c13e51b5a36a11d271ec3f11c7953ae02e94eaabb3532c26791f912be5af2a75c2e7014e5d2a908c7d72421270ea7589c31646084c55455ab899a46529dfc1cd277d29ae3d39610943329ac1068a18ab271344777558789a2126a9b5c6a10d9a0e4c9b586f2aaf717dcb5850a9911242a2ab2c2e12d4530f64408c3caaa7) (q (ReplayFast.packedGroup 6 0x20045c4846f101a200431d899d159607fcb618b6e945309b4812499d97d6235c21a8a2916de110c18d8ba1044e4134532899c945306a408581f2933b08eca2e804b2901235e202961a917f10842058bba8f9316ac62a46b5889619ee4f2932c8c3b119c9ca40cf819e5aac72745a79bce37641338d6289eb1ab4b56872488271ab4a5b867088231fdc0e1861d07a90cc631985e910ca311a171d62901a908ce1c883bc845f36ac72e85af1c8d0316a3d80c4831716942f385dd0cc6582c02384fe819f145c95840c586fa353a004c0091b6e033c16086350c6616a42d580c506de0d2c1a4816d873a0ff2062c0091b6e033c1628dfd058237b41618d6f018a353431986310b4a18846f5816d07060e146cf8e03108a077440d922b1bee4e3c46081350a861664565416d801236dc06782c11bda37ac0b686330c6a0ffc1628dfd058635bc3188621242e37dc2a2851b19c2188431892170a8a10245df416d801236dc1a983551b3e0e3470140cf801236dc90e8e03019e002477c8db6819f00246db86350c6616946cf91f31bee16bc0678dfb0d762cd494c96b71ade0dbc6f68deb07fe07749158be508262e6a067cd9f001236dc8f98df70b5e03142f585dd037e179c2ee80c50dd213f46a68df709a216940d78b48818b00246db80450c6a18cc2d286212cca380c0628d9f019e54cca6d91f30d820df41b78df71bfa21146f68deb07fe16bc40d922b1a1210445d040cf801236dc0628d9f008a599470186330c62169431082c305820b146b78ded1bfa211440d81dd182e16bc6fb938f118213ac2a140c5808a16942d58383036e062a004c0091b3e328c11940098c6a17ac00481eb1b220314701803b09ea37ec11786330b560c740678ddd04d21b3c02e899d11a6237c128935105c60e446f98c8d077211d41c083fe819f08bc18e82330012364484195071c020e946f982e91be608cc8418e01018a380c01d84f51bf61a9c11782990c6a18cc1c8839f1bd610040a98357046a234447f897904360cc41e1867b1bda26e41c08e05106210d2004c233018a380c0a0806109ea37ec2d485a50012033c134809b1bba0bf4bc295070d020ed43e340cf8076267446c894311ae22fc00480cf1bee08cc0628e030282018427a8dfb0d4e026c04e81ad099212640b696371ade075428d8dfd2d4637b41ae8b772d1e0dcc6f5416d8076267446b88bf018a380c1118deb02a60d5c52b816d0702075c6f640098b4e033c6fb8233008235bc004851b0f0a37f2004c03b045e08cc0a0800f0f92267446c88b111ae22fc0208d6f03aa188406782990c621ad426480d3001202845bf81ad0a8a0b246f6835d02d91f2627a8dfb046618d42f582691bba0bf4b979507074a07b235ac0cf1bee08bc11980c51c06050401d84f51bf61a9c14c85ab093246544a1826911b2377411a972f069e0d5c5148dea8b4f033c6fb84f51bf608cc31885e70c4217746fc84f7099a169c0208d6f0a7e075428b8bee8b4f08cc0a080610139033e1178233018a380c0a0803b09ea37ec35382990b5216942d5804727361b0c27592291bf214440678235069e0d5c1ae87c91bd637b4217834a819f08cc02388d911b622c44bd80cf043e2b3c6ee40cf84661ad406740c5846603140a085a692e7011c33145a79b220314093822f053200ec27a8dfb0d4e0d8c11a88d9116208cc0a38d6f014e5392062c22f053200ec27a8dfb0d4e0d8c11a88db12f6234490c80c51bee30d44b98c8f1bb9033e119822f0532169c2d580612c6e00a46b780a5019d323e27a8dfb0d9e09a45678d9129a238043be8c951c092b3e119804709ea37ec030809d0992226a4b9c233008e087c032809d09d637e4567813312e52b3e2d385ab0466011c10f806500520294117829909ea37ec353823511b222c42d280cf1ade58dc06c92290d022b3a61ac233008e13d46fd85a50a224d7c9148663099213ac34086891bfa37e428c8d6f2c6e3644099889b1bba2b3e11980650c6a17ac13183a5013607cc1da94f7159d226e35382690d9e1bca062c22f053200ec27a8dfb0d4e0d8c11a88d91286235c45f82330b5e488444884c90a2216940628ac489eb08cc11782990b4a528c6fb803f0d6630d427a8d9f191e329470185af158a0d8c11a88d91286226c91088910a221324062c0a11fb606b40ba80c5282a35ba652c3812c2113d661a82330b4a528c6fb86b3007e08bc14c85ab036e010c0c580a1069e132427a82351bf223644a184990a2a145c6fe82cb1add323e6f68c3504661694a518df70d6600fc117829906ba08d446b88bf191e37e427a80a1035a075cb4781751bd616bc70183732c21323e2b6822f053208cc2d294a31bee00fc3598ded06ba08d446d889d11b222c461a8225191e32943c082d2994b18c43108041059602bc29e80e2991f37dc14c8d91191e35bc1658dfd0a2a330c3bc8e00991f04b40539666986b08cc2d294a31bee1acc01f822f0532049c6478d6f1946367c61a8ded06ba05040a682351b2237e446c80a70a2e5cc261ac233186a05346fc4c358466323c6518d9f1ade1694a518df703aa18c4310856d0a2e14fc61a8bff07025ce2651c5a50b5606dc0218186991f051c1194c3584661694a518df72c2233a470149739b221ad6b1b81391add11e626480a0846718c42f386210bba) (ReplayFast.packedGroup 6 0x2b42670c46b277d337e1bd959e99bb1aac01c8498995702dc08f4c8590de1df44344b478d4e09b48cc4a61ad1a298254fcc0104222c7a2d3c1af010912b638282db04fd0e2e2fc8621028a04fc0a086312f1e12b427c853f0b4e0e2c6bf8d431b0635f428a8c8487175e3c2fc84ad0282051427c85a7027e18c4310853f06420c7c5a3887119660e2c33780cf1a262a7c72384cf1abd2a7e6598871054a00246a581732ade1e321c5c621028a050431a86310b4a393c15682a50556387c0048dc907120e2c6a580b7037e20f42b19617153e28725a3c0cf024e2d1c3c38cab1c86355c72684d1169532ae6558d551c8a134c5a54cab990a356c2668b4a990b133c5a5cd13041a2fba5a3c0cf1c96358c7298e610072532c26789451a2622cc4548211041a021400380cc8b4f04fc0a286310c4214fc19081410f061dd4a5d878110ca00242d386c1047e013c0df8c8519562d2c7258d631b62145c26781af168d32ae72184391b5239340d781d509a22c725a5ccab1aaa39146d3866f09a62d2a655c517194a133c2668d5a994b344c43e8d16990b35fc6a18d7d1b12359c267866f169706bc5a545a78c62188429f85a71afe350c6be8d691b123604267866f04da31da2d3c5a719660a746a38dc91b8e133c28b866f1a25169e7258dd91ac6394c7328e59053a133c13694b4895b0c7c2fc8621028a04fc0a086350c6216a42d295812f1e12b42a187750f021afc39787cb09fe12cc006800f0026049434e81ed190a1b9a256c32123e604fc0a081450b4e12b40c58cdd00123294152829d1ba112b631885a90b4a1de43c086b919ba12b491487190026562a2d3c32123e605140a086350b5632cc5b98cab19be13fc33b87870b4d337e2d29763173a06fcbb34cdd8b4a051409f86310c42150c190831f0282352c05b977302e6158c3419229280200340df812524720ef2655c20d25ca4bac5318aaf037e0404a2a4ca59a86360c6b4829f19662dcc6c4826d0f0e3602651c6590a85325609f942a91bb3dfc09a8ef49017210c32c80e29013016c18384d3005e23721e6cecf1d720f34762476d9012202c3b6942e902b3b6c76e88151dad31568958c5522193246404880b24e650ba647d3ab001a50aa62bc00d270131561e690da9227114c123891296bb1cf406e85429217242c7574a298342489c1d94859833a2abc9a0411b891e005470c811b0eca15aa42bc6b90d6e49f222ac011013903d640080f508aa2f241068cec88ab18ec62b885708aa216498e4455901a200421a80f5117e28a422a885716ba3154647820d1749323e42b8c570c7611cc98e4c55996e338c66f8473087e44aa5aec883110233aa42bc0f5068f0d1c5ae8bc488ab315c40680f5117e200421a8c8f08aa0d1c31d931d033a203416a880b0c76216410681eb0f6a5a0c86d94690642324222ac801101a10d407a88bf14523154647845505aa315c405863b178a2d740ce885710b207acb4195152dfd215e62b80f5178a215c5aec20316b9323e440888301ea33aa62bca2907753156220844719b928a631d938d01ea28a45e3864f16b928a607a8347841a07dc61c41c596ba083461c40f581ea18ec9c683b881eb03d40e2841b0fde0d1c3298a2911025862514c347089307dc2244347838a2034514834716c128a607a81c5145230b660d8b498c9e2daa514c41b1106080c5b691dd2985242e514909e91974aec0df4867844e09d481843478c9e2fa207ac63b068e4e3407a8a1c86cf2e4c2208b8c81eb071440680f506ce193c0fb8be886cf0d1c07a863b271a20345b0863b271a203462a40f58c760d1c9c681c50836200440684351012189422180f5064a571443387c5185a4024241839f214a0d9c106816b18a10d9e5b48b6d16ae4ab44ef890b12fa0d9c13487e490cf183443340f5888618ec1a3938d038a106c24180f50f523ffa224c20d18ad03d621e81a10fb60ecc400880d086a18cc33380f522160f3486c82f30a8e09ec0dd8fd881eb10f40d087db076618ec9c680f51002203421a88090c6e18cc31286670f8a577c96187c30d861adc306886719ee05e46f4827b02ce06dc038802905e60bfcbc280bf2b5e03042248b6d16ae232c86f910491971bb45b1878b09f5112632981c31196487a1a3c43d038a106c400880d086a202431d834708922d2493b83bb263a2d7c1068c4096932d24224880d16c231561068c44969310f431d81ed10c306741dd48578c764c72224c80d0892110c0fb8bcc88ab218442b912a838b07140fb8454923b0b6417090a288ab11540e28801041a316222ac1c508aa2004406820d1a1911560e2820d038a2034404863b271a0d1c40088d7086a11541938cfe88ab18ec9c6880119fe202c400880d0fde10fc62f9101123a2184239891522120e5466982e705b63ec4b4190c6838b203440088d7086a202431d8beb038a0d1c5ed843f064e440442c910d08aa2dbc5a48c1c986b24644964b49842219bc1098b2722062b2c0a28c3e88ab20044068beb11ae1fbc22a8c20838b20040e28c20933b508c5b741c5900220344ce88d7038a221460e41c5900220345db843503892b3e1908aca94af084c56541c5900220345f584410fde121c496891914ae44ac23883a510c22dbc853914f038a0b6c1ea4a57900218ec42c96c316de07fc02f8aca933b))) (q (ReplayFast.packedGroup 6 0x8346858cfd19d634ec0e1840e8823104448fc3b516a124163b292de910f342c4418d108f670834583411b8a9610c4400811b28261cec9f38623120a49cc9cb965288231044224454b8f7251e2208cb51082208241068eb1160e342c204854b064221c4bbc8cd11d62342c69d8cfd033a21247228cad04ea247c9b29761048e0db41be8381210a408c84888870f66263c4f9491fa6ca5d8495a454b96a208347588209160e5de46688d0b0812104469d8cfd0a9610c49b2824711121546bb090a68a975de46688eb11a1634ec67e819d1c8a32b413a888926ca5d84123909288232d440ce8421041208347588b072a365de42a5832119a2342c0e18cfd102619342d084371966391413a96db1bde104448f88fb26ca091c17582ed210e03b42a8927d1a59152e5a8820d1d620824583951b08420c84bbc8cd11d62342c409819d0c9a168421b8cad1c8a09d48668def21b6104442f878b244a435c868854b1a5932f665e8cf5088e3302a8dccfd087e342aa73c7db08e25b4c6424d918352364496a547b8526003c11f4cbd888210fc65e49d988e62764a0f80151c9d276623989d9023217dc0f85369a6d24a1aa34c46b236d51863118718a8ab21b443585f72d314da623585f726d1100623581cd08012d461068b50a87301047ed80e29017202c169542f841a07dc5264905a1762412369cec7061e1b4a298cb7319662492291c5230a6218f208dc4910235508e192891286d305ac3d78368a80f47b44a051a18812108468649078c6a07aa2e6c3272342501c48385cf0b9a5dbaa0bc14d0a81500e24a8f5ea7af1d0c96e53c3821a55429dfc4d314f94ece313931ca7634ee408b8028a72f4aac144953aa34b1654086943498bf222455246b1841a34da0cac4090386111c19391a518be0d948d08395079e06540cc86130ffa1ffc358824b04ee077c01b8898a72b041c0395381833a5c6a9a8d48b081227929a0c46b28494cb63808412a61b142c38c53098b2a566a981c6090b254bd60069718a5df158c975c6370c720fea824c58d27c6524c8244c918fe2164a3f5cc910fd530d621f8405064e30d4243529586424a5295ecbf32956302295ac247210d30d661a83d2851711c43ed828aa563507c08a81f0a55b1f4c22c529d8c4a18dc29f5295ac8a24841c0929ca52710c4490524180c256728dad2a124c1245e49084312c8a1ee43de88010cce38e439c8659122e1fac93985e9255646d428393150c7a072c147428ba63a18ec642410381ae14240e881030515489e39796c69bd710bc6f5521f8b1a529a732c56b0029364619b880d2d81348e06b9302850b10ac142970a97ff2ffc1068d2299cf1d9c239886a86230c448e44cb99972339c82982ad1e51339e15482ab1ec532e67c09073054e450a617c3ad0756489a2afc06d0bce18f42af8c2e950732e45118421150532e6205840914851e763348349068a57cc3ce971c97931d8495e4a75a4823a6a46bc41b11ad22fe45f8bc90812339a530cf15200e0a947f849259dba416c136914690c33dac8a682a521b502561df8861021a42942ca819d2dc648940f586391cca025490f82230b2a18e4732809502121da47638765197224940db814706421dd43be90bb1e9a311c5304925844618e473286270eca16540a78eb506421dd43be89ad217636446238925252a286e53a820d1435025604a949b029e516c75a5213a4264d92678d72119e149f6a8b8c611349336693e888510fa336293eccd510f63342921c765244921860868321248606a44305243a05610ca912c10d0b2a159c4d286392cb1487e0868029287253bc0845213910a21ec64051e9a012516a773c62707fd375e3e891de93ab2754b654dd58c1a06dc7734dbd8c1a16949ad88ce9b771e4c3ef4d9b9b3636ec1ad8dd49b3b36f46ce835b1bad3d667c5835b1eb1090e1219403107d443e0188a7ca217003400b80e894fb016c367941694f729fc53d857b14f9442640383fea14b124485251058c46189c05f5101891e12442b18014994f0cf49214c9f891e124400a8595193d32860598294993f158c6a587690e2e15922ffc6490bfd327664f8ca7194215ec64e50df8e0a5a82852c48f1cca00523aec769002a1d72595c0211655412631b94a72541402600f801101d13ec62d297169e8b1a343ee910e9ccb16542b248c982d64bd446491a2836306e4b3b81b09c9f04542804415808210548244e4d83861162722c28f2cf21b4e05d81ea88b31fec13a84590da64f5a721c505294d38ae32b923f276e5e1a2e4c6570b91387e9db927c9c0b1ce40734e03803e00440704e01801e51826fec6c5278537ee34093089bf35cac18a81f09bef35eca844df3839a0ff26f6c6b100762262486c63b0c4e24326f5c8071bd31964a734de7809e571434282409bbb1a04345942e867f0cfc3cf4db78d52484a6d4c6552761367e31c862701b6163c086853f008e053a6c8c505252535fe4448df09adf112cb314d5b901a1002672cce5083210145f44ce5978e10246724ce999fa08345ec4aab9556083c6744d5785261c5c14881d10c7935561558e2a83a705740e9842d031935366a68d5520660a947924d5585560a7c7a24d4d9ede417414e90e096a32d441028c1a9a6b467c4d64d17841a084c55a4d09896a2e3a676c797279933a6555821103f6) (q (ReplayFast.packedGroup 6 0x1f3c43d898f25ca10741068b411c9a2d124c7d23925ca083420e8b5506d2056443d89c31682121c4969269131d2d561de820d29ce2d520ccc24903314b969ee92e4931f1f3c43d90e51dda263aa01c51b229906660cc839aa7bb0c844e146518c9a19445ff4c3192a2251c41e49a1884205644d0887b1862113c9ebc9e526a5473e8e79392a77b473c9945397a44e14f2979c64d02d64bca61dc07d00fe2cea2e5c5710b95281e3258a0684a7099c1294c37986e30ea0b8c03d02e14dc6880943690cf035c4334d9188e236429b6c8112c3d235e46b88bea6c71a84661533780665762998c6a52b0d26864d081589aab029c6aa437785560dda8ebc64b23ad4b2e3009330a56b17acabd4de784d659c266ed42f2aed1a1e247868688032034200437986f2379a5a3c031168d203e28d8cdc867f203c19f52b38066532a939c06b281512ae30684aaa4ab0134baa52478b224ef22b0c62b0ac148de3af87590eca005434e4e41ac965bc2229c45313c938fe7208e3e9353592c4d44a079102281a907c64b28354806135974c8d5f17c492a455d8cca15720b8c6af02e10b46b7b82d086ef029c1bb475592da1d528ebc8812c59468e10f975ea00b02b48eb4ef38d4e5322732c2e12a2138ae03a97069ab71b349b64c3d887e30f269ed00503aa3d8a69dc38125b134de3ee8cfc9a17495c27f4cfd8be61f5c9b84cf98a9a0b9cb5947eb80261faa675c43f088e2b9a449c97d11253346239876a82f711cc3b3943b02f651525a8d5fb11b52a6e19e929a924f20342348d5b124e0fea54bc17906810566106820902b1210618093d288931ce42cb88cd2e01065694d869882b306545a881591a6e342c583840919f233f4420844890cf166c90048519112468a420c1a11a163344220860d152e2a6c8f183b508e233ac63e8d3d0ff621044288321086632cc7158e4510cd21462438ef310a12106623888b0642210267ec44916a2056469b8e6516a2056469b8a97153633f40ca8d0b19a210240e18d3b0fee0ee430681810d324d94a11929aa3eb18340c092d90d320dcc94d4cf9863e2c1a0cac1950891317633287dd248d2c0e2c893bd0b821a720cad239032a0ee2466c5091d02127c2cb81792d29009e0e6880d08d6317401388cc9197140c67c4195889208345a884a715362a5c0ac8d370c1a06040ca8699833a48ec46546878d0e1a6458151a38fb648543af87591002514c6ac920f266e49cc965833b2ca942a685487851bfd060e444920e82f7060c0bd81149ccb4c1c1dc476d891e1244732476b8eda1daa848caa108ee2a8c8f14def833a526c91d820d039a3ac4b718aaf15422a8c6f78028a10b111c43b867a9bdf05049a74d11a38e46c434e4cff802a16548804b5d8b362d7267cc56f26c512ae0bf84aa99eb0c2c3b8461d839a119c62e861c99c71dfc8a049e7a38e279a65ec17902fe0452082c105012926163a689852e252c167a68cb294f333fc1238c7e9237332c67c824718f123162b28014879f48fc58243659a1e335413a8cb082b30834224815919d632f46718d0b088a0f3c69d87fb038605ac672820916a22c1c1b28871063e334448d8d25118a2464b6e8a78918b2314a2b8a78923706748fa957c86cb0824583815919d632f46718d0b088a1fec48d8cfd2e52334442889e925665b741b24ce9ad220252671c449250a05661068158998337a4b8a93e2995b189c31d952682b305640ca491f8b224ef4a53895082b3056420e836482b3247c0ac4851a95a214469688558e8e4892420ccd11a1632b472284372b2905661068cbd02b22a6c54b8cfd0fa6112c1048b5108922c1c0ce884110e2311c6608d0b0ff60c7c66c8477263a4cbc0f8863b02fa28b40868d1b1a5a591c42a8d24998321040ac8c4710e22d44224819d04122c1c91d8a971536129c21681cd06425e045578cad1a4a00a4064817d145a5bd4660484184122c1c2248b51197a33f42258841084a342a420c44b0fa65ddc44c848719a221046964cc19a4a16b468d95cf280532f60ac820d1a7930d6227845118652d3e227844b19752cfe225844519e52c0e3ae849127ba0052572c44f08962b9254cc0c915f92a566808c81048e33524f9d13920a209a484e41df8a26077a4c7c747244a2d3a4b6c44f088a32fa2adc44f0e9a3bb42ad94ac921310742108ba091330434b714887890e21067798eec8fff082457447fda67e270a3d9c4090832338a3d8c5f91af62c0a2ecc209041a2c222e6c1cd08ce25b2212d6cf090d104623696c2881f22d407c43cf90ee108432687af246e10921b4c44f08962cfa0acc1590891092e217940c82b308340ac819584122c1a0acc40f082203d40ac8871196a33f420c816b06d22d4432697791d62334465e8d0b038617343d081951a4a092c8d18365864232b2125d46519fa23144888395048e4d920cac65927ae10cc420415984121ecc1068b511d625de4207836919a2572c685844103862a5454c841902d610443268ce928ca121c61a85cd125a24bc3ff87fd0f62244448c88c712120e540ca83cf03be0d9412582490bb209dc01b81591131103e208820d19d50da61b482090f650da61b484490fb6104407a847119090da6224841116a25de47588cbd19ca103c443820d28ca33ac69d83692c725b62207cb511d625de465e84110c9a) (ReplayFast.packedGroup 6 0x56443d8849033a2d3c1b28477033248ec178941f03e2041c0868277070309e465f4277883a056413b83b883330d945a7820903310d965a7841d02b221ec0ce81cd0772129c1ea923b11320bc4557827714d232ec014817d145a31948e78cc684ef1f3c43d8487110e24c463d8cfb151a25f49c980291a3205f451641578186263c13b83b502ad0bc600a810d2149055e0ac887b169e055c1789351197d0bc60ab8b4f0412056443d81990642325c64c91a908a6522a0edc87b070106660ac887b26a22bda0abc20902ae322c1908ae882af5b8c0768b4f0412056443d8157096a0664484929082af0c840ac820915e609dc571842b140227f425383c1169e0d3c3e7887b033a2b74123902b01da54541b2842103b6075c5849307158a1804aeb87a50f560e5412387cf13d627b44be891511f64c2c0ab82f10dd6225c3a4867e872b2b8c584873b13fe280450189fd0f9e21ec0ce90e51dda1d243a58b0123c24ec44d3817d0e463fb21b2c247140227f443d8849090e429c49689310f061df43c3888b122225f485090a3213e204c4dd8395108e1e449bd4277841205643e7887b033a19a494283b906ca28645348cb7197e2ba4979948b2476333c4f585a50c1a526c8f1897d075231942fc931904ee331a1b2d28512da08241b2815910f625b43d9838193ca1f3c43d948b21ca3bb43a392251a090d963d9815910f60ce657b827993ca522a0ccc87b12a649a42ad93531a5e2264584417182ee0ce494d40c3841a06640b8898f0702082496480c32ef21a5400a8473033a2c241da8af306ca551c57b40c3a5920564bbc8aed01ea107414c843b1612587444087a915e609e43e881cd124e556c97987d52a6a2b148cd8e03287e030c57e8f690e3e51047b2438184120c7c5854199841a06621bec31d196506664c781712eee06641be83b501ea58721bec98f0d2a0054239977904122bdc579836525922c221b2c1590fa227fc0ce8a07158a4ac498e862719ed06660b88cb104120c6c5854171841a06644c783d5081a05c41b241e58e0a016c36882db03bf09440f2875082e3263c0ce841d05323914a7383b924860f3c44493072ec205c4490837d070217440648f330bb2077c53492ed21520e1c41f45d1999609d46814381a10e3d0c064891a86fb248444496f5165642a485d4171879e05644c794e711125d840ce82991c8a0ee49838801248605c41bf838106fa591c97685d303be174479f8f3d1e3a1f8414f8f370f023ce20efc65102b2246c2ec8c65199a333c0ef8cc68bb309d4679824718dd174e0ea80c9053a246c7ea417191125d844008813069e263c0ce829906da0dfc1c0964725da174c0b885d1adea2cac31390a9263505c60ac85d11e263d047a887e102e23d2c7a391e52d2d174e0ea80c912363f9a2e8cff703aa3d4a1e7c159131e067420e82991c8a539c1dc92431c3210dc1e785d30bb2193465d8cbf19a653ec3e885d1140e3dac66781d50302402a326c27519e631bc68682471102429a2ecd0db210e220453c94fa8ba7545c12f95150fb207ac31d8864879f263c0ce841d0532391421b923b041221c43be878b0f0e1e0c1e785d11e9a08741b791f307064a6c53092bb03aa3d947b08e711ec63d7c350851512b9174620e819d02b25bd409f862703e210f4243892f249e174413a8a6919a647d48eb8cce8ba329fc67991f52342341a1e7c34f0532435c86890d321aa0f3c1b791f307060e1486390cf1fe2436424ec03d09390f3e8188f4d028e04fc75c8fa904da153463d436585320d943aa819d1c8a17441da81591902107414c8cef0866089c48790311a7251cc11d860d079d174623b81f12a2a2a54844451fa9364b82206ceb107aa48e468092e9087a22646988aa31542073455796e3033a48ec20e81591902545454a840d094e00a4a4d817d1a724bb43268d1f0dda077c693851f085a5e043c3909e8a3f180469f8c47212110361ea8eb11902056420e8cef1bde089c4878d3887ab0a64191432b804225ba061c0c315310ca6073865528bd09e6576881d15e506664c7819929ce0834658820d04122d1213bd2ed02f2495a0cccb55041208340cc840c84df05040f54199841a06641378321192d09be0cc8e19041a05648d181c308120ee43e8832114c6322c25a8ba116e61fdc503891319520c9430681810329077e30086ed092a15bc28f4199a3460ee4104820d15e633ac104820d15d22bcc56e824702b21f444ff8ae3081206740cc8ac5140e1764218873b2526222485d8df12ec24f9c0f587b9246e0e1c90a8fe927460754a238f328333091c0ac87d10412083450089fd038610243069307030217640df865311021fdc03a8487122624b4497893106520cac4888919118e493c473819907360f54a16882104e209bc2e985d104ee09e437588b91bda077c6db51a3841a3264106820906422bda8d0c1590c02468468690918f4e4ef2687c36d253510360ac93ef196234046878755161611dc20490911a7210345038cef1a7e10c454a91a321312d56104820d1d6232c45a2c32116152d061238394903b2bdc61e8b088feb194c96247f3926225f4497924f125a24443d493172c7a20743f287f50fe6182497b86a10d9e4d824c7ca1d041a263c5a292e5083a2d542228159291627c449b887b090d263e3fe815916aa)))) (q (q (ReplayFast.packedGroup 6 0x2456407894313561aac4878cc30156029c8a790db1f820ac46a54913825a071a487c03923f61262484c1392281239e249878109f5231e09a80d4918704dc28b94c08feb416c76e80390a36203c1559195128a249413388b3214e1fcc33b8fc08bb7050c04e4513899a1262265c70321b5071e26681c688bf03548fe8cc2838f145c35294c081533b7417191410f121dfc8a3914f015215242cf8127064205147e080a702aa44dc90187f482ab1a8428d96fa81531c048a386cd0d423b741d88e2d1c62231c89b920320b624941558a3529725e34a5a88d111b2236c3218513293e180c265897912f625fc4c1874f0ea61bc493487cf0fe2296c22f85db1186055405481c6918f1c0436686a1005a146c268960f150a24ec4a1897512f226ac4cf874f0e421bbc3e786450f464fc2171c1370a320b8c57d8321063e326c63882ab054a416c86d92030a8e44dc85386ab04d653048a380a52ade0a4a171c519026e00b426984cf228e44dc3bc9203229e416c38082ab0d5a0b8a3d2c0ab014e1e9486d48b986de0fda2e7c6bf2711103626984cf228e5d4489b43b191720ec40a38b85081a1e042e7440d87620c845ce88b902964504600840d229a1c7c28a8c1d226e201c421804d2926195c91448b9980222e47b588c70ffe45341d8814d028245047e08775229e47342a68c0a918f22e41d8859d1ed630041d891410a32145c8a6913706421e045c291f3124922e67b58c01076222e446388c98a32145c8a6973d226d231e0a6914091733dac76e8bf518022e1445c91410f12451c49292032d1522e628c84d3229a225e3c0914688fb06bc80543b1876211f2428c12b1f81207609c8ac08feb416c15585308ba32adc561874d15990ec618e8c01158e2ecc2e887f507623daca2380411f82038c07980b526ce302a1d8c31d1c5e38cc3ff914d0f0a1dd415b9141229e436cb7f851705be541ca84913722560ec427793488fff146428d914109d644da3facc01158e2e145fa857d22821e248a386ed183517465c2831d17661fd42e88f6a8feb3b7418e82b50586436c82d892504ce1de4853914f2a7e0b7c895407d95662c4403e8b7c8fc314643f047f3814e04a406547e1826e2b023dac9db262d1ece264859e8f574adc56247a5a9763f02129c6ad04a5174609a8edc88a711cc3b39454881b1e942298be706420c7c5ce8bb3088209d489590db081a17423d2c47d17ce114c18e8bb3088244ac2e88471183e09e460d47558d4a48023a5c29901c91d26a928bed08962f3233fc67f175210fc5d347158e2a11042278bec8e2b2ea42228bb88d2b5a2c8a3467f8882111c5e64653a26e500c7b546518e2a5a0a326c0312a5658c22ecc05f1649174e57a808115a917465eb8bb3170a091c85397692a2a26548a78fc105c2436a2e7cda51249156e5b28b63092a2da22abd47520b5155614e8f6a8a97420c853447d973a300456380e7018e3daa229cb6b011a306a210d2cb15911076adf923c883329c4ade440d83523912204d6f514390f3e91c8a1c872b183491f93b72e910e062c785052c824b421b2c15f28b50ce682b8f67053a435a046c1e1011908360798554840b314c9f941f78b2233f4acc41c38e9a15cc0798556818708140614199809a14f20acc1a908e21f6ca9140c3841a07dc061411ba91611144f240c38236030c104831f15a1046e061811b186a056443d8339018630a44c7819906ca030c08d8c351866070c62c8159131e06640d08a51149a1f3c43d841925e6121c628892d12621694306924b24d225f47769319189e312c62e8b028387056443d842127ad0666061811b186a056443d81990772070c19cd3511889070e0ac887b186a30cc6208c29048e212423e87cf085a070c615841d110e426462783232a2a49f20e1c20906422b420ccc0c31866310461482470236212423e8c3502b221ec4c78c59111626843068e3e823707dc0cc80c318b6108462c8409188a106461c841d1856222497f811a833307dc19c81990412030c62d81c315a10d961da8c388387263c1da80c3187205640618a51149a57844288c45252a31440e18c4d11920c84615433983ee030c0cc8c5b04122b4418f80c3131e0ee46208c33088e30a412388892ec20ce423a8c450bf60c84a31946b18550ce64448a4d0a9610b408d978127ce30ac62692372152032490a883f1e66178c2fb8387028e06fa0ccc1f70331076e30681be8333030c1048ad1063e06640ed83b5131d076e0fb8199018631640618c411866030c1048ad11852263c06181590fa222042238487126225f49f08c51030218344968911048e4e4c1cd8c4b03224b9a0ccc1db033109de04c963a83b703d40ed961d0771076e0fb81db018630e462c8c3304ee1194622427782b222043fa844123b9076e061815903ee30e462c8c331882194c3e884470f5222045278a4b090e4ef449685cf12220e6c12387f283333784061c20d0185055e32c873927c6162c9f4939d1089030e061898f02ae06641da819902b21f3c43d972908da06740ac82090f6a5464a0f9271140627fc979811519ee2b120ccc31f2eee0664204827683335ddc59f815910f6082419c415782b2030c43d898f02ae10740cc8365247225b41c09239083a076c0ac436583321ffc20e81590f9e21ec91c8e4d04ef082457b4199883a) (q (ReplayFast.packedGroup 6 0x18417b8cab0b1602743c493788acb1b6c179950889cb416c35687010a225a9c86d84e51f82476c38844e58d5a557426484f1226e117e661803f127e1262128d05b0d5a453c1288f6b09ca117c85344e5806202a42888267297e236445888c688bf416c01886ad0152144433b8fc10252117a240c78922810946356914f0152139486d8565214e5bfc02d82670da2120412845658d5a144433b8fc10e2223d444e8cc289cb0ad427290a704ce2dca272c2b50cee0bcc7e0953d074a44ac1748b8c89af56ac89b448bae8a3f0223ec0610bb50ec60db948c85c700b405396731146033210ad2c10a7d05d6b45960d2642535a054c0a902ea25740548175042a3dac1d8905b05c6450423e848b053a436ca5d8fc1025a1dd48a791cd0a9a2b0c04c84cb84222c82245c48b05c6450423e80a902ea0ec40aa8b97097615fc55a81410eea2692245c2e3228211f4264905b015205d410a8f6b006e1e941d88e2f1c660a6415b89fd21b622bc45591eb12f2122c89b9499008e13bc8a386a7296609a48539083229e39947e081412f0a5d0c6bd448b8d66145c487447d815205d410a8f6b2e7a232489b8bef099a225a10ac2cb028e039a0bac0a91dba08541628da51ed60b8c8a0817511ce10368f99136842b02a444b8edd05c645042068f6b026e02a43d2905b09a6268410a440d85c6450476e905b006202a416580e7024e04fc7e08059081a132423e9147124a13ec043804d114203a43ba89790166453c73290da88fb1e04054440d81520b8c8a08edd081a1e044928b7c85c71e140544215806253b45a34175a40644dc28b84cf17dd05565cb8571173102a68a684cb1ed602a48a0851902aa05d410a8099153d08560ba821502aa45342658f6b0152450428c920317de44dc2669147064254da10ad14d09963dac05491410a32416c1558b97064205d6265914d1ed602a48a08519103905568a684cb1ed602a48a08edd0fc205542728175042a13ea0bacedd02aa139426480a92282132c7b5914d0fc205d489b8215864247ca0bac6bb026e00b428c86ab122a230c9598299000e251411f88a9009e11f40424155a29a132c7b580a905c64502054c4cb1ed64534054814d0f12451c350815520b60114a5891370072146c5158ac102ea1324407892712860a64152899f2a66436c362854722a220fc8538c050d9e1c7437787a312e905d604e806110a105561d880a90f12451c2658f6b229a0aac0aa84c90ffe13ac493913682ab1e248a3814d0ada38bc719877f229e055413480a1214e06f40da80651af6098ca8497852ead055636687010556085435080752dca52d4a5c968711a2236c3019137113a25eca268047260a0e4c378898322a2252c3d184d7091625da054c4cb1ed6453476e802d0152159409381451f82029c3c4914702aa44dc363938f23e6485cae685ad05320d3c80587f3035e22bc45e81748acb02a42658f6b1dba00b48a685651f8204a44fb8ac10a3644dc8f9921705320ac41c1836f0fe6436c805910d1156054c446456581523b743bf914f0f12451c2b2826b214e49cc2a382fd00d6097489590db073e0b7c62a83f717511ae614c823e8acb0ec41098ab28153132c7b5914d015213962658f6b229a13244b687f5226d132e8a683b109ca052c09f814722823f0476e84cb05864e0c8a384d323e644dc27d851517dd132e76e905b09960a6414f90db016651b4074914f009a4cdc89b44e5a29a0ec407382b50586436c82d86b9288e01040719439016a1cc48a0891b09ca451c134854b14fd13968a083b12932139489b85650a2a28665fe85791581246e559857f16fd1cc65288a188d73039c161905b056a436c14c8edd099645043988a3511a247dc35c8fc10e22246a35cc0e705320b0c82d8a3511b625ec35694490d7244da53fc6a722823f0400b8e2f1c66453c2b3854d05c246b44d989b11336482c3888a7f04d2089c04e9115214e183c0da95db02660ed45754a7f8d9a1bcc2648fda94f315243d949978d4e1b3c44d899713324864469825100024662531c54d2d65296e1d2912a94a3051c0208e2f1c661e248a38269214e5d0c71b8065037a0274aed84e3149f0eb42fc4a198082051cad190db053e1ab43818789228e286426484eb226e1dfc118914f149b236c525c97b29ad28663c491470082051cad190db0efe453c366955d013a3f040329245214d280e28a91948e631e2449246b98f121dfc8a3914f09a2535a265d05b1dba38bc719856d140644dc02684cb124a099cba884ed09be429caaf86db256a1cc41d695c12bb60c7c18e8d76899701342b686ad1dba00c451a88d911b6229c44e897b0996286434086b9228e134c6f386f3010e429c36680572e82453a50cc04d1dba4e2491484c90c16021c02b805900b63f04853867705fa494464a44cb824e15fcad184cb0e49280e82d86ad1dba133c28a92b3232a250c49289ab19861de48a74a0185ce3bca4fec0cb0afe034a4ddc7852281268682d8edd053a1dd486d914f29761e047e09147124a1a9c366898face64c44379496f81561c0c8058725006a47fa4b6d05b055613244b6914109d2451c492877f296a453a4b6d05b05561ab476e802d026e146422f80d5229e22bc8f591990ef224924aec6c1058a54ca493c80f128626ac9b1891b8efe453a489c0a71225) (ReplayFast.packedGroup 6 0x269c0a080611336027426486f2842f02a4066914d01a2451c0e38f6b0d4200b410b90a7081a450409b93be881b1dfc0664217815203348a680d1228e071c7b5802d01aa1a842888217062a151c14c8fc121b61fcc381962881ab03448a380cd20b6035449282690a95035605480cd229a03448a381c71ed600dc15585112dca236445880d50efe24220e3c6a10a2205d486d82190e06071c82d804b05861034ad9823b23e6454489b848909163b7484190a70d9e1202245d1f3226e09acb0690a7127650cc77c836f11fe402c8868c5527d510360e3905b058605d486d86a1081a3b7484190a723e644dc3bf9141099a5314245440d838e416c161804b0a22085c85384e52282379c4cc893d2c1a1032272c17521b6144429791372aa60b641f58fc0842f01d417f86e1062a09848f98fc100ae44dcb45960d0066251445480870262338a0e3c17521b61c0c288829f038e3b7484190a704d2420c85386cf02ea436c14f87030d4249147e08725134e47ac741803b2dd2402a0e3c6a10a2252dc5a3418581560a94069417585f21c4c12840d18ef2033610b914701a203344ae8edd058a36948f98f6b226e5a2c3d286a5118626ea066c0d10152416c0c28217228e033485381c71f8252ec86d829d1ed614cc29c8175228244dc4a184cd133e226a0e3d05b042e451c06690a704d203448a780a90a22534446f88ad127a05d47b587a5006e23b20bac6a70a2214cc29c9141226e00fc28940cda29e085c8a386cd20b61a9c0c280d10152144406690db053a3dac2998539228244dc01f84cd093224ec4a18979133e39943798fc10e3a2492066c217228e061482d817501a2453c05485111c5e38cca5d889505e63f041e082bf24da1c5c7b58017014a02ec01b84e52a12541c37283910ad61e148a0812d038e15340669137115e22cc9188b811202258c1fa82270b06443410d84c90762402a272d1470152144476e892502520b8c269968b0a5a450226bc6b3007e099c02d84cf2cda5332172c059026203ea0c2d05b01a202a42888217228e1a9c0c290db05ca429c13484d71ed61cc4a0294b289af1444299853909ae4502172c0d105ca3b748a7870502ea02a428884e51ed61e9439888ab23ee1c4413f8fc105aa0b7c52d951489cb14cc294871d0082051c53f80e085cb02a42888b4711b222c44a187312c1a0b920c2d05b042e451c353817501a2453c05494bb1f820614853826929a2237c469823129660b9689b85391ed5061682d91470d4e02a42888e2f1c660bcc15f926d1ed6005c007801f014a00dc06988af23d64664b098925069e098412e86e3073e0eac3d8968d037a061210bc78101a105d6068873d015103468a780a90a22453438080d1053205d410b90db04320a9414f8f6b20b64e0cad994db2a66451c8a891f30d3e1b342729136842f0a648a687010a220b94a9b94db2a66151c8f991470d3e1b1485391370d9a454410b84e58912120677c836f09ca402a172d14d20b60aacb538f6a82eb034414c914f229a1c0405485111dba0b940ba90db04320a947b5804b2706451c35086cd23e644dcb45803312ea56cc11d915106de1e4488641759dba453405485110a8e429c24091470d4209ac8f98174890302a49c191f30f121502172cedd01a20a648a7914d0e0202a4288905b0d5a0aac7b582e5214e099c240914702ea14bc2d6914119f23f02240d14f04ce4534068829f21b60aac7b582990e0202a43d18fc105ce120489b852f14c64502240d14d266e12023d1c13f05ee0c8a2d6c04d07d50b968a680d120b60aac7b586ad1dba453c054851105ca451c49281750a5e1e320bacedd02ea44da172c0d10532453414f90db05563dac05982f305261a2c59c8717229e02a47178e330cee3f04130959d0f12450499b854d226e14dc71e8baf05d244aa068d14f229a02a428880d1228e4d8c4d189a723ee47e42d682e51dba1e8c85387e121b61c442568fc101563dac16197448fc34e4415886c50d8e454489b92211df2402a3d1c0451c5e38cc2a3806521b61c447e081412f0a0bf4adb809d2a0e06843078d7a85cb16b48a780a90a224d8c4d588b1134e47e44cd89a3243238bc719960d226e1e8c853826b1bce0c1ca68914105aa5bfc1728fc10a4214ac158912b1c7a59e23d1c0a90a22151c8f990db05863dac055802d01a516b68a780a90a224d8c4d588b1134e47ac4d191f72432416c5a38edd0b5a436c3888fc10e623dac38e90a704d25a72398c03723391c7617e86ef80c232542c5955c8b5b02a42889363134e47ac82d8b471dba26ac45889a3243216b485382692dca53447b58fc1056a5d122d6d05b168e3b74054851105e61a5ca8382511ed600dcb0980d3014e3f041cf96e92d19094615a93d481a345348a780a90a2209449c186bb1ed616b476e95372cfa4e4486d80ab0dde429c25688f31162034c06880350072049c8059137071a528c278865525b20282377c6db0bb70c74a8445ada7063dac8a780a90a2200b42ed86bb0e02151c15890a7047e4a648f982170da2013c89b900b09121aac1c2836f22a2139688692210f224f6a128d14d229e02a4288905b04a23b742728f6b006e16b42edd0db0156034c45591f70e22547c7e086772dfd16b6054914f229a094476e84e51ed6159485385ad1f8253ac24045ad8282))) (q (ReplayFast.packedGroup 6 0xc84485853112ee312c3378c648ec71d8c359877f0ef232ec3ac87650ebe23fc2a594fb0f2227cc4859693186a5c2409982691f4523fe6ff883f124223fc02080e3004225441dc95cb1fc523fe4858769818623fa3b1c6b30efe0c743b187670ed2039c1958015188e246e8da92610cb21a14a498637272d1ace35980a88fd7030c5d946b38fd61acc09f891d11db030c47646b38fd60c8c48d878d153e2b8c41f88010d6657ac2c8801512ea1ef41dc4ae38f222d14a7d46b38532204ca09883f1242195cad894390d652a7e66c8b452425246e1918789220232ec48d86fb12ea152ca7d891d195204ec54f969325ae511a4bad4131242200490a86230e324aaca2c802101c5246e48d854b29f62474654955d02762a7a48dd21527be4cca420d55d2d26162ca2347eb8fd602a606180a88fd70c7418f82d519661fac073878d0b2e14bc4d0897500825db23f5c31d19660c7c0738789220225dc65d89210a96210448d86fb15c64eac18087ea908321043e585f327c932ee0618908996f1b84a3b8261002e35647634cb1828e0104ac64c97992e3b4a654d09d21a20b6c89e4c9b80d632aa64cc4d10915246e2a58c990b0215dc48d88811a5d2b8e0998ae2953f3ae454f8ed89933348444288811a39325e82882672139322e82b829f21ad30e67698e71025a39fa614cb09228a3eec174912495d3268c4d391f723d62a8c574903121a609b41184ae995d22d1c82b87111f312ba68a287111f752a8e5518ed88f4701ac64a46b392161e8c359913122665e3476846b3921608c435988db113a30a461c914309a22ba261cca63235e435a4bacc4f12ea30e457484d11dad30e6a638c391d3526864d091309907450c86982a51ec531f663e912f09a63b4263fcd131106345263ec4cd099e3b52637cc69087209ac84e4c698cde133468e88811a35316e2be857f18ed1c4e370871305f21dfca8b826128660e7c00b8ec708ca4baca5e877098b331649718c5104d2146482a4c59a28614647b149fd93fa31440968c539f7609a47cc4c519e4609a47b14c4f95d6450a625c97515c65c2461a82d90d4e3ae409884d3221d31160a380a09327264c44188771901310674d8ed718730a7c75c4c35a062409416c8f9892ef25dc89d4c3385d20b7486b4c2ba1a60b7c8924c299dae3b641c98ed48f47415482b90531d361e8c8274ba798d221f46324b55a28a434c1708fba969f18b43198e372a0e5424032809d034213cc9a44b4592162a3448e4b3fa19a413414f9126967b04ac09a8e7e94a33d9c7a182e11e0d234e12f825d0d02003411f47f5952a1fd446990a0926724cc89d8a511ec92c368988f5f054a433a3faca950fea09ac8a1851b1ec52c2e2f1971096132c241368ed91cfe0ba47674b09a0ae3e64174904c9533265412e825f0512594c340947e92172a644854b079f7a3c1c1558f98960b3d7c155904e96070aac7ae4af784ba097c00b8df495eb2194b2988ba95e746dc45d886a95db214417d8ddd04c525d64ba90a095d7414c14f90d295332a64134826b1d352ba68a4914320aa435476b90a10d4e4802571cfbd15ab3e6414f8fa895a31a9c1368b3d168d2a8e75c87111cfd2a8675c8ed905c239fa54fc2db1d5d2a668298ed504ce427a54ad12f1da209ac84d486d912e199cad7886d0bc65702546d55d0b225a4a542d5152eea5cba53fd125213209ac7674a638e021c8c1c986ad20a5296e9e5966910d5294628b913094570b4c5824a03a27641441558f6093fb3ccc0968fa2926724cc28c85151ebd27de33b86db2a123ef476b80590a9a04c4ab2491d923a428c84382e11f4526ee89e90d105c20b6c7dc8677213924764dd891d05b63efa4ddd0d705ce3ea24d0d04f053e433a4bbd0d1053e41424bad025053e421a4b7c4d11de525b65c48bb7048e2f6a4a1c211164d24fe5c288831711249e0a9800a8f331e643ef491b9a66220c6964915970a21f45c5490f804638e407149099212221443e8c229213306c43d8c1e91ff2e1c4428b8491db2ed44428bb291cf0dbc3cf48df802e003c04f48d38a363cca455c8ab110a220460e429185320a42464d10320a20d5c80148c78cd25c9a461d35503e51b7636e8770917b005c1494891a3f22242459c7130dc233d2457c0451c3922ae60d88831841228e60188851801077e36881de91431964a1848978bd218cc4324895805a021a428c46f2b5d061605b818484030e34100481d903a306c611887518412076b42941c8fff2b244428ac684030e14a488201077d1fd67388ed70a363b423f0c70119f11e9666b8cd52a16334a3d1c4d126d51e462898c7d1106320a398ce291c3616bc6d0471da3ee5a722a5c533161a221458445339102220c58345139102221463f44e5899a280a245c6b3007e1264990889a89031ab4a5b8a34881b13448ca4217899212c20c2c3092b090356ba89130819b1b44b5894e2815303343ba80a881a301040a39742815303340548511229a03448a386a1038e3dac06a81851dba10342a086c723e64e44ae6829912de436a0c2c21701aa02a4066914d01a2451c0e38f6b0a2200b413590a7062a151ca198fc121b644ac1528185240a537a10bc0d5015203348a680d1228e071c3508511042e3b748418045214e1b3c3bf85410d8e47cc9c8829921b61c0c92287251f82) (q (ReplayFast.packedGroup 6 0x1b8c41f9215071a3a340ea89088b0f2a844764585870a20fa298c0d5014628ac1918fe305f60bf433484530a624ad40f845318d0208f41c2883f188d103610f8065008a49d4a9986810d0654241218aed188d03ee05186db0cee1db407d831d0a6254242064531814619dc3b680d514561aec36d821f063a1e24a818c51001a152cb3d883f27f24a84a308950881b028c33b876d01f60354550831d0f1230e455b40fb81aa28ac35d80a30cee087c6598d5d23e654dc17d876b18de1e24499854118a22bf443e8afe81ab103486a8531024e051c09f814b1dae3ef489d866f01aa028c0a5913b0cde051c76b813f1f7a0164093832105fe1b84130913b221614443bc914309a616244af91f9114a583489891f320aa00c4136808681ab0164056913b22920b842a680fb116e258c49585870b0a399426484cf0a2203548a14531881a14c486a82c320aa0a64051831d0e561de437090830efe0c548a182611dae44ec7de8057168e00c413684d3026254aa395c31d0586415414c8e251c4e028c8a4872b22861e344508ed71c6e32c448dd5092a0e06842798d7a914309b49098b3d0f221f6cbb0472b8f1227dc89d45db8cb24fe2298c72701465d3c20685db014614c48a180e70a2232cc3c691492ea6165c4d0832321aa1c1416a82fb19622cfc4508ed68bb7039c051821f0db619dc3c48fbd0e5632fc89d8ed70262152a206c0a3081a0bfc37091c9081a1dfc05182ff0dc2087c2ed832104c2442c65f87f48bb710343bf80a305fe1b8410f825f04c2007497a891b09cb311c85f8fe2881b176c3c6814b0146103417e80af151a545454291f109ca3364909890f228a09b482b490f874a30ac136903105be4132272c0a305fa545475c8ed919b20b7c1d28ece881b176c3c6814b01461394161831d081a38dc65895092a0e01045a781a109e657ac623950110e7210c3108d7a881b0a643c680a3121e21cc57492f50a2214bc49094fb1546451482b913304da1032574c0a304ba2b46bba8fe290e70a64487887325ea14442978cd91546451486b91330d421c0c574872495471c0456882e11f762a8c7cc4ad1a062434c551c26d090121ce14c890f04ba09843658cd910e6451482b89bb84da484a439c29913763eec7cc8ad104da21ccbc649bb98660b841d290cc921f3ae476a8aa31db22a8438188f50d9a22744958a632a1a1d42272c5db0f1a052c0518cb301ce5d4c19185110b2e0b5417d8cb109ca2bac64589a1167e310438088a1ac1a58844dc44e5ab661392393c00d1b45176e05186db0e4e32cc2ed87271966228405186770ef226ec7d48321014619dc7df86db043e0c74a81953f001a4bd44368fb7121e0b7c3d249bb8642028c36d821f0f120c74a81800d25ea243c2a58131137653ea450c77927063a6c3568eb90e061c9c65980a30cee2a8c47a889d0e4a144419092f5063a540a395c6770ef21db436d821f028e32c4a8480e70df60bec3b588a1188d1c9e051938309062cfc17d953e8ceb1c9c33a872a999b0b9c38081de998f17dc9ae4cc3946a016ca954cbfa46a246a121c83f12a2090a64fc865262a4aaa64bd0d129123d82640c8012831252651a89491bcd31be73882a51d7131660988ab698af00c4a978a34956f030c55b4c5198a23d840948fb898a304dc0988f0698973a6c1558e70986b018c0334b45808a567a439c87f10e52cf63c892152425243e9ef890f236921ce4398c8081c30a640704b0baada4aea571c6272ef5028e05180a8912b016c44a4a9f836e315c04d48ff967a3c1c0978e709147314479947ff847a08ec34193ec8ed304ec73844db8c4a48b2104c625270d028e05187f4838f189c9cf40a3814620fc0e382b111fd071e3b480a30442071c104831f0642327c38b92a709b632ec0c18a9f12662c2ca4993ce89b71e240a6890a8413028c0e38cbb018620044218657041217ec17a92150bee20fc49087a12176228c3ff8ae30f12242c03a8fe328d207ac03096831956491c1098c1b1826136c5fa4ae3968a1e32104c7790efe27cc5718c590cde2bf41048c00968b24cca4c8b0b992e4b8c585826720aa14647914b0b9dae14647384ae3a4c218dc6514a5b833a07ca051c7f501460c840e389748147028c3b447f5818622aa051c0a30a96082445540a3838e28ac41f93bb038e28ac41f838d014632ec49094130cae4e3c52d87790fea2a7e06188a294b748542f185f72f35028e19181c7145608747f1868714b60c04182811901460114a0f8114814728ac10e8fe30d0e47cc4ba8c4719ce028c66886250c6e178c2f986bb0a8a13f42cf878c92eb25d45154a5b86463f8c2298a2b188e25d641f88ff870a5d6a3b1c2671db91ace2398fe2838f02a40e382b502ea1acc0a58147063e1e34128938311fe1c5c59c80b30f22311c3b18d5115e6225c0268e3d0a6e03a247fc0b323821e3493080e9009a1d8eab78cbb16162bd2359c1c7056a02cc07381750d660c8c17a8a5b188d1ace93092632cd1071e05481c70586012cad9883f07d647cc9c186b30296051c18f84fb29f61e44b848c6f15291ace0e382c30a63012cad983eb09cb20fc1918c4708a63f8a0e3c6b30ef21dfc298914d214e436c82d914722821c0c367829f04d2071c2728b73248a44dc19094491f8114c6359877f0ef21d8c09f8147063e) (ReplayFast.packedGroup 6 0x6747f144839e2a3d7c2d78f68881f00742078483058a2574360821d0f021e1418f8da5047e47cc27d84f3009e32a465d90a90f2222ac54a8c691a791bc62b1886309824f12241c40f0de200744ae87850f020b143609101043a0c8c18094512426120c53f46f1803a103c6d2878512ba01bc10e854b0dc742a465d45db81862b1a279ccd929f613cc8544589a66a48522b5d0531ec60a748694565a09a433414e8f5c89c7138c90992ab167913ce534888514d9103e00e80c3081e13cc49f440f803a1e143c0840f13e5144e1658d2889e7030c48a90a909c729644428a5c881f030c00e878109e6103c485814106460b2c27144f3881e0c0427987912466484a279c31d063e00743c28781121627ccba280c309c7228c3378139158d103e48e840f003a138c5d38c6714aa42a2272cc531f45138e00e87810f0a27cc66c866f14d242a4a7d440f923a00743c08785063e138c7d18fbf1f323ee47dd86d10d4e09a4061840f170a21f444285790cf254c437844e3863e00743c28781123a039420784e32146451482b913d00ba1a9c77997050b0215f4289873918f1138e48e84e3213a4144868913900ba1c14353970510f6077a271c54d09c631ec9e992df18f215f463b44e38a9a21f444285810cf226cc4cd88e10dea534484f440f93f62b74441887d15be42a457040e5863e00743c2878113e6030c07289fd0cde2b1a072c01d0f021e144f98133121601044f9840f0a9a0c7c18e866f13fe0394580440fa1464514134905681cb4dc49e9801f01c910360d68a1c84870aac7b5401d803a02a2051c1ad18ad01be6288c38803b028c00e82f304861b8465b88b3062a1dfc2c38261297a0c8403794ef1fc5090e051801d0a8e103482a82f3081e0c8457b94f10486450c3c6814d13763b5a121c0a3003a0bcc207832115ee53c49938cff043e1b6c2b287890486540a207c40d014600742a3905505e60c8c15a840f22861e344508ed709c60194a8486970dca1b8c7f1977509e6003c395440d81460074389840d0642007405182f309ca01d42b585890bb51cae91c82968bb701d42b5801d0642028c17985db2cb6005c57445db80ea15ac00e82b50642103c051854705e6336490983a5185115ae00e82b50642103c051854705e62654a8a825d04be2a64037856b0f4a264c82c8c288ad7028c630878d2a025b2493186210c4635ec2b5859f0c1e0ef2272c01d081a0c8405182f309c613942c4c18523921a2c91c968289cb1034190801d056a103c27182990146151c17985892a1209847388e9b1db23b5400b965b09ca236c44e8a631026311a2c4c40d0642007415a840f09c61e3405182f30d161b94371825b0b12176c04e809b09e6225c52045db801e0a5c96a8fe289e7027404d84f303425e3c62388432a0218849a44589881a0c8400e82b5081e138c14c80a30a8e0bcc7388e9b1db23b5457484e511b6227453188130f4a264c1d28b0889cb0074051854705e65b941d28b0919b1138e051801d05e65454a83825d15323b6473f806f19b20ba482c8ece881f028c00e82f3043e1b6c33b85650f12540ca9e876d001a005c00c965b26e2103c628854b27be4fe42ed9495126603ea207ced91872030c2e8440d814600742a382f3196624e457b94f10a62161c20684e30f1a052c2ce859b081e32e425884e51609161e370958327b114c63408683117a0982272c4d1194a146c4dd8f2289c7028c00e82f30645103e2a3840f02960534625440f8a8e0bcc8e58b5318960194a84809d0136183c0d093491b7e0aac6ba440d803a028c993876d05e62bdca78821f0db615943c495030646090e0a7910b0bb6311a06ac04500ca22bcb5c809c803b007405180d51456103418e8321081e1b8484183150efe098476b800d18a2090c2a5440f881a0c8418e801d0146035451590d509ca389471391490f1a103c76b84e321aa028c47682df24e6449a207c065115e011448d809c881b007405180d514564354272914323e61034370908305fe1dfc1308ed722760034269823f04764f9c298440d996603540518a2b23e62c3400e90d509ca450c8a4878d081a103c0a6859d028a3b5c7de84d105c2030c5d5440f8646103600e90d522921c1465980a301aa28ac27291431eca02ac16a831f05f60bf47f1840d29023ef40f08ed713720164094840f136d13967b286770ef21e247de9149227604b42728299063a27da272c78923e635744998541063e03ee0618ac0803b007405180d5145603ec17f86e104c20034a8b831506421394121d665107d007605180d5145603ec17f86e104c200740069083043e32cc8f98d5d047e320c6378b0d0d06134412185318efe24cc2a084fb18fd03ee07d80a301aa28ac190831f196647cc6ae8c832c562c343c6814d0b3a051463784d112ea53ec63f851b14a103ee07d853101aa0c742718587063a028c39595148b0f028c298831d01aa28ac07d84e323921a34100883e89c728ac271807511fe152a271c0a3107e599400682610d1a0806b328053040103ee29880fb01460354515831d0f1a161c03288af008a0274a8495070c1e068427186810dc65e3c12095eb03ea21cc62345878a620c7405180d5145639c42c391c92a2a1a042c495cd1d1a07547f1977510391cae5688c468b13028c298831d01aa28ac73885872392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8346054159937207e41be80c31156064c59181fb02b22daa252c60b0f61064e0618b9d0186100c2158bb316462f5c5c2867f03261f44243824725f112369c986ed00fe273c474827086fb07e44dc840306fa2e8421580c3110a2fac5db8441040608441098b6f164e2b2c1da837f17b62fe48e78b8886ff0dfc976437d937221fc061837d1fc602341908b5886fb030c43f860503f226e4108821306fa0f0421b8699091a1294061887f08060ed45108a1f0cfe0a148ee8974891b06743fb80c310fe181420187d1087e275c50387a1091a0c844fa850d158a18340c092d9250606fc313836d1582011c0f581652762121c56195a712691a664dc81f90c0a21fc108821306fa192e1e093dd086d0df6061840306fa3ac45128a2311da0a141da8be5179a19fc848437d962610ac58d42858c1a0604687869883f30a141be89db050a0df448e808d03f222aa142c0c30c9630744dc80c30c960a144fb810b08e628e44e189d9033a4c740be8a2d0c4e18ec5c28bf51a7657943768c130f9a207a142cb9d050a2f9a325c0c30c96084c4fb810b1595192e44284730806084c4fb810b13864ba498e88ed0c4e18ec69d95e5158a1f3432549f788e607bc0f8863b0bee57921bec9fb143a040c1be89bb0c8a030c2018b5908562d843fb8fe3076a2d7c3e8864b13ae23fc3d081810c1a4b64941862329e62d949848b670ae227dc8ef49fb840626ea1bec37d0207040c49f89b982060a644dc89fb086e3ac44fe49b9820627fc4fd89b9110a017c1088b3693ff030c0818a5713f527f6061820316dd27ee08189db81863072081c9b90206030c4cdcc1b04062db2081c2991336276c08149f38882121a081c9f30c0a266c3fa80c308060ed43278b5f29f2040c5ad8447277a121c3d3893116d225f40c0930b16ae27de37486ed138a234a081c0c30fea193c4cd8299086e0ed45af94f914162834253880d0806556c234810316ca1c7c9078b69030234ec9d1862706da551495d49f393360a644dd89db9d6210da4ddc0c3169126e614c8e7d086d2686a338e450bee2bd2081c4a72ab6040c2f185f725760dfc0df499b853210dc73e8a1c8edf1dbc42849959f263ed41ab8fa093275c7c6184975979a475c5ea407b80f601f403f8b1c92c709a475b407b835a01ec03e493f81863082499c0c3181d24760618b6e8ed70c8421b446f88de1daa325c7a70c964f844ed942c9237030c5ee92b717a9243e0bb956c91ff030c5b448ed81862af246ac0c31561234e0618b62918b030c55f45139a461502271c4e30a2522f66a59424916f507c72748978fa24ce20acc159035211c46fc4873818611442258b5e894b0ed455d41f7894a07da3dac7f10f9e1ed48d9484b8c9e2d7a3c8cd7b2f091db62288b5a8e8b39b473c829f1cdd1bf606186fd17551cd65da8c230e9a3032384d2d52dc60ef237ec0c317f62fdc5fc8a7717e515ae3278b588acb04c42a68ac28a97016486f44e389c60a7c14e8f888a2743dc7a782ab2075138e83d82a51e590ce63538a4d168d0496269952b168d02a600e80a881cb2b5c96f8ada80df132437e401d803a039403782fd024a050484195092a0e1b9419187850e76159419c448f891e448a19cc2fd02425cbc05c8562824b039403782fd003a04943ba854b2a290496092806f003a52ec07282fd0cee087c3ba87850e7642a43968735220232cca8a851310e60ce4271890f19b1123e89e82df21a108fe2bf8ad6824b039403782fd00d6007436082c5047e234c18a9785001e1a2c3728323028a123c3a287cb024a1596bba8c46891f087c371440f98fa225a037c0e5091e01bc20790832a0e152e62383a510d9103e247840f0ad60072037c48f081e00743c2854b00de0b2c191454b881e15942a5456b8e760c8a2b2c0e5043e1b8c00e448f81ca087c17f876d0ad601945768c4701ca0bfc10f856b0eda0194576801d12ba0bcc17d840f091e1e1418e87391966139407380c71ec2159419c85730afe15f4425879125be34c22b5c0e505fe1db417d840f043e00742b582cb0e12311c57694510e6e36123c8cd1b10f6347a384c56b003a0b2c2078e048ad70394207821f003a1e14037848f9976123c2a544f38756293a247c7670eda1622207c0e5043e00742478da50296051c207831f057e1e043ba84f3116e2d54550826d167a484c99a8790891f039410f801d091e1db41908781063e32cc3848cbb0b1213cc3c8856b0a620ec22b5c56b14a222dc14e826d1f522a846199507074a1592384c01d0f0a1db4072821f11a647cc65d85892bd64a7436088d30e8a1c24af548b7a0ae3e64170903091671c3415e86c128f521ce4398e70915f00cc99840e5891e0392450c0c314711da645081390ed104f609e96929147030c60d48a19ec204d47694897a2723b4c268912c90e73ae414e8e9a8f4b0114120448f8eea0072207c48f09222312072ccbb003a103c1d886c101c90ec6a5d876d0e1a088495594512ca62352072c0e5003a103c110870d19760adca5d876d0f021e14854831f24da56a457a8af329e2005c1f487910bc617cc955890b0d7a57c41dc83b1071d039600e840f056e32ec11083230f0242a407287908e271c3438995a889cb349c43d887d1a490d16008834481cb103c00e94bb01ca1392395d7771fc51c4e4038d568deb) (ReplayFast.packedGroup 6 0x19a4a8a89072b8104162ca87f30bea068c08247f3821a48ec67447cd8c4e4a5a3d5c46b0f55109e00e842719651eae54588bd2e151e8eb4089a082930524546458991121622171c12905c512461348996886f124421b44319c7210c2216c42d24c112761ad849c8edf040c4e042d182060b422a5c1310a951dae09389c28eb7030c38a46fd805a1fca35ac6a129ad09de30782768b0f040c1dd430b8616161a184c30919351a1e17e87a28c97040c96945f7820649ea2ebc1032dcd173e08193e68b1f040c952438f82060e3a21dc103087510ce0818432886b040c21a455f8a72173a22cc1032dd5112644489d48887040c733443789562332218c4ab089105ee343817a885b38e4824442584d629f20d8c04303610dfe40891b0818b0314a2e4281854a0a02142c41b210908362f6855e823b09ac404411b880a49da08ac2672bed005608c801502290076438801c8207040c2168431023a030c2128c01050a116408d8b6b041a0c7ca7b420d97ce2dac221888910022e743f5867b041a09d43a38765181603dc17794f711fa192c44f939917e9046e0818431050a4b24191811d02060a1496487eb2b960e6c0618b85048e2224bb08431173a10b45f3827508b2306c2128c0111ca0dfc605811b17ea15bc21b445981860474591952902060a14ae583bc884b040c08e842d11420a144008889122e339c3ab42858206047421680c303932f9c2018c1f088a306c4848278821314142c7810925a2072c0e48d9f005108362fb96f910d1082e1da89c2838310f4919867e823b04741058fe2823b0474081842d0806030c10992c90382082c55e8acd076a21f422284251575082e18f811c8383040c08e92c90422084c061842d08062aa458d8b292e5221f422287fb0bae2c6208ec103086210b40618203023a2d64a7c8cdd16c22d6c13a81c116da2214444867b11ca245ca338b6716ca15c43bf90f08383030c081842d16c22d6c2208403085621f413c8b6c823b084c061810304164c1c2168403023a2af45f2837f0c822f7c5f488850382572c472867f041a2f8a0e0c103085a28945118be906fe2f7c9838be50c822ea40ce8bed0f9e4dd45f19225021a1d6c3b0877d03e207ac23b86270c76264a08ec10308620c8c081842d0186082c109811d2b9619fc4448801260e0dfc47281c10c0a2214142436da92e477a142c0c30206100c24389352c8e261c323865d2afe2fbca508bfc8383040c216820b042604744728e19033a48ec1bf88892b9610c472280c3147e2ed45fb8b9f17b2303413a8575216a0db45c397612536091c95d908b27460a1208ec0c3020610b42018715023a2b3443e827915910476081842d01861c54218819d1c8a4c1c409840308ae0dfc484811d04ea1ad41da8477281e4c740f881c1021a051422c8c1121ba15d45fd46b5820610c44098457121210b42018c23076a11dc5ec931d03824ab208ec2f117622ed45dc8a17175617f432087fb0f9e4c4c2bd8575175a2ebc32c8739021a5a4408e467b91122004b1285fa8c97183c04c931e886f1bb4845878921190a163bf92148417040c2168403018608444e18b1b162a28142208b250c0a2214243892d126a49a44c3948b1652239444489171642569458f411d8a0a163cb1381091a45046e400866923ce2684722828f017620d451841038236276c081811d02361dba08ec11b13fa046c0618a570206046c49f8285039a082c201811d06fe1f34b71889925d21bf40768933087a52aa142c0c3023610dc1098ace8417030c4a1811b8206082c08d891c82b31634aa7877527d1046e105811b018630b208dc0c30416046c0ac8299086e48e4142411b8416040c62384030186046c60d445b818628f21cdc0c317ad0a1643b84030d6a2f5a0fdc1fb1899082e081820b050a0e6a215c0c316e10da61018b58850b080c14288750416030c2018b6d076a21cc9eb4285943a082e0818369041610ac061846f0186291c524888308060dfc9749239050a2fec21e8bdd18463064301909088570da4081845a84170da4081864b0ed62be41058bec86d326e41b4867b2472100c109977708562b943d5467b93860da64dc810308060da41bf92e911325ddc91c843d0f9a030c3f886450dfa180c33d8d6f0aea303495b8c088cf7030c48d8bd886d326e406188750806084499f923906d219ec58c49b98ed6030c3258213157926be1088b1a88571f34215977706451f360c0860d033a5b8c0a081be8c97192c08189af018611ba325c64b135e3f8a325c9af088a192c1e084031372040c0ce87cd1a76189c4f2d31d13af0c040f549b984261eae06187ab1591116e061845a935f0c8464949759ea60aac81f491d8186307a43fc0c316d5207e31392ce8f9b0ed469d84772765056606181588edf030c612469997d248e45b645d793ca496a237c2131599116e1088b288737030c1018b7086fb18543098a5e82b32f9c2158b9c8207040c06181591835083699194a08207030c0ac810304262b22081c1590186040c1908b9e83f30844592419388de1dbc00a415982b20ed44dc80c306fa2e741be8159018622ac0fc840308562ecc60e8a39147a2f5c5c28be70cfe1f441238487140e24b44988c131222254c4be860d0302116c97b839b26524e4c5b585d70f422fd414292d925062b1c3118c01135e)) (q (ReplayFast.packedGroup 6 0xe9433486d70fba17e436f8165149a131404e8cbb0d961a44347839110261e342cf8511269e513c06180d3210243148c882531e01034e2e880d3072619d409a8efe81a7268c4d592191162034c79f8f5314a20b6c12740d3826a034c01b8ea88893131c22445ef82ca17bc36dc46d1fc517be1d287dd0d221a3c52681a10c1a195c2d294130a3e17e426285ef249a4c3c23d45ef949a06842d2860d0fba0e940b2851f0bf2131404e86df0dae1cec32b941305324c1c4ff8c5d0d221a3c40989d5005228c423d85ef108620fc3c6859f2d8a082430b86db003a249476e905b229e5e348a646db8daa28346358ea501862e943a68bc08dab32ecb4645ef8d221a3c52681a10b4a18343ee85f9098a00a439d93070cae27fc34085ef05a6467cb6288250db517be34581a12d0607aa28fc5ed2a021df43c386e6832f48e41a5416582ca4c1c32b89ff03421a44347860d0b4a31743ee868b149a17bc2e281970daa1c4c412882f105217b436f84c50dca29fc28f8029152e195c2d28321063e355c7a684b51a122e4c5cc8b9d172a2e342028575195120a60d085f90c564a9a389d3070c1a17bc36a8a4d0cae065c2e181650fba06849d688432f1e29fc26d46d5828e4bf22f7c6570bde05e40b2930713fe1a44347818306420c7c21186d50e7229643898e331bb60a9c14d8d8b057e381a389c16502f217bc36a8657149a4eb4ba488290d1e1a440c183210e7229649838423063e27fc2d287131b7a155c52c80c3082e297236ac31f0d1e1a440c18a4d0342183498386570b4a210c85d862d100e21646bd847b1e8917be0bc8165260e195c4ff86910d1e1a2c3408a4d0b4a060c1908783063e1b542588a592e9220944168b5304a217bc6dc8dd305463702416c8cf1aae3d3236dc4b12e91059632b8681149a059441888330b8a5d240bc92070dab1f74348868f0efa1e1c433802904b6578a272c4e520460b847ca44e585ce0b6c7cb4165a60e195c4ff81a10d221a3c30685a50d0229340b28a210f021b5c36c86d50db657ac315832108662a5c27281972e7e53d465d8d5289cb0c8443392a700524aec1f5807282cb4c1c32b89ff03421f7430685a502ca1b8436f85f9107a20b42e2883729ea13940a68b2c905b5cfc416483d93fe3754416cb2d29e9139631594f51946051c59641658fba068430685a509ca20b42fc86e7107a18bc1cf8164905b13942e2883714fe1e3228fc0d70a12328a272ca770fba4854983865713fe0684348868f0b4a29340bc883d0bda131437280292e7e147c752882d105620dc2df919f14fa36a42178a6914b20c7c2728fab14a20a944ba44e599e2242466c84e5044e032478f82db1e3920b60bc81a10fba1a04526860d0cae5d244169206907b1f74983865713fe0684348868f149a18342d2978f0bf21b9c12d802914125d249d6883c94131e8441b886706421e340a58a08950b376c72d826d1ac929de3ee81a1149a183432b85a514ee065c54294f50bf12a163ee92152426068498384c52e7e147c5424a7d88663d1418d962494ef1f7453e883703421a443478a4d0c1a1694a7a85f9098a29dc0bc85bf0052348c6d44a778342169430687dd242a484ca7a85f9098a2934983860d25fa29dc542d365011a53a253fc14d1d6929f632b81a10fba1a04526860d0b8a5d240bc920729ea20b6348868f0cae16942fc84c50052348c2848a7d059220b4926843294fb142441e8ca30c76201c0a280bf056610ca28fc6910d1e48ec28f4a778d221a3c30681b7013a06541ce91e294db030c5ba43939f1a3e1c1c98f8e94d318342d281a118ba4cec3ee86910d1e4d242fc863d032e131405d92cc94c738ac8588c891d3d297e79190550a32414252cc4b516e62e745cb8b9f174629645ca4a5d96ee2f145e58bbf178e2ef452cc6430af63fe252ac26b1e39294673d8f3104da3e1a526c657034233da504c667141232cc48484e519e2484c06482271ad528265268a08884724242118cf09413199433384b5193a2e5c5cf8ba3173a190c5044a4f9ae2388a526cddb2a72362a524c2a31f2d29065208f05055a3e72520c2a9054e3c323d7c7a70f5e2f1a456c8ad06ed28f691f8e1e94630744143910894571954ba44a258d060a5a510c6330c5a1b5c9504a0d81862f2a4ffc60d242e510cacf974893fb030c55d49fb81862c624fbc0c31591107620e829693b739a472585af1b6127560bc816493835624a6148c78c664a8436f88c69373190c9f8448d848e12321a2c3452155268600e9146932f44441e390e293270074886481990323bf248fd0b704d645f248dc6571ba9208e1c18822922f11549a749078d0a0d2247ec25f04ba1a3400c834880cf5d0c033809a8047008c00b800f003e22f2466c4bb25dd22f6b2595a088ab006422a44238846007244fc103194d108e2118cb290ef15c49f840e78532039a405c1030b1619649f185050e721d84250891f25422112194d359065110de0e6819d247648e4a4d8aaf0052129c1dc44318e760c8440543298c1e10c42cb8655093e49fc21b853f275e5e5c1944875a3aa328a3f9d2ed02f2026471a819d2936183491d87f290e703d423887db19091fce8f1831f0fe60e942ca481181324bb4307819d247605f40bb83b50b2a1fca404c32108651fce014925727291176086845c8b2b) (q (ReplayFast.packedGroup 6 0x231e00e914c85e30bc4463419585e2065254bc2f12d89044e178811290170bc4405481185e2204245ec2f1117910de178843682130bc408448b785e222da0fbc2f103ed2a561788aec8de30bc4378458985e21622549c2f1193d2a36178945087030bc41c048c385e2230a4f3c2f113cd2a261788d3694ff0bc46684a7d85e2344253bc2f1197929be178973294d70bc46914a6985e2489a52ec2f123c529661789210928f0bc44a3418385e2060a4a8c2f112a129361789354948f0bc472046af85e21aba4d4c2f11351290e178966a947f0bc4ac541ab85e206aa51cc2f126f928c6178924c94530bc4a1e4a2185e24cba280c2f10a01286e17892a0942b0bc49554a1385e24a324e5c2f1238d25d617889ca8d3b0bc434e402985e200a20c7c18f2aae0a7c4ba45558aaa436c7a982a7207d1a6634c8bd89407280c839829b21e5280e15482a3206d1ed63da8a02941f44e41568f788f6b1ed415482ad1e4d282e0a3941694130824ab3451385e2144a503c2f1036e2c2a502c0c316c92786623824293ab0bc42f885eb00d249348e88028938308445884955a1fe3fdc2d790e8922f3e1c83c829d21e921d62728ea483cf509454081e7234d215e0618bf4905f0b0c8f947ed8062099c66145558fda0a6c2aa47eda0b60a8479842438486416c79882ad20fd090e3f6824322991fb615482a71f191ed683582a71ef50db6367836c8f53030c58b475d8eba3f5a39dc73b20791d767f082a51e211cee83e82a51e5d10c66e48dcb0c79100639d815484f3191430287b4804300844b382791436030c4508a230406282c48b895501861d7450f8c3d147d09e60108a1b1142030c1108223148609e442b8a4684f3106c32280c319ba48e450f92530f5228fa010c02104222282010c875143620bc06188a1044200940108223140a28fc505821313ea02545178401148e1f3c13c8a23039a5ddc9749109142e10f4201888684f3030c2008a47122e09e2200c0c30442009400980210446006c200888910024b24ae58a230862285c3f6867f064e1b9c0b249678186290a4aaca47138228fa48bc0c3087e1114523875d143d24360d083b290eb080c4504859888a09e242bc40119b920f613a840721b520be4508885105b030c51f44318442087400980210806105c2188154905309ac74b475d8fb6087c111847103520eca3a0c90d02a91c4e3c282d284f321ec20282788db72a4c8108fe48cc337ac0aa461d84222c5a30ac625284d17be0618ba48ba3520c8a345b1803a44aa2cfc0c31789116e08f85a285e329bc22d808d12aa0bc4544456b92ce29aa28fc44f0cc1116e553845a88af180ca254451899a3b8a1e9c48500390db60f1900485a70b4c7a6815486d310143d693bc86cf181499e41fd8f9e4ae20aac0c306d22c4c0fe81550ba20d9c5c88447087e16c21b3c1550ba248e4b94836686d30da45d18155089611442228b9116b248e45c94369aa82055421e85d125d25de41b34155973a2e7c1b485ef02aa2e4c1018e7d16b10da60aa8b9306d22e8c2b58eb12ecd0da60aa8b930ba22854509821104062c4c5ac9777086e2e3436d851e82ab0db42e88a1514260f0421983691722080c3e88b5902aa08445038b130a3e0c7c2cf91e3248611da0aac3c1174205542f7436984222c4c1e9836882ab1744472892102a90f4e1e98ba12b9617ba1e9ccb30816121c497924f29860ed45c7436d842218745d0845717460db45c78b1304062d647588b93173e18141e995cb17210f4e2028cb3064e121c49689351232261c32e86150c260f4a373d6d1090d187622b8ba306da2e3c58985d1142a284c659820316b23ac45c989e10a3e478c2388b911a822e7a1b6cb1306d2174450a8a1319665de41da8811173e2e445ca87d10c3a2e84983851f0c820db230eccb30c8a0db22f7c7130ba1115e1b485ef1966115c30e86e688af212422b85d08e27115c1b446e78c8a563a36fc76511151b6e22792ca8d1f4de4bbf461d8c0a2e7a2f7c7cf173d174668b8b9c8b3f2e6450985790aea055455a836b1729147e0618b9a898f138427785f8896b5b3425a907f054640fa25ac29b055243ea224c0c31815108e0618c008797195c3dd885709521b221c9c0c317d10c8e32b874084a7030c51c821313e905960618a0e81a71a3406985a50c1a06849a484bd0d1e1a2c348958b02c9093e8f693c682cb09dc1e540d38d1a4c1c0b280d304a6093a12dcefb04ce42f2129c32304a6034c983865713fe1f74348868f149a068430685a5100e2a5c12d83af07d21cec28f82d30bf2467c906425b900e1f7434788bd04b6131428f85f88647094c06993070cae27fc0b2860d0b4a068462e86910d1e1a343458a4d03060c8cae2834b0b8a170c00f87a1275a108c70182951e9a2dcc25a8b95173e2e641028ab486471a44346868102ca0c8c3ae825904a61f743478a4d0cae201c54b84611352131437387870f02210a129c1650d1e094c1918fe3149a06842198807152e1872129c0d3260e0594346842f049f245c1a540d382ca06843ee80d30b4a183462e83cb1451034e0b280d30db60c8a069c60d0b4a06843ee86910d1e1a2c3408a4d0cae0a642f7842f058e0b24159831d089211ec33485f9098a034c418878b0b8a5d240bc8875240d034e30685a503423174983865713fe) (ReplayFast.packedGroup 6 0xcdc9754c91918a2acc5648acd159618243768c90997b0efc19b83bc996f44dc8a08f6b2cfe3b7265ad16122ae3b94b3f8f70857b2d9415e4cb38e861502658c0af00d600a2656ca3107fd32a66a18d450c79329e61f8fe2963307342194233846648e458c4ca5882e101c6184ca1988e222c7f24c9f993e2e4214cc29901cd327e32b8b9691fb48e497483ba8d4b0ebc47e43f9899a00e435283f8993b09ec0dd83be87f3145c1fc4c9b836606ec6bd4c9984262e12649cbff158a15fc2b98d2a989315ec2b88c48991f071441b88330db5322681f8ff706c643fa0cbc103279a507c0cb834882c305843cb8163279a07b2643c39f11f9320eacb935702d62db2640c0f519690996035826498d7385c6ed83591cd51b6e36d904b18d6448263fd16920be0d8c80647fdaeee1ff2634cc6920de410c1ad8fdc98d331a488b8357202931ee838901706ae4462637d071230e0d8c80b4c6b86c64002634c35906c63fea633c7a916cd318650a960498a7040c9a38a1c98a34e8c1dd4c4d9d86424c87a8c9921d1312e16b94c6941b3a2474c4887910e40dc1558f4a910f0a7c1528f288f53080c3d480c303fe0c8456347a98f520f0421947a98186080c60d87a9110e28346ac8871011928360618203183632ec04647a98f52080c1cd488784062f9a404c17900511ea61c8859f82060ee20e2c1030b3e07140618103178d07160e2821102061ea40ce80c304262ae46258a0d0f9e22142018105178220248d39777087a221c2f748098206030c10988091571312e0e280c30206084410987a915723ac440441c58406071261ec2131571071608181c49863030c5dd4429818610a2614c6a10d9e09ac3794be781862f9a59acb352e153096ae681be86ff0dfc5ba4afd818630742058be69537030c6144513888a112c2898be68e0f1aac3834a53a2120ff423194a89267073423394108a274b541cd41a39536069423b41078642166c57581a3020e5bd46d28ae2820f041c575859b021658aa0d1caeb020e166c10e81a70346144c535810b92ba053a083cafd020e14d4397873d0d821964312810d0216166c11e8b551265041e5298aeb184a166c083821d1856144a612ca530b362d0c6124a538202041c10e8a5300a600a4615921695fb0c8457e8011176e166c5758c25827e15025dbc6c10d721cf257ec10d02160404083859b043a00a45358c3100a60114619850714a6150439c8af31267040c3ba87810f0624cc57e8864926713ec62380c312662fe45f88bfb1756107c3a6914e9267030c8c78695083e24cc612874d176d30e61088b1c962b2c5410887ea986308740148a6b186130ce31b8625009630c6029853e985b00a4615c38306de4a6a614c41f080e2faa607c01d1c5d302635284cd0d9a4d12600c6a509a210925fecf5b1e360d6c7c84be9853a3b0a568d623140910de52e843708ed0a6614c8ad0955f0a645574bdd853248725ebc2991941282614c8a088f570a643d54bbd853251ba191c299288905561918154947b0a6451e4bb1ac12055254bca9702a92d765ae81548047008c0aa48bd917a05525d6cd7f02a9109e14c84268f470a643d14ba785324bea185c29906151ffe14c87fe8a630a64298432b85320caa393c2990e4d2cbe14c8b2e95ef0a6457b4ba3990205522d6c2990b59153e14c854e872b0a641ca4ba185324dda20cc29908312e7e6568154973b33040aa424b849605522e6c5cd02a92e6e14c926c973350640aa48cf8532233a5cbc29923d12e5614c900896570a645954b938532442a5c8c2991a69264614c8990971f0a646fe4b8d853247ba5bac2991aad2dce14c8e4496df0a647014a458532291220ac29908292ce614c8b38818b0a640624b6b8532323a5b4c299264d2a1e14c8a8696cb0a64ade4a65853229925b1c2991df10e2614c838894a7294c0aa4b6185325cd25acc2992eb51dbe14c876e87d70a641f54b55853254ca5a7c2992e892d2614c975287db0a641f64b43853248fa59ec29925312cee14c9472948f291c0aa4b37853253c259ac2992d012cb614c966891770a6445d471785321c5a594d57102a92c9ea098154963f0a64ae44b1b853256a258bc2992acd2c4e6f88154961b0a646ae4b0b853254da584c29916692c1614c8c8696030a64a474aff8532519a57ec29928f92be614c93aa95eb0a64a6d4af385325172576c299251505ce14c8172935b0a644d64aeb853247ca574c29923cd24e614c8938909f0a644274ae585324702399c73302a90b3e1678154858b0b140aa4237846e0552164c2c902a90b061608154859b0b340aa442f885e0552161c2c302a90b1e163815485970b2c0aa40df81be055215ec2bd02a90ae615c815485630ac40aa42b7856e055215ac2b502a90a26144815485670acc0aa4ae1853246a206cc0d902a908f614c823c84770a6411d428f85320a3a190c32102a90c7618e81548e7b1cf40aa431b86360552074c29901d10a5614c829485270a64149443b853210ea219c29908650a1e143815495bf37a40aa47438e86055206ec0dd02a92b469bb8a911c0219548cf4acf827e509255ac01d21b52ac6b798028955f051c97d4aad955a2cec03f8b42954f3b7476182a11cf52a8e73d8f771e7e554c7c34a09a3e65174a378a089543036c5104a9981862aca38ed2190e39)))) (q (q (ReplayFast.packedGroup 6 0x30c43e8ac6807b01e491182c3177a0dbc02586b90d0603146d286330c4256cc42283eb007a2a6c712403d80f20b0c02586b90d06488c5de836f018a2f5c0048b632b664e0c2d2803911820a8c3988e291c1236847108d9302a6386c24e803d035a31146a7403d891200f4457888d1275031631a863307fe0fec17a825080f3169401c88c10c6a18c42d485eb0c4201e40628545019e071416097892d6e11642a78b3d0d0605b40b781dd054a00241ba83d902e6334c0f9851b15a107760e286350c6618c42d485ab0bce17a42f586210bba35f466b8ca91b02175c1eb8349073e00246bc8c4b1ad905be2d28039118216a42d58e4719aa357c1178e5506920e7c2688de504d631d20b6c54f038a16a42d5834b151e335466b82a50011033e03c85a50b5605b430d80ce82db16a42d293fa819f18c431085a50072230403c80c50a8a18d431985a90b56033c38f87c906920ac40b640c595e60b1203cc10307060dbc1c280cf058a031400480c300f1031636082c50d72003c31a863311662d9417a83fa80f31b0435c802b0c6a169401c88c10c66086413983ff03ba386c3988d751c123684062848917e62e0c055815300f202040b741dd8b4a0a846be8d671b0e35cc2d7853e819f188431a85a50072230431986310a8a211438f82b100120ffc16780cf050207747148ce31c260f1c5f040cf8b4a38940678e0f045e14fe1e38be4859f030c2d280391182305cb178beb0e620f1c706403980722bac2d2938f0c6218844178bb0807314fc1c1853f070a00e416785e70bba4e0c16184fd028e039a01cca8112ba030c01c41dd8b4a0a0440d873117fd033e6c18e2503ba36aa01cc53f059e040c3198621108a169401c8bff182e0a046c18e251cba033c40b878b1cc10a06140851b1c92206c70d42819aea206c6c34039859e14fc081871f099208bc01c8ce70c66188429f8103108a0b3c398822f09921c7c01c881b180a17a4067877f0f16219462389da8073040c3988e491b0e00e440786ab0a360a0415880088e3f18cc310884501861c7c398822f19d20ab46c3471f8b4a2ffc60b871f083e3892674c731045e0ab4673cd670b5e35f2671cdaf1b0e07747144cd79ace361c1ad8d7299ab36ac72e835b1c1d334e7248da706b6383229fc5a50b56186c29f8a818bba179c27c878909f914fe2f385dd2cfa13dc22c895d168a05343198621108a18d43188fe31502030c04a878b181e0ee4455839d1b620d4c70a42cf8b2e18c42f386210bba14f429f84f909ee2c2c1674c5d87760f3e1e78432989f18d42f58fe3138607ac20a93ff015e2e82611c0c3184530f66ec8ddb0c79300600e91508aff15fc5f78581158115fe2bf857b157d109e697842718152f2e1c78fd901292f1e0c097909177507c089850090df21bc9d488ba94e341747b782a7224d079e38b8a4514e22b940f34bc589a6133c7ba4afb80ea0ab428c813718fa2bea5e1cef71daa0a8c75f4bc1807a3022287c10d0d26143a5dcd1a714e2293220cc2f7284a106259fd069055245ea56ac5eb0bce16ac5dc45ef8bde2cfa524cfad15aa0aa4524497792ee2f0415182a920692f06876829b20d52efe74b82a31d4529265248fac97773dec15090ec974b1b0402786b8960f2c1c7a582ad21e52c1e15182a11f012ae687b9149053641ea520cf8922920a9c83d4a3f9c4a360c1538dd0930b0c04ae349078e2e38f414748eb9406313a147c717117623ac14748bf94822c1a3a5c01f00221d2a3ebc23b047a0044483461d8546408a2f7c5ef05460a6c82e45efa0660aa487045cb84da37621a3c87d1309041605b8b9a812b0d1c1dc80c3012a21cc5e5409581862f14061861d018630f42e58c011092030c04a8bc1020a06a401092392e5229746188ba50eb62f0c51081ed283e2f1c44587fb2dae19040068367177e29ac2b68739038d172e6008849018602545e081050b96084c55c92392e522e943ad91668b9704140d4976b0e8e30040618095178204140e285ef225648e40e280c3186222fc3fd92610b962efa2f7c105038a030c22784450bde2eec0e691b925a902560618bc5018606a40828c3d021a07cc8d581cb012907de92381f6820b030c5e28cd3020a2f020fbc5a50c16566462e87d703ee28fc6ef410581860412669c0c3087a11c4231846d178a30045e58c310ff62e94a5689f1126e084c55c8cd1a9fe0c8265fc49f24fe4abc2e087b70a0e1a72082c10518793006061887110fa32045e5487ba53600a22fbc21f0bed0d9e43c836683fb21ec0fe4a8d85fe2a3254ac103197d28a60198c008a3f21ec28f473f813258ca1e5c73f0795260e0108a28807f00fcafc44d58ae21bb424a860509721354320894b1306221432e474984461e5c34e41c183821d22546c21f15291bc63788a8c8b5b16b415a4ccf8d821aec3c64cc3a6522aea5f8c6251dcd2a2602680e08f33030c5f8468f801e004c008868e8ec31d848de926f25a21284544879880f7049c061807a99832bac5db8540997f32fc5744cb18f060b4a5fbc0c317ed2ee60398028961f485c5de8af30a8117deb448cb088c311842fb4819ad7e0024712829f1b7d205640a8b0f10323c0a587c81710363bfa3b6d1cd08aa4dc22b5c56b26a5193e3278b86889b030c226876d177117662ec8b0e889b1134227842a997f) (q (ReplayFast.packedGroup 6 0xbfc182877915460a842c4433f80260c741db82bd05a62bac195823d070a20fc10e81b3188e59bcac88541063e0cfc21180c3143106ce18f81b286570c7400983b7057a0b4c11e836f070a1ae40278aeb077a06b41958f550906135c260846917e246fc44544c1863a0edc1de81ad00260af41698aeb0d72013c11e838506560dbc7aa84830f0e2c1c5aa84fb063a030c26044d7863a004c1db82bd05a608f41b783f729022a6c06181c08907298489d912d093a44fa19fc31d00260edc15e82d3047a0dbc1c2821d067e0c0408c83f709ae5202195c31d00260edc15e82d316aa2bac3c384fb0efa21c411e836f070a150410e83bd09060fdca40832b067e046426bcc4309ae18dca538a1289af32149868a1486570edc18e8013057a0b4c11e836f07ee2bac1de838527ea1ae40278b55063e324c19580c3160e1306203881689070c741db82d316aa2bac3c384fb0efa21c411e838527ea0dbc35c804f0a82087418f8301067e324c19580c3160e107c203857f102e307440391bb07fd0cfeafe85690c6e142c2f984c10f3e1a72195c99f09050af626b831d063e0ef43c582bd11121df45978013076e0cac0738b6f0e4e0cfc2d88a151fc611cc0ce8a6f190a013430a45b196de039c3498507069a54ec05991cb174212ac2d8433fa6da318215ec4d70f0e1e2c18e8013077a0edc18f888b07720cac07387270cb20af48df8373067e18e40cc8a30857b039c32c872716de0cac5978fe3057a1cac4bb88eb0e5a20a4014472d8082013427d80c3102e101c4858c7d16f91cae07391cb15d2066226bc4d719760edc3f8892110f118764f083750c3a2efa371c26b204516c6ada8bca89af0c745978013077a06b41db831f05aa12d417c82f705e602cc07391cb174e144402684c50f1216242d8907f2322430c8ba918309ae3bfa072c5890b6241fc77f91911fa2430c8ba91830262133c2a6826701c916c6154906720e23e84b7e8ea88b1345348a091371f825bf476e44c5898a146c1548eff1fa2430c8c6896f22e9146e8a689a1226e429ca638edc898b41e4833902d1d52531c83f4055a0be16c4154916480270c7c18e87830026015419581b394fe3f8a02ac055063a0ef40098b2f07721e143ba87810f060edc18f80e70a221ce429c84c51fc6067415e841503650af60ce82fd05f607c20d9c2bd036605f45d083eb01625b82262c31f05ea0bdc28d86fe88331314ab542bd8ba21064b5482bd2282453c89b892518111066650908120ce41c43988bc0857b0a6c6264055863a004c3c1831f01ce1ce443c401387721e143ba8781077a0edc18e872b0e724c1c02a801d057a10649358cbb0b12556497f80130bc617cc91484f7080e29ea20cc21d0dc50af618e831f057901563c183b7063e0c7402a8b550aaa0af617a84191fc50156395873907721e143ba87810f060ef41db831f063a015410e8aeb0d720e141b790a909f6003c3e6833f057a1cb43aa8cb68e5b0bf417d8cb514b6310a19fd41105ea442202ac3b9077a1cac98387390f0a1dd43c08783076e0c7c18e855504420bd417b82f307622ab42538807067e26a40be80552b9e183c995433f8e5a55ac26285f3128e254419f4aad96ca003c05d922914b613ec6218cb48eab13ec553887d1f1e3dfc7a98f771e7e3e1c269875490fb0a84878967f21d11cae1dc834f0f0a1dd43c08783076e0c7c18e88790e5626848a0914f1ed62aa45758b5509f65a2c43e8edc95533dac2aa905b05ee0bcc01b86a71f822bc4853472b877a0c7c18e872b15352a3e0e68fe295032a0484682671d7d2a0613682691d5529d687a826d1d8529c613682691d652786154829b044a23ac1368ec093b70c7c4cc461d84d618724cfc99f226e3b443c1878715f644c24cfd67f0a2e3b6c74685af17fd26660618c99156524f600e90510f16416a0b7cacb02de2b3249dcc8b15711f867998f670fc23d92486c6232ee122be53888af055a0aa479248af9606413244ac80d07ea222c62384b4911b222c4f04887a7023f8a43ec137118921e61db831d003a311c9e58a9a90530fac0588ca6902f0e4c5bd86ed17bd1fc618f80e706391f2618f89c2876f1d5c18e84331632040c2089777076d1d163e7864110f24fc2398d079205a09ac754471f97fa0a948c9911f06b6407230dd0cb1fee0d6c87f45d7a5fa0efa2e9cf591e3115161dc890d077d0c5e1ba8317110e0a944149022819f033c566453f8cb228243c58b0e8a3750947f1450da10243f414e8f8e87f721c49e5876705a60bd494783fa884329d413682691d5d0fee54d801c86eb40a4839826b1d450c5e7948f1d04d61d12063c4d11332267c49e88a72c1a031c44a42cf81660bd443591b716590a0605980e8845f2ab42e98c3b18d903c656b8c2701e231ca0fec40b157907760618aa882df080c4e188d503ba05bc0618abb07a227ac4be844b033a27d432287f1102601e442481fd158a060430681bf1592324404b860526523a046b787a10a1a2b042b6928109c215c43118627158607ac98e83170346044a0fec0c31576112c21041dd876a05be061816f0129033e2ed80c3019e084455440cf8186176c0e280cf159605be13c8ac8819f176c067820311aa0674aa380cf07aa10ba067c0cf11d905b6aa581fc819f030c0e28859159103163d488d480f3) (ReplayFast.packedGroup 6 0x45b48be887d09a20bd417b82f316ca2a542b38fc9123e4b540784081863a0c7c1db80e515d6012c3c187810f0a36944ae807d00f613ec3608013174a2bcc0408f87178a08fc13583b51e7e0bcc117408185aa21f4b3f813705e642bc8b8811d202101f621c8aa71dd63bec73d82f70186244c743407b863a039402587850f0225746d28783076e0c7c03e807b0f420c74072804b0d821ae4009895d15e61e143c0878315d608741db82d50a2230cc00e89a1067644dc76e955314d20964853407d95d613ec00e8cb680f70c74072804b15e61e0c1db83851801012e03d804b063a039403e8a65076a01f403d804b05ee0bd418f831d057a1a0c05d407d80960bdc03d93810ead01ee1de831f00960bdca8c8aaa80970c7c03d8767060a0c0c025807d238a2aaa03ec07b0efa1de43b3804b05fe0c740728aeb076e0b5403e83b504ad01f624183b515e901ee072831f063a01ec03e8b8d016216147f1407d85f208e418e83b7010101ee17c8239063a03941db831f00f601f4040c01d10c101f659780e70b2e333a03dc0a100f6007476e407b80f6077446280c3010201f217cc23901ca0edc18e84530096098c41f838516b1098e18e84171536118404a423981ca0c7c18e8239171a02c47f18585138508e613182f9063a0edc3c580e515d60c7c16a8fe3138616145ee86270a365d2418c8239076a012a11cc0e5043a2764b95823905790c6657a876915dd0be618e83b701ca0c7c7f189c30b0a2f748dd4263863e0c7412b82631536082c1fd426381ca0edc230804b08d222e212bc4170129066655c893b05460aa481d40e584c60ee4131802101ca0be43c183b7063a1e1c475878b12ee1f240d9831f034206640738b6f0e4e3f8c2368a6f009a1cb430a8df283331f240d0826300420be43c1831d0f1606cc18f82fd05f6095c0738fe3269625d431386390331098e3e483b5057a1a0418e81b3063e0c64393826286330cfc07282f900961df418f86b306310cfe17c87830f0e1e2c02580e5076e0c74475897703660c7c17e80af1fc65c2c39680e085f31f241fe83b507fa57b419f82f90f0a1dd43c080e503660edc18e8095098a144439c8539188e174420b89251dba416c8a79137228200c460444c58fe206ca1fec33f0a1606ca17cc1b3063a2d3c19f877501ca1f241db81b705f257b41da80950daa0e741cf831885f30cfc3ba81b3076e0c7c18e82bd00961a1439b86bd2c7e0be219fc0e5076e0c741e984b485f31d2c1fe42cf8f2a119c4c140e58f9206b40d983b7063e0c7417c82f705e602cc26b8513067e1e1c3c482cf19762a2407243e3aac201cc36c9696867f135c0d980b305f21f2418f831d17420cfc15e804b0d060f8c9d19604867f06cc059831d063e0384026851309ae0bcc17b82f9076e0b5419f84c5059e32ea19fc7c9036602cc18e831f01ce144c17b878b067e1964443872a8a270bdc3e481b3063e221c37f44d7836602cc557831c88cf034c3e3433f863a222cb0e8465165908be18f831d082e101c04a8461045d08fe63b823f18e107ce6208bbf05520a6c76041b3876e0c7c18e833f0efa1e2c3c18cb10f6a0bd417b88af13863f8c0ce938103e650d40e581c7052a1a0c0d993250186119c28984452c91119e6088acd0ae6301a19fc3b7067e1dd4233801d1976114e229831c88cf0cfc3c28781076e0c7c18e855505ea0bdc179846713b61304153847f20bd13067c38f3104d23cfa233c9a11ed6416c8a08fc1214e04b41348a9888a72144b1f83fb15350cfe1db831f063a270c12182d31fc60bd417b8453067d0ff61a68bca80971f2402583fb076e0c7c18e8c4707fa26642338095044e222c82d4467863e0fec3ab83fd13320edc18e8c47033a012c15e86830d020d3c23384c10e4e098c26b8787096a0bd417b942507c5135e20a890a89830af402583fb076e0c7462383fd069e2234233c3b7063e0c743c187810eea1cdc8a3914f01ce2aa21fec75700960fec15e83b7063e0c7454d938108ce073417b83f707fa222c26084d71129012e18e831f076e0af41fd804b0ead16160ce89e48223072c08881ea80971b04341888b188e0ef40ce97771536012c43082f51d1e0a52025c04b171a0fac820450b8a160af228dd14b226a3da44da90d88a170c7418f84d78e6e039a210c5d108421cc414d8a748983311c2aa43fb857a0edc1fd83bd0d021a141dc8689128e1ef48dd84c10f0e1b243ab86810d0a1a244a383b7063e0c7426b8a5b05ee044454482d289af06744eb44c1876e0af434086850d12251c1dc87bd23760ef418f831d04722d8c1b7956d1fc6067400a81ea87f7173c1dc42bd876e0c7400981b30f160af411e8585057a0c7435c800d16aa2bac0d9878b0f121dfc00983b705aa0fecb1f8a8d1536120e00e851a87f70af418e86b9047a06cc3c58013077a0edc18f804f188e2bac0d680c3070a0dbc1fd841f14ae30721fdc8c71326300489b849d20150af60d9878b057a004c1db831d04860fec6238013063a0af41db81b30f16090c1fd82d305ea22bc1de82f7067e310c41f94d906e60ee219fca5b2176311a05dc29501760cae52d8fe2836706cc17b82f5077a595c3ab41b3857a004c1de81ad076e0c7416a82d3043a2bac11e8b550d721504027838527ea0cac41f81b3188e59bc5ff8955067e))) (q (ReplayFast.packedGroup 6 0x8f62198239027e314cb7194f3047a06ec548814b028e04743c387a9055e0a5416bc827106a1e1c009877d045e21d4a8742af8bda373c6a484ff11a6134c6e542958206004c64e423d8472052c0a3813f086604744188787038a040c2418c6918a65b8c3d4956911a6134c2c241ef88660f5c114411d906220cc08e8305044a0a5208ec11d08660714113813f18a65b8ca79411d8866071411382f30866071411382dd1066089441881c5044e08f4219883507b2079ca7940859066209c41a8831038a021408e822705ae10cc0f783df1c220bcc157822e85e74cfca7941ef8866071408e822703de0214419883106320d6481782dd87ae0f3c97494f285af04740f78085106620c414a42af9cba0d647074295838a10cc11483d707b208f681783590631047611c810318ba10cc08192851066021408e8831038a10cc1eb8295036e0aba08ec833010a08f481c81ef08661e1c41881c50206353497482d7052a0b7408e81b3190d0b7681c81411f3a078c16e81b32a1d0b5e0db843325d2021441982af8f0e040c15794f31ba2374c1ba81bb04f50abe04281ef036508f6219808510661e1c83981ef1e5637446e98827106a20c40e283df045e0f6414a82d50452049c99f8a1d035a06dc75182f320520dd402d8419060d08a67f192e913850476093902905ae41cc1ba811d06da05147ce41ef810a20cc4138835106208f40f7822884570abc47b84868453071483e8fe11ba2374c14a832308660fb41eb85c920ca16bc3d488ff284a04fc18241ef906220cc04281c5047a0a541918827106a1e1c11483631b5640646d6919f08660fb41eb900f155e0c14748814b027e134427d81ef0b6108a60e288311066021411e8295045208ac08180210866270c50e83d7154108ae0e282950866039c50e83d7159d08a64188833038a08f472f8e5d010a0a541918827106a08a41f6822a845320d441388331062397404281c5047a0a541918e5f0c7a08a4293917286470f84219422b906220cc8b981c5047a397c3c3918b1cba021414a8827106a039c21988cf07ae01049748efd0296134427d85b0845306b44188833038a209c72e88351cbe467c3c3918b045208ac11385110a4646042668499128a22a40458aaf1df90a5614a8323223a0d5c80d432386c60d647fe4295a0fa3f841ad9046847b02143c38831106a209c41983eb152207147088991024e2e44288919f08660124081802106fe074c291853d031206b414a8a07044e0c8c1ac911b047a444a191d18b064645ca29ec831106a161a0e9c103039a597cba481d2852b419483981270866040c01083810a220714708853d0c72161c0c4818d035a06ec5038ea309f652bc1ba8c2f0529161eba483cf879e161a1bfc433106a2a4441381c510660214418878707d638444c88049020600845c8919f07da14bc0e68a312cbe074c047836b06fe3a8c839906b09a616c21bfc1c5044e0dfa2d8c7a911a50fae21980491522040c1b2858924be0f841eb85b925d20fb471d8fe30bda395c1f58b49028e365472884ff1ac2078c26988d28b13040c1b2974924bd0e8609a81391d3d0c8ea578efc847b52bc765408582062d0c419883510621e1c0e28389047a0c8c3428433074202148c5916f20320d6c2d7911b032e156e3d488fe8743040c093823ba50a3f8a042c433106a040c1918833106202143eb9239073e0e840818bbd15ea08ec1c48b43143a28b47f187a906fe1624135962b0186156c77445899fda43048568f3903aa3acc26885af17e5021641988311026004c0e2810315ea0e242c48b430b6213445de85d3047a1a7c340823b0056003413084251fda43040ea84d124565c3c84b8945035e5e1445480851f6516c68b9900f06b6444a08ecea320d640a408e8fe08b133bf4748835b1d95161683b8fdf06b6411228dc60b197e127c37c96068a270e44285c34f0771135e108839a83a307448cf863d017a063a262c7a9110a21fa0bfc17f101112de06183d5110a304a18cc73b06320a7415590f8819f030c067449d8bd208ba241ca0d1d123b341b18e8a88d3030c3d483fa88c30f5495e8c1888a72f9c60f8c1b17ea1fec98143fb87f62db221cc0dd1fc5083610681ea810b01640424419aa5a238a1fec1af09390fee0e28b7110fe458c47f43d58d62305215ec0c305790dfe3d494e886bf040c1df433f8186300a19dc33b1ff60d74821433b86a60d447ee43378c7a30f41b18db0863b1c7c30d43199ea20a7c7c54305887610cc40381030e4e039c96e865900261df47f18b192bd2325496a8c3f07750bfe3dd87b701a61a7217cc21313ed0af63d481c510fe23fc5b68caf16bd0a5600c85ab02b6576a131ce99026a3c8212cc0c3170908e600983d4845f0f641ef83e506fd08265cc87430411085621e965d096d064e2a682e7199105be010802881e303c474d8ea706aa3a62078c0f11d9a0d7c76240f186a20d6476d40e59936106205dc5a50b1a1414a5294a7147102063d08b1280fb0a5418d829680f7084c0b7404b98b608fc2bd8adc802701ec072804b0f061b04009821d032632ec03e407b80f6012c07286c10026369418e8af30f0a2bac1db873904c62a6c17a8a95066e085203ec07b063a039402586c10d72003c57587850f02257427d80131b4a2bcc3ba8783076e0c7c03e80811efe) (q (ReplayFast.packedGroup 6 0x5fc2df8a110c5618e407289e681cf10cc04282bd1ab211a2067c0cf087602140918739031d033e21d8659010a040c50440c5810a071420180e7019e04bc16480c51fc610d447689f72daa030c4fe8ac7087e18149de87a10f5a5984562412f81ce04ba067c0e7019d04be062843281cf039c11c82c081cf039c07e8123010a0c1c097818f026a10ec0738085038a20dc0f79572826b03f40918085026a2fa2097c0fd01ce021418381230592083421a8813025e04e409a88dd1d863bfc0558703045e268c8fb827f0efe3c0425682df0b3e3adc1d28ee4845f03f416480851dfe1ab409191af1d8504be16480fd010a0c1c0918e7b1ea63e3409787030d5a3c3cbc58e7b14a2099c33b8f3e8453084c5f3420d9fc6079e91c859e818b02140678aa50189039e0738433058d039e0f389c3010a040c10680e71fc608a4334819d154a48e4bbb81cd07ba033c1178a91053210bc3e295c30c1a19541dd422f87ba0f5c07e8123010a071408193ff037e0f6c291860d18f61f1409d842f1d863aa414f8efe81cf08344e180fd0206039c21787c50c1a3f8c0ce81cd187e465c0df420d858e021421d80e7189e201c96e852928523f8a0f3c08502060b345c793f7086610ec073880725b906ce07e8085038a3aa474a83631e05065e9639447187d03f607e82c701fa058e0a3823881fb06cc07e8085038a040c0b180450f4a4eecadc92170d0a3e445fe83bf037a08340cb85c7060a079a106c0fd0366021478d810302c6485c7bb93bb1f2216bc0e28bfd0f4a1a149e681bd263a171c2ad416381fa06cc0428f1b0246071479883631f22058c4ee818e82c703f40d983eb010a3c6c0e28f3106c63e443cb93cd02c60d7c98e83211fc506ce081973e81fb06cc07e8fe2836703f408181b300862a7a0d9c22f01fa058433480c108b2040c04281c5079e270c0de819d07725b5491c80c3019e10d4095883910560a743c8820d075257fc0d98714841b19a41d985f908da07a4106429d810a26540e2422f810a0a7416482af060a116407e81c502065cfc1dc86db045e3f8a157c45901fa02140e281032e7e0ee41df86db073a0aba14ec0fd04710a3617087110a9a5e0c33c40fd864203f422c80c1024602143c0818e81fb0c84146812708b203040918085053a063c48b8141029a1dd47d090710a1a0b84732854d136e22d43d480fc851b0a3422c8123010a43ec4ee8123010a0714081973f19110a3622c80c10246021438d818f064108be1ce96c2840f0c3c0f8830d0da5048e09182b283cf040c3d48c3683a302140e28e6b187a0d8c6d9412383a210cc3b7812283a310cc09183b708660f9c1f281030e2e07445b086c5001e0a4c34987c30f8e20e42ef8a3c83a31c5c21983e707ca0f641ef8103004210ec41c85df03ce07440598251155e1a0c345869328425e6453e935b0cd217c407491cb142216fcbc941e787ce0f640428667093a21a20e8c433087620e438b83e707ca0f7c08181e71f6250841498e01197607420f3c43307b219a4226820683a302140e295d3079e0742091c1230572040c2a7810302460ae457a83df07b2151c1df93a30a89062604281031ab231449bf4123824602142cf8d591975048e1598085038a0f7c63586db07ce0f94081843b024606242d28657045e079c50e41238876167c1a180851ab20f7c0e286db02ce0f9c1ec8103004206840dd92e907da0a344b8869d024611a21f6c08507b207142cf92e929e6089c82f8d5908990fae04281c51eb63cc41ab8f1a879f02140e28e151bb20d5c6d843bb841a17e2092c03102490dfe2f193a684f717842f3827a86db101c1c94365818655fa1adcc9717760ab41518f4886b31c04877433da1520c66444883e862721a490a831329c10c5e8308e9e860f3cc409a8ea8855f0abc7f143058c4e5e52179c2f31dc2454c268915885e70bcc76f84d322a90bce267845081ff0cf401440fd81fa001c07f42dd8f6e1eec34e411d852e3b1ca044085810a047216bcebb054a39ca0e4c1031779021604284350392040c9a341c98392047608e80851116119421a41c9810a10d40ce81c8855f4ba421a41c9a546222a042c889010a07240674085810a0c8214ac57518cd072610980c3010a10bc0e442778c0e1814592423d89ae27ea0f3c10308220eea0d8c889002611ea08ec1c501861ea42898b5e810b10cc11e8239023a02144188787038a040c0f385dd0bd617a42f386290c6a00f41c58d691b9a07ac6c682a5143a00241ef83d91b36370cb3b81b103c601446a384fd1b8e134446941e7847220d414a83d904ee4cfc0f342778026287415782390f5221fc14a83e5047a047441388350f0e08bc38b85ed0cca4a9c13b878b07122b446248430855f0a541ef811d104e20d441881c5002608bc6ce84591c150a56009887104720a543d4823d023a20cc41a88310f0e071408188890efa4a1450e887f0b8a271447f88d319062b44b13853f06321d7427187ad02d61cd214ac10318ba08f408e88330f0e040c1c48a4f036e0ee414a9239062e53ca11ec103177a08f205ad239020600841eb879d0692509455080b50a1d08f62198239023a209c41a88310f0e040c09f8147029608f41eb9425143a0abc70593ff29e61ea41dc839f05ad0abe1918103152216241b283ed0b72363c6e281e3055d) (ReplayFast.packedGroup 6 0xd3c1dc83a5073e43242a58789227506ee042905505a608bc0dd41c58992185a0ddc08504423ef47b28747227604b42a681bb1dae07248a183f92262021402380711c4a389cba1876d15b609a400990a11bee13bcac641bb810a3ef489d8f65038a1a9c366826d09a6263a04fc0850039021e1b78c8680e3021404f81d103aa3b5c043913100e208bc89d84cf0026540c27d81bb027e3d9428b8b4a837702140e88071002653848a482610d16021c0ea822f2a0613ec8a18ed7226244ec26781271f7a2f242a683f9198a3d94170825121a901c604281e7010a075476b8087226244ec26781d100d63ef4038812700260c840dd88710f0e1df48a184fb229226942a683f918e6331413682e90455021e04281d51dae074404f8127041a07248a18013064220bc09f814b20aa3ef489d803104da1a9c02c84d3010e22a44bd86f30d962e4c130420d810a08bc10681c4845f02140f3420d810a07441068fbd06422bac5b482d2841b02140ea8ed72276134c7b2802d03a2049c02c832115d64154169826d0d4e0c2c0439149149622a20eac08503a2027c09380650026051c19081412106540c0a682612a0e1a5c7b28fbd2292450c89d86810a9a2d541698939109e48e41fc91310962074e04c8a1c83a3021404f90a103a23b5c0e991312932450c0098147064205040a68aeb1f7a44ec82a82d304d21c5c0dd877d2292159c2a682e718c5074e04290a103a23b5c0e49143028e0c840a0814d1eca3ef489d8517099a244c24581d520aa2d8c80341d1810a074413581c5838a450a0e8c08503a607440e4914309a607be89d81e78f16231a0e9c085006600c4017913120aa401c36395cc83a3021402d8127010e22a44bd81c9228628a444d8425226241543519217070a452a0e4c085038b1e1c463409f810a071482a809f1dae00c4190859b2276231c288812703923d9416987872286134c13686a7084a42840618b6905c63ef20e4c085013e3b5c0e290550b3644ec463877d027e1e1c8a493d11f7a450c2a6826d01862e0204fc147010a07242cd9379038a415446381c700261df43c381412292450c7de8c3f03d6069c0d4809f2a0e132450090a0839302140e29055118e389471380130efa1e1c0a093d122862874a79809904d242840de810e838b0c8404281070b3644ec09381c51dae2c3c57591312c5600cc2678b09165e28748a186810d3e109485083b50026097a0e2caeb141506ee04288c683671dd43c18864835f02143d5418f810a4d04406970b15161eac95180b70b9a1b7c0d3811e83130ed404a417f810a376414d8e2e82d7021419d88c882c3021433789768097012c11f8ad90b0231e2097c085096a2c041214123810a134c2b682b5056e3c8c52f9055026e4d8c2c189611355043e61795c08207051c9c18aeb09f503f64068a9a81cf329c4e140e5810a28fc15482ad1ad1035e27282e705c20aa484740cf810a187447540c9a1020aa48c840c5810a0f4a05ac0b521f60ab47a940b585420a8c7c64085810a32ec05a40b98a0207ac1d38476810b167c0428103190202d406184c5133502d605a8321018902d605c80b50246021406b859f016a021405c80e502062c7c50e87a9019e2b4421d883702ce10cc01081c51ab20d0ca7982271e6203241fd80d3128d03960f3843281af0e240c740b98866040c07383d711fa10ec05c80e50206021405a8123031e2d0c2e480c50f52033c0e28a1d15a221fc47f8c832ad2234a05cc0b5018a03f405c8785029d02e621d843301ce0f8441b883b100e040c05c8af301ad02e6062843b019e20dc081856101721c2c086810f15e610cc07383d7016a048c04281c518fe322428687a905be543a073c43b0866201c042810301ce20ec58b8c8e81cf02d40918085038a0c74072c085016a048cbc4818e816b072407380cf172a10ec21980c5024602140e280e5044e04bc6448ff710720d5ca7980b52195039604280e5018a04fc0a580e7019e10ec219880701fa040c6ec8ddb20fe3aa47d08fe520e206bcb7e9067009a233c32b93a12ad20d7a097c08501ca039c0e28227053e40741b183572326447c0b094f281cf03940678b93087610cc4038123020600840428a910092327c5cb8aed1462187c3158e071cc60e5414f8c3c81cb033c04281c502064fdc07282d11bb6089ca7a40e581ca10cc21d810327ee323c41b883b2b5a033c5ca80c5038a02d43d4855b0f5a3ffa072c43b0866040c9fb883b106e323cad68a73038a02140d980cf172a031407e917902961e0463780b509f6133c2d840d7810a07140e880e70c79033e21d8433100e02140e281030cb2033c07293f70a5220dc06b8c8f0646074429d80e7866e39a206bc0cf01ca14e421d883702064fdc06280d701b619642198807010a0714548858903a631ac29d40e5818a033c06b80db08761964219880701fa040c0108085038a4b743d0813f026a287435780e5025e1ea40df93ff19da21fc306860f070206242ad80e711a610ac0b58c6716da15d43a24135949a40aa097c085019e0314081843b0866201c96e8b8f027e052c06d865901fa00840e286af2dc61ea443f80e5079e31ec0df83810c1a183c2ad80e711a605ac14a40e58866031406781030876201c04292dd171e04fcb7180d70cb203f40108167152206ec07383cb0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x54243ed86e5074a321431984f3010a019402180711bf6020a038c60d2e59010e02181b9013500fe0668085048a00b4009801d1092000401f807120b63f0403b91470efe04bc36791411aaa3dac0ba8e93156901c6042803f048a00b4009884900021df43c58239014e1b3c06a80711f7e44f46aa87e1056a3a4c86b4071810a1c040388fb92eb23c1c15a8fa905b631945698581092103560428f9900e2415a066c085003a00fc051877d0157021400e803f014600b4424800104721e2c0538269127a3e6482b828d29d640c415a8f22814f02147dd9145227253ac1468f63056a434a051c08501a900fe042802d003a212400087870f121de48a78fc1228208e4a75828d03a900b60428013005a028c08a801d0cce21240008239024601840658549015622243c580cd05a65ba405b80a72c9e4e140c782972b7e030c349924726de25b433f84550be6179c243834d023a00fc4978931179618fc927897d0f4249e440b87e5072502ae042905b229e1ab4134870101565ba48a389b31362402c8f5898d2d5e19c43919151069e5a3440986b7111d048e042824512161e1c3b1905a819702140654115810a00743be877901ab416c13489a08147021400e80a3062a1df485340a3810a00b4009801d000208e4051878b0f0e033416980b7014e0454042902521464274799890b0e0200dc28c95d509ea4e1428540cd810a1e1c4208123121500b60428013003a033411c802d01461e2c3c380d51082048c81290a3213a427c75784d30671048e05795152f0a5cbc34394a70c6e4e1206ac08500020b4c05380d5022b54549c2818481ab021481290a3213a052479940a3810a429ca8a806b10da5dd44c2964f05a500b604280cd003a2124000802d014615b43c58789127a453c76e89a10e0228d424088d111b614444bc897b015629e461440a3810a00b4066801d109200040f2878703a2048c380805703be0b6c051893d1d36414c81884d3056a0352051c0850e02077c16d80a31d720ad40e440a3810a1ab438081df05b628d408a848111a20e444bc80ab03ce434415a83bd0ed2028a0f3c5730ade1fb20f2c08520b6453c8a08edd0e020794bac81d5a1b60ad47b54123810a00b4066801310920004091942b056a15240e880ab136626c4470920b2d3a434481890d312923ae20e8c08520ae44f48a289491db1048e042802d019a004c424800105a632ac2a4804b024623444bc81c9015644f44a4914481571c0405541c9810a3b647698e7102931c04bac4123810a1ab4b7294bf1ce1012e042893d1d36415c0919052805b02140668013003a0004030802d127a416c82b856d00961e1c264884120a6035652f8d5a805b021403080cd00260074000802d0f1605248a782d31ed61c0465594b90b22194c023847c805b021403080cd00262124000802d227a1c04368884105a63d8465596e50a9223444bc874e805b021403080cd0026210416980b71956593c02592470059012e04e9379009503360428013003a00043b2877d0ef21dfc18a905b025e26848a090a712923b74065c13d00c232ac16940ab8da21d3a053c80d0ca102261088adc810f00345dc4083873e2f2a03bc085229e3f04853807180ba333201ac46b118500c60428318805b2a2c14b4001810a00048a4877d118d00060008071133100060428071006a08e40168fbd00620ac486a871111e622c40418f65014e04ac03b80010186032a03bc085006a01c40168fbd0062020c7b2812b04720ac486a82e10e2223cc45a80a729ee03e201ac0850062074401a82b121a900d60428031005a3ef40448ed71eca04a403882e100262ada016c085006200d4044822500e200b433b90a104720ac486a82db002602147b280710f120e8455b402d810a00d476b803101123d940168071228609ac85082fd0a8e5e14939808721aa1a04893910707ee432410c87050156573416f8ae70506299c8038077124e23ba044c07104720b0a01ac031006a020e0b182c2806b021401880711c4a389c04480851eca00c4041807104720ac486a80ab2276428425688f311620214b749007006a04e4a724083810a3d94042803100e23894713823905624354055808301130bf4bc280d52a29020e042803100e208e415890d500c2011404e84eb2262132485084ad27765ba4477914b1122401a01fc0b703d238f420e4031845e021401f90550e8e01c489d80311dae018404196e9039208e4803914300761a9c36692f111b625ec37984c9099a027402391308107021482a80711c4a389cb7481c9228609a4850821f05fa5e14a8a86970dca0e941cf84f3148606f416980a106122334b414031810a41540e88031010a44ec8a186a7129d00c604281d1227600fc82a86772142099c018808921a900c613380310e3a020c46881ad045a0d3c1df4089810a44ec03882b51eca04dc54c408385b6538c47188a70e0a016c04480830aee03320ddc04d15f100fe04281ef010a07447de81bb056a435438888f512560b84382803f1dae1534732914300261d4ca8286d1214107460388238807f02140dd8fbd20aa01c411c8085056a435405682e10e2223bc47991eb116a2d1c8a1803f046244c492a913b0a9a0b9201fc085056a435438888ef23d62d1c8a182e100e2074401f913124aa004c62c913a83a3021413390a121aa) (q (ReplayFast.packedGroup 6 0x1e1c4bb819911d6007404580010d421c0439089ab12c208e4053c08505a6049c0a3813f03e6292426996bc803b021400c8739003a00ec25a877d03321e2c4bb801310320b4c49081f50cb2201c325919f02ae030c04282d3155e07cc39a80a701b604fc02f8a490a9a28bc09a8b66814f02141698b6b0aca2922045c08500321ce401d84b50efa066400982d31242030c203875b17522fb42f7874d03622f8c9f193d1278606ea01dc085124232ea00ec0850076007409380190a221ce4658878b12ee051c09f877d0f0e004c0f993d11492066447584d30a9a160c3cc895f114a0efc0d6873f011617b413d8089810a033c485403b812a00ec00c400982fe002201dc085082e02a2012c0851241007611c8019810a00643a191bb003a009416980df01b203745e58223007500660428019003a00943a182d301be004c3c5877d014e02e404440bba60e0bfc1dc40b9833a4c740f88ae3017255740ed939a8173183c2c5813d037d029e042874305a603744e1408381862dea025c6810d1a119a00cc08500322e8c65d403b9fc629340f64019810a1d0c3a08ba3003a006401282d301ba1444409803b1386012c7f18a5b0186046438a403b810a19643a18843003a006401282d301ba1444409803b156a40fc7fb80b921f500ee04288131386012c41f82d30106402c000905b0d5a250401d89a3134e47dc8f594df1d0608d47e0834f2d1a1a1cb3a90a701464f7c167408380960f14036c22911d9012e042900d20be438c895804b22c90076042806d0e860b4c00c801d010a2e8c06e8013085a11dc1058020803b021432c874300da210c402883f1746006416980df01b2037400e83030dba1dc423d86810d221dfc17886150b6e4e7430789c2803b02143a1806d0e820b4c06e801d0602039a00ec0850e860b4c06e801d0fd6084c55b401d810a01b45d1801908ee1d0c169801d0a5e009406f80dd0a22204c04180bb05c20b6c062808505a6035406680a70bee3e82066d6a90199035686185f71fa1033604286ad1282269c8f58235073a5a3205dc0850a5e2e8c3a18511102632ec8bb90812322453c80f824f0e0d020e04280250e8614444098ab501063fd481d90f701734f1c46d889d0ce9020e0428ab50e860b4c2978ba3004a14444098cbb207e3fdc87490fb278e1aac3808b50803b021432c874300da210c40188051746006401282d301ba144430a9493003a004c3c694dd1976020c05396ff01723fdc87e90fb06ba4cb205cc0bb2322407c38180b881771c1416d8fef218602e61ae8412814f420481682db207d020e3f58ab7018615e45d7401d810a524c40980a700261e3423b94dd0722007483690350172409a00ec085003a204c04190ed22fe42cc05cc2db19b1020e35680831346269c90c91f723d64f1c7f98feb202609f425686d12dd9029e04290f1228241c48c1804b202d020e4a083590e5101b60428871003200943a182d30f161df40d8806d012a48bc4129315010a025491780211242004c23b81a9087a037c06e8743073a0efc94d82ff152e055c0b5954927362b8c06181eb014e11bc07682130cda11844fb816d11d901b6042892100321d0c009847705a603741054043892e10a200cc0850e860064330837322120734021404ba80e4f1a00cc8070e86196402585ab039e4b4404282d301ba00647f1404b810a19840418085100e07345294025810a01b43a182d3004a037c0c6925d0c1a0f2c010804b07720b3c17f92610efa4c52025c0850c1a0f2c0108743107e2b7c1dc80d3009501b60428089004a1d0c16980dd070e094c0428adf0e8620fc3c5861523761984009892101be03645268a97017207b40368477076a5a6c2dc818681570214282842d0986045c3bd4089810a020e3a1804388720b4a00cc0190085009604289210049010e2d180772855009604280190e860b4c06c80dd01063f8c22d80850cb21d0c16980dd010600640af815d22123f8c01285ab0cd2010c28292d1085a163405d94a7104a1df43c382610b16270c0bb809501e2022412c85db027638aa044c0c30111029e12c8c1b17ea1bb4229408988de084c46289f711da2b14304816c8087056c0ae85ab004a006422a80430b46165ca1587610b15020e042874305a603747f180778b460c04a0f4071810a15545cd8b1b290e32f45e54065a1ea0a847c3404b9436284c445403f818619fa016c849000200b401f8071010a1e1c3be878b0472019449e8f9920ae0a342a6804b20610196042823900ee019476c8e7f1da61c04366828d0a9a3ae43a782b5136222b47384065810a08e41368b4711b625ec0328fbf1f72134c35a4065810a09b411c80590106019489e408380b208e45a388d112f209b438086cd0ea21d3c079808918ad01de04286ad1f76451489c8701051a434c15a8f6306ee1464b144071810a00fc0168013003a000482d8fc11dba08e4038914f00ee249405590a72a7e21b203bc08504721ab4a5f88d111b247dc458871121b60ad47b580c30df901c60428edd00b2416c3bc877f124a451c8a080658262049201fc0850026007401f8071010a20044448551214e1f6c032831280e3004c0388085007e00b44248001204a3e8c042801d214e1e1c3be878b0472427c851909d0d9a1c04146854d210e1d3c15a89b1115a3cca038c6672a0e) (ReplayFast.packedGroup 6 0x45c1458be10642166c0838b1b16720b42145c4b91102232c90482e9090d045e25c82c10b362f84465920905d20b8408b42798c8a02343a3876517c615d425c94a112fe26044a9924f2412154c5f086190642166c083882115fe1c6c18c426f842623b211ac575102e375a043c0871516030c20f821304dd021e20f840b032a220406187470ece1d9413c846b046a107c146846b050e4d041908087023d09e6322808d17522f8c2ba94a112fe254c2ac80f304df0c840fe425981862c520cac0c318360be40618c1b032a5de40fc4195811a06440618bb5032a306c3018211164a3ac41c9844104b215d49218c0c84b3030c60d881311564c8ca4e41958186306c20583931d6207e20c8c0c31836023410880c5018620b46108b251d620e4c44480250306300c60a895907ba1e842038b1319c90236b2880c317ee02340ca8bf8811b03140618a270322060c5f986012ca2234cae58bcf0fa200945f7864925922eac04681c111122f7c1b480950b9e215c0f082e31626188c3d087b927e248dc2b686f12afd07863d182ce832309645fb808d01862f7ca4589f1126e1114062885704263344462408d90ae080c42b88d3011a030c1088eb1163902360618857011a084c55f408d90ae2fdc0c8808d1132030c61c419190ae2fdc30280c501861e6404681e1032a09643e78bf904de2fbc1a395a5175625fcb0a83031222551c5e783250322112c1cc426f900e030c16487a104de48e45e7426f8f9e215c30280c501864ca44e392690ffa3bb45d5425981862fea046c0c5011a234a114c247019d06560618bf511a630e40618bf5032a08a45e780c317f609e40c44229818606545fd8bf5144e204c1c8844b259601ec5f9831f086d06560618bf5144e22041148bf30c1a09645e782131d622afc5ef97790816350421f8bab012a06040ca8083064a1b9a12cc0c3144e11c452e8213118908a606182291d622f7a114c7a701862fd4302888123ae277c4be932905162f3a0b2c0c512fe030c60d8965105a08441018b2516da4bb418f845d0fe6059c4088c0d07aa4ff4ad286410f421ebc60185b3127e124c1144083a9e6030c12c82111622084c55989db04de2e2c48a8165170e18143e783d713d627bc4be898701060bbc5c08b890c8a46cca50809510222df2177c0c3170e0f5c4f688fb04b20844588819d04262acc1378b8b13b629b4227808317021d341a38b7f020e0074190827316e621341774083818609641098ab304222c440ce923b13b629b41378915113248940418ec706421df416743d7818609bc5c587cf04b2084c55989db14da113c48a8eed10a621545c0426f818609644e080c304b205945c3888504de060c012864716fe0f6c1eb87d129e6084c54c9243170215c49f883e58f420cf21edd5cb29e509be1ed83b501862e245c383d707ca1e9c5c1860d0f420f6c0c092d90c4e09641018b57033a084c54c826f037d0f96061825904062d5c3228605110a4ca44e48eb1249e49e404143db81862e245c3825916ee0f6c5ab83e507ae35047588b7a87cb030c1ed887316ad0f6e06183da87c35de440843df824e08e21eec4c90a22125411881e487b7193c5c443d983ca033426780da87af030c5bc43d38f160d6a1e7c7db10dd0f361018c1a879708bc18c854d033103ae09f83bb059a08840598a21026a03aa1ddc09f188e2a9454d43b7843a088400e43b39e6a0ab485943a7833a2dca1d0c2a720f10e5678482ad1f8d0216042840e867b021419e4389810a1c4a1c0c08513410dde042890a86e702142104363810a155a1adc08506b50d7e042842680ab021402a4209810a08221aec08511190d660428bca86af0214520434d810a20621a1c085178507ce04281f28677021440a4339810a22fa19bc0850aa90c8e04288ae833302140cc431d810a23aa18cc08512ed0c4e0428bf0861b0214656430b810a17ba184c08519610c1e0428c0e860b021434a4303810a24ca17fc08516690bf60428b2885e302141e642e5810a2b7a171c085164d090e042824285a7021450742d1810a1ed2167c08510790b3604284b482ab02140aa42c9810a4b6a011c08500450b1e04288bc8583021424742bd810a46ea15cc085173d0ade0428b9c8567021465c42af810a249208dc08502350a7e0428c54853b0214670429b810a42ea0c1c08503050a66042970c852b0214b7f428d810a5c2a141c085148d09fe0428fd884f702148df424f810a498a122c085253d08fe0429372846b0214b254231810a573a117c085149108b60429554845702145a94229810a4e2a112c08524c108360428dc0841702147b141ef810a44a20f4c0852131079e0428f5e83cb021489b41df810a433a0edc085225d0756042884483a3021441f41cf810a210a0e4c0851f7106ee042913c837302147b341b1810a453a0d6c08520ad063e042904c831b02141694185810a448a0bfc0851c65057e042900a82bb021476a415b810a42720abc0851ec105260428e70824b02147694123810a3c1a08ec08507fd046604283f6822f02148664115810a434a078c0851cfd039e0428f6a81b702148a040d5810a451a067c085214d03360428edc817302147e040b5810a12d459c82428153021405a8860811745941568f70807706a41de401d810a006439c8511102600ec25a878b0efa))) (q (ReplayFast.packedGroup 6 0x9429c87830fea0cda053c0710c76029c35f872f142a06ca053c01300e218ec31786350c4e029c0e3878b0efe21ac483818d0d8e2a4a053c013004a14bc07d80a70efa1d945758239025e04fc0b083bb045e1fac1af80f710fd029e07d852f00260094424851115d608e418c8199027e0f2c041808102b22a6c04f8001016a1c043c3831d0dd6029c3a7897912b5056603882390102020c09f816315d603ec02680130c76189c0e684651462287435781592a7a097c372831d0e7e1bb4046415995d60f8c04440fb809a004c038863b0c5e18d4313817523960a3c48383cf0b5a051c5188c8515ee331a038c0710b3608e2038caeb03f201c40ac8225044e1dd407d8667188e362c6ed82a702fd03ee29280fb066248c2113c7f50485056611c80130f0e1e0c18482b30e2e4a9c041808106ba1bb4046815906fe03f464283a515ed056604180810dda02341ae8239013228749c683bc821f24e407ec2b306ee03f41548a7081fb0ddc1598375055a295473640fb848614d49188c3d060e0a9c6c4407195d607e426d87390f0601c419b809f01fa311a038c1f909b61e0c11c877500261e0435f8aeb044252ec5cd8b1b0762003c4e583f501f6043c03885b90b6e0d62038c5e10e721afc57584b31bf61cfc038410f89b61afc4e5862502b21e0c11c80130f021ce4575810f096637ec933809900e1043e24f808d0c5a18cc57580830102043c26086ed07420e020fcc537009a14bc293853903f208e44338aeb0c5a18cc009813f15ca007418c82270f0e1de416683cb0ace19bc1af42278632051c0f9808301120c74269808d06fe06ac2f2860f081106ae10f95c103561ec2106c5f50f6107e611c81f9007217ac29385370bbe5bd410640398b4a00e4460420d8a6e14e443386290b4a16ac2f385e90bd601341a680130716051c110829315aa29ac3418af7143a2a7425941f98a4e14dc31e81f5012a2d0c0418227082e08320f2c09f0609073e04c808c832b08e4158419189f60232086c4010536020431c863b0c4e0754086864b0f4203140c880810c0a552c9e04191818606445f2864104de030c3e786390c4e2d7443b8be08323030c5f1410d8efa5d72084c6230c6e073a040c081032a030c41688a30426080c062821115922db4592810d033a5b8c61f845d03e20e4c31386350c760234013843d0212308c19f845712fe49a442a9724830b009c444921b248e173c50a4165920a009a040c0810026030c0b28b6d0a921cd43a388a3004e030c009882d04260844b958ac9164a20441dc416581862db40b2819103c905960618b6d03ca228c0b281f9067e15c40c28c5f018a0e4c444882d01b646142038ce50ebe1d644a88bac830b228c0f281f9067e15c400980c3176a24fc455823307261104205818501b6217c0dd42338ae2004c0618bb50466111c11a4233901a0a74235915d030a45843b9841b22b6025440d889f1b2232348af41f9914619a4061882d046608c40fc4235a4722f62119c3d50186009445588a30466009449f80c3002620b4109821115922c949768eb110220c840b3836d0b6a0252119c025127e1fdc73e839282cb030c5b681e51146004c5da8c231976113c1a3833f0466059477697250fa61a62119c0c3105a19143208c210a360f520b2c9ef130e49a4451801301862ed46118347067e32ec33482330af22b240fc88a30cd220b4118819d07aa17f40b24233818620b46f1865d07aa09dc118c36b06510796451801301862ed404680270aea180c6118cbb089e07942a986190c2236d20f2c95312ae25fc4f694a10c2652b20cac0c318190646451859d05f1045e28293a5011903ee438824f188d020606183cc804f020401383c1011a539c04180c3032a182437688ab01f62bf41cd843f2c0503ee04080c311560234a738027078203ec5ed840b0026191401f8487042624d44fe8987248652845e940fb8102030c0ca88ab010602343768609004e10fc98589d3126e084ca7f80fb06422b2a07dc08d032a182404080c31156020c376930b13a624dc013843f2c69020640981912592572c0138889004a060c118808d022e0204061809f010e336c07d8a3317aa2ffc3e8857b07ca26e207dc09f25920094444849503c2084c19080fa83072224400858f0042060a040c1170186572c0128889004e023432381e50af602045ea84b7080a101c3e8809516261e844dc41e5822e030cae580251112009c5e88885080a101c3e8809516261e849f883210afd02064448885080a101c4ac80810129045e04692c92b96009c1e0803f004a2224450839b030608c44508183004a108c30488890186304c24a806d012a021c2038b130f4217fc37b89c90fd2020a043c09f03c901b61b48405013d009e04680c3032a01b42358117010e222401380250bf60bfc12587470eca1e846058c13276a108a043c1170186021c60e4117822e01b406180871d62250a08bcc5f00db01b40ca808d010e030c5f58be7144623945f1802503062f845f284d50105021e73e8be7010e09bc0438107839a11ac98e89c2810f030c0438eb1042208ca043c0c3020e06544418087002611c413c8bcd022e48945f141179106191411a808c820f030c0ca8881010e004c13c808d234a2f8c2ba819511020234304949d131624dc4bf89530186021c00982791752) (q (ReplayFast.packedGroup 6 0x10c035810d065a5ad478580a500c230b4aea406b85860ac40838f4a80870b0c04a82b11e960b147c0820b02da034a017c2390586082c0ca8f4b058a3e040178f6d078a05d447883f300863d5c02b8171085208dc409881b18620a647c240579eae082c1a780571f0a0d8478b839f2b9a1a1484a4057869e337c1cf964280873e047a5820b1eda0f1419280ab023230c41aa83531f0a0e3478b402f84720b0c0ca8f4b058a3e04381820b043a009417d80571eae0f1c021802f1f0a23bc1c695ef2d6a3c5c05280ef06a63c2c04a806b2e5e08dc43d405785f608e4352834f046e05c2017c90104321c0c10580431f0a0e3478b835302a6086c19983910cfa541ca8a825d1cee3c2c02b802f015a002a055c20b078e0d3c0ba88f107e602aa0bad64d29be3e0c18a8f0a82e308e4161820b032a3d2c1628f8119be3e1440d86a902e23db41e28429125222748d7417184720bec19783af0dc254547c191d91e15056609e82390586082c0ca8f4b058a3e040ac816d821a0f1c1b78f5682b308e416181951e96082c012836f1eae0f1c13e8f830efe04ec7bc413d84720b0c10581951e960b147c082412b3e1a1434f8f85103602548d7836106aa268c84a8f57243247dc1cf8391073a3cdc4e68f6c821b23c41f9820b069e02ae0558428820f082c1e083c71eae0de466f8f171f0a0dbc06cc3610129034e381820b05aa262419683c51e160c047b6407b8e06082c02288f5113a01ec5a282411f0a1a7c924407b841601ec055c81b070a3e1203dc34f11e20fcc47a889d0e06082c39484290d520f1c7c2837b1ead01e6162854080db12ec0464025804a030c563807b010202ac4e1802501862b340698ab7158e01b44fa9307158a190410188d500f207345618245033a129c061902b022605f45168083011a15fc7fc40d381862b1c03682030ffa2352055c23b00d901e601280c3159a1f3c563860500da201c03c83471dda2b044f58893059101b601280c3159a2b1c4fa88ed088a01b404a80d303ba02ac5608643040623540ce80810c0a05b41b38ac50afe15c432b8cf7158622ec8e181f708ed02ae055808081a7030c59940ab804a01b404a80c3159a23b403c8ac713ea18140b6948b158a27ac4e18fe312fa4f043d092bf145612a439c82c9057a286c98e8c3f01a629dc23b406d804a030c56688ed088a2b1c4fa8fe300da2b1432081070cb20364046808129160d9c4e189e90aea1bdc561977d0e7202ac8de805527d20adc0268a970c7622ec0bb81a281b300940618ac700da2b142fe86411fc62b343fd844500f227d404087cf29160d9c4e189eb13e215b42c9860f12fa24dc37487e70f4253fc15c82e50e86202c98e8c3f09b61a3c18080d9027a5a246854107804a030c56388ed00da2b142fe86411fc62b343fd844500f227d456089c3020e183c040948b06ce27c42b685710b2624dc56186e929fe04348e192511bbe4c7461f8477008e05c40894107804a030c5638641159a11142bf8367159101b698389c2804b3f8c0618ac713ea009c333810711da009456281831596020429989c303fa18141188ac102b21df40ba960113be5cac0364175833a0204061860b0b4a199c3d0973725b24fd40c08627037e4c7442e84c682b3030c4fa866704622b0404081831596182c2d281592e6e05ec1da8ab71576020cae0822882b31814061960113be5b54036c97d1985009608388ed01862b1c4fa86410bfa056444480252b964b2456081c115762adc04087d100da221404a81e1030a2eb44fc8ac282b3041c47680c3158e009c56581fd13861fdc44180c313ea067404091d712d2278c0b38937145a27644f98ab680870d54354881b00861c8a08dc0c316cd03b601380ed0772030c50f83e1047903b608d83b9064211cc235843d018605640768a2307c226ba076c1590106030c203809f090e24b449a88f91232261c040860502ea09d4123821106fa0bac176865d01da15344828a2f07c22c820baca1707c209620acc083018622845d98ae107c2091c04f8487164624b448888970101046e06283bd0186199c26481272ef23ac498e819d25da183c04c867f0c6a07c4132815902ea088c10e822100422a0c5118a17143e046c0c782f1070e07bc0f48247049219320bac3e10771056698e81cb0c4e4bb40ce8eb10bf600941718889040e2d8c4d6833681ef1a1c282921f2f0903ae0a3818c81af02141ad8b07099a134c16b8ee8816b5734008824106de0694ab683bc81631c341498105001e007c9b840a7873e545a038c23f230d0156575807101ae02c402680e100aa21c403880d7016a004c053863b0c5e18d43138493028e222c164801d01021e84147805f039a10ac43f87cf0c0a1f9c4e486f728e223fc32585b70b7e175a02ac0d7009a02d400980a700e218bc31a8627053603dc0758159120e311c226805482b3311c16640f78162038206bc0b50026029c03881c70b361e2c14d862f0c6a189c62380a9151e0a3a05ac013014e01c429c872f0e721e0c575862f0c6a18ec3138b75188e0cda053c0710026029c10e8221016a063429780d70efa04bc0b088a081af0874110818d043e006c00980250c7618e406b878701ee00b40a380fb8112020a07bc41f12cd035e0cc818d10d621941668863013e53ec64a80d7045d02d60538221043a) (ReplayFast.packedGroup 6 0xc840c6813f045e052c18c80eb03e6020c009877d0f0e48940cc83cb063a022402d826d09a60b84174808d206613ec1d2802f17260972003c0830642001c060814b004f4e0c0818003001b015c04640078642001c57a82570055001e1908aeb043a020c009800d028a05040158027070a020402c8a8702e648e41de8811011a55bc376800700060ab48bd84cf1ded01661908141028a01ac190878703a20eec0544027864200340a0802b028a02bc57587810f0652ec27d808d004e020c04086ed010e0192006c00d0f0a042a006c21d06420e1405c814d16aa01145858683001a002c016805913a102e6190802b029e1e2c0e887091535021e0ec8908801b0c84575821d0026003404340af96c60c82043c017034e0a4c09a81eb057a2a6c015800101c2024407180d906b61334046406b89f6035c04640598bea17945758b0b09ed013e16883390a9a0d5c0278269055a3cb2027cfa50a9a0ab479d4033828e004c3c18321006648ec5cd8049818a0cda017c055064100ae02c802b0ef21dfc017402b805601640278239005601640a5813f00921e1c000809f010e033406d80b9266e06c202dc0c3175d013e017814b047100ae015804900b61e2c027405b8056012402c802f0f0e013e04f824280930164024402b80b200ac024c7850f0200ba015c059005600bc3bf878b0002034c057809f00d60124043838101ce033c0d880c70d6900ae00080d3015e016435d82390d72049c015804f0f121e1c04f808701ce0f64067815f101e016c4a288a90b4d03660f382a503bd034e2a380d301c20362071c115054a082a070c78b013e02a206cc059005e004c58640d3802601645868785005d02be05780590f0e1e2c01740af813e0332056c131026e048a03dc12500f6072202cc05900aa2bac04f80ad009a006414082cc815b027c5758055002601640c682430f0e02bc05680b381fa020a057c0830b4a2bac02c809f04861e1c115818d00aa004c1bb8af7127214c41d683ab094a12c2056c9390a6248a2055c1b9055606b203dc1310252055a02ec30108e9016605580130f0a1e0c02a8781031601ec02c938f00b901ee3c287810f0601ec009809f070205fc06d80cd09a602341bf860b041a13fa055c0ab0f0a1e041cb40ab8abe12fc25e84df00261e0c130807a8087286c05540118086084400840ab8cb20752052c597011902161c2882280f7020c035c09f0702033413580ce80bb027c1b140598cc6003c5cd40498992079402a9202808707ec5a64041942a222a01dc05f1409006600c814706421e2c3c3802f00aa010a016c19d0015006601d8783009201047f1819d082a0b0c0168197033a105416182b50032222a02bc6ed0101012604180250076015c02486f5145a023403f80810dda1e1c0ae4057810600ec3c18fe304a6067402b80e301c201643c382c301ee0dda02cc1350a02004c3c382c306ee00b41d2847680af005c057800a8077270c01d804381061e0c0a38321027e1e2c009877d0f0e2cac5c98b95005e20bc026837701d24dc412e83a501662884185822f0796078c08d403b938603742cd8055028e1e1c0174033833a00ea017c4fb010a0232008c2031661002e2d18ab0800f000c0608aeb03b60a8415690e722de2574a5d814e8007000c11c8aeb000e052c0a38da509f60234042800b0022133c8b782a321ce0aec17a847f22a900460018aeb0472001c0a3814b09f602340428da522f60a8c87582bb05ea11fc179400b80062bac11c8007028e052c27d808d010a36941a182bb05ea11fc771400780062bac11c820b1eea001c7a5800b1cee4e444ae8a0b029a2bd43628f8105a63e1428a881b1f0a3dd4105801107063c5a008c16703ae16bc60285c917fd002e001820b0016153c59d8f1701b23e12005c36f00163e040018aeb1eea3d5c1c183851e2e0ff47c2400b800e3d2c00988b2800f082c0018aeb04e62c1c4ae8e77000e3de427d80aa800f000c10582730f0a2c1a001c2c3058a0ac47a58f810e06029490b8f7500063c2c003831b001639dc022814d04823de434085152a123cdc03d832c80170ac41618f4b00063c2c05680a5242e3dd42448219058a3e041058059006600447ab83c72d6a23bc478800b07e6054c78b838d1f0a206c1aa842880230b0c0018f0b00b2001c09382b11e9602b405282c51f021c0c1058325005e015c0088f372b3e090416c832d1f0a1a144798361116a425407c839d03c63db2017c0a5012900460278f170022082c1b08f8529521e5c4de839d04020a62003c2b105863d2c0018f0b015a0b147c080a5242e3dd435584890e0608641058025005e3cdc02182d900ba0cb447788e123f2001c73b813d00660044027800b1e2e05a41b0835309363e147ab807f29520e441264007858600bc79b8043014a082c5a28f8506c25cfc78b40038586029490b80d3005e3cdc1628f811eea1aac10582b11e9602540018f790f161dfc7c38f83299e1b4416d89a324ca48648fb800704aa09f41c8832707820d147ab40038586029490b80d3058a3e047ba86ab05623d2c38185150e4a268c4d391f723f24acc73b804500c201ac04e96b50992000c24c40d3828a05047bc84fb1cee02ae5e2808c814b0b0c0528f37064200ba052c34f0642010e04a823705620b0c7a582c51f021c0c10e81591cee)))) (q (q (ReplayFast.packedGroup 6 0x27fa004c001008e012400d86c3260a48a427584e1260e008400487330175002604c93070042024c05d936f0026032c004401b8002006c9838973003e188431981d4803f00040da8001008e006c98384af009248a4342868103ea131c5d683b50fbd006e000801b12e606dc2e2401b8042000402382bd0036007c04c8093282a00a40c685ab009e0754a4a809900b20ee40db834080b31a0c14b82f505ee0caa027c2bd0c4a18b440380130839007e00f80008037000400d801f92364d7a00dc001036e0124023801f000217149148685012a09fc1a58349073a201c1414001877e0154027804700920004258935f02aa201c02384b10d06237c050807d01d500060fa804f008e13bc270801b0c42195ca4a87bd077a01641c794850002026a00dc3bd008e013c02a84ef09c2006c91487bd03aa18cc0fa8059071e0004a42934c80b30e8cafa401b80aa192c2e085a509de07d400080470036019c1de87dd1435006e00d934c80ab0124200404f808e1b1ca4a938f010a1e92024c001047101162c0857d084500f60618c1d0067084c00c402f8f164562015c2150eb5006600080248023049c7f1400d8c1e0232004c02d1fc5001e1b7811c8007254458940018642001c00487830f0e1e2c00c802f000601ac000800d160d00060018019064200243c187870f1600bc03583d32c56001c00080e301b21454266808d01320042001c007143a00243be878b00260c8438b8003005605042b3803d0a8e00643c1802f2c56001c04c808d2a2600cc0228ad0806707240dd82e702b5000e01e85470642004c017801900121e2c3c3877d0f06001c0938003076600cc0a08395009e0ab40248f7c809f45fc024c2e72a2500ce27d808d00660ab402f917a800700bc004878b0f0e001c001808d03a613ea001c03d0a8e004c1908717003200243c1802f2c561e2c3c3877d0092000c156918922de013c85c85170282159c0c98fca8093015c041404589920d942b78448807b0c8400c80090f0600bc3c58787000e0acc01e800d8106287404c800c807b0acc168802b09f6023426984cd007900be00c80090f0e1e0c1908aeb031a00bc0a08b69016500be00c832100121e0c5758045005e11fc191404580121df43c5801306421e0c00c8aeb031a1c5c2b3833905a2001c00080ab0a9a046c1018448805f00243c1801906422bac0c6822b00aa1e1c00980e5120e00bc34186c30a620a4c148800f003e0fa41ac85bd095e020c0c3809901f900be575822b031a03944838055010600bca4a9229153616f42dd83e906b100be575818d008e043a00cc0090f161e1c3be878300260c8409f8019008a0154024813f00121df419080130f061e1c3c5816300320114575805500b202341bf804d069a00bc914860b09fe17d42f687b101f500be00487830642004c3be87870f1604fc00c804515d6058c017868101f60e9412f4059809a1324258868304a207cc18c84d3140501160b180c109f60234032805905760114001406582c613ec04680c100ca0aec0018ebd0546017a032c4fb011a2cfc02f82a9062d017eac9916a80b3016426984cd1d3a0aa47744059809e0aa483190751d424cdc7cd404f9dee133c8b7404589a6133477482a31d7500be004801908fe0c840b180090f161e1c3c1804515d60c2c0178049809a0a02022c2f3032100f673982ad1dd100ee02a929c8067000c0198e7514523dca019cbc5099a39ca013c6050c02304a004c0090066009c0038013064228740628cdd21520cf45ee812f048648540b193a3070e0ee2019c0c3004e020c0038013064200cc015809f2a0e033ca89896d048e212c04040338186107c4ce4027800e004c19080091ab22cdc0138ca5153619ecb8f85cf246e030c2038a22804f00ac04f81470152257419b40098186020c0098321004e1e043c2803300762bac459895d09f600ac004808c80770c8400380270f0200cc01d80130f0a1dd411080b1020a020c0a78a1d01320204484808d00be1bb45ad887f0856046c8be866b2e4500ee48483368067009c3c0800700261134041832102c6369415f890906e6534cab140278066009c1908163005604fc0a5800700260204484805f025e03241668b5b08561e343a6871704a255bc9b38b66804f0c840a580c1004e020a019c007064200cc0a6803d15d62bd45aa80451982173c40e80812cde00ea01ec0c5048500ce19080331212090a019c321000e004c575962b007a2bac015844d121202a40458717160a1ffc1f883ef03ea18f45ee81d10cb64fd420685d88013020448486ed00c9001e190804902c604fc019804f0f061e0400380130056020c33480c508fe0dcc0049563074a03b482c85e52b810126019804f0f06001c02483208067013c3c2800700260c8408282bf0066053a027c0070106004c190805901121df43c3878b244a031c05782d1009e03f400081410156021c19c854d017102be190801300b204fc0578b38818f2da457b92d503522dca027c321000e02243c382b30efa48943c580590106004c07e8141010e013c05cc4490186132a044c0070642022409f81410056121412140898642004c02c87a3011202be04392d5077902265b98a45035211da043d6e3074d0166003832101d600ac02c82cd031a052c0b0813f07762b84403829b2dc632f408e4059800e) (q (ReplayFast.packedGroup 6 0x1ac00d8039043a222c3be80132cca0dbc04280352512188c312890d003e321434e96f9001100d61b7831301090096235810a80171dac005401f942a216c38c400b800e4e3c3638053042e01ac0fa8039010a0ef431380b5043a28740d481ed001607ac1d486730051001e00380188017005c00540078ed60b0c003801f017200d4029821d176e150c0e3850900e60dbc487401f8d8e014c0908024800f1b1c0298121004a001c02986c70242029400f8777015d007e052801f000e014c5db86c702420ac43c39315011d007e0298bb70d8e048400f400780a62edc3638121000e007e04480cd014a0b0c26d400780a62edc06280350d8e048400380190586004c9f480a1003e067461240a1806a014c5db82c30d8e04840fa80390efe1de40e3870f004a023e10e808d00ca17cc04740358d8e014c09080070c46189429585370a6a195432c80cd00320ac401a80a10ef202be04685f51849028600980c50d8e014c090810b03ea00e410e9315015e1e3454980a10132158c34e801f033a17e452c879b08ee030a00fc0fb003d02be10e878700820194047c69d2cca239a01ac0130562001c312852b0a6e14d432a8659003200f43638053019a189c3118121021607d401c821d294602a40478035262a1e340578041017e17e40cd8072806b03143be80350272039a057d3150f1a01042b185f9033a03ea047c0070cb200ee08d803c806b01c41bd82b10459001e158800706de0c4a003c007094e00ec0fa803926021b1c0298121043a00a40cf8c2500e6009604480cc800f1dac003803b03ea014c3638039004a02bc2958521019a18f40e6803514390226b3295cd250500d61c292d8804b037401a8024800f00d401d8089011e037416282b1038e001a047c4a70d8e014c090821d015e14ac06689d5030206fa044c03b03ea00e4044852b0a4218f40e68a1c8113037408f803b0562001a01ac0e5007607d40758129006a037401d81f500a61b1c01c821d01f2129c04780cd058e00a407b8655017a38f201ac1f50076022406e80eb0252014c363821d006a4e4407bc30d2af203fa01ac053043a005c01a8a1c81d7014c01c821d0a56148407593010259022601d81f500a600e410e80890caa4c0407b852101d604b631e81351462023c50e40f78252014c01d80f68253037408fc2c5038d022601d80530d8e08740668089146203de06e821d01ee039415884432af204d201dc11f058600ea08fc0a50c4a014c36380cd023e0e1496c876a823f0374077803a8187012c14f40278186009a08ec0c3182504660618b2281b3030c51d407d818628da025c04b0231017eadf811c8097265c1e283c32195008600c807d003a008406980d901561dac02583b8804301f406980210592007426d4021812a01f432c80d30042017c00e80e101b24d0c36181c50a0e1d2416e810d00a605ac02d801880bf008402f809314361e1c112405f8026196404a807d01a601244098511003a006407080d905fa485c05880970c6218ac283850907821d2402f878f0f260084041876b001a06ac08f802902a2066c074837707723b241c8826306ea0cd4a8e8674803b012400e407d810601f43d080a501de16340628081040a084c2244121801a183406640fd836e03f2071c78b01c50446006876a80fb034c03bc78b03a101ce03e8120803b0ad4161801c802b01dc0ce8111116e00a400a82fb010e019c0394121810e00a2078d239021502ae311863703a902467e68f9f04da3a12027c7870122013c0628fd081230f7c15a405b8aee04a2027c0f127061e1c2b6809100b619942b493d1009e041c06285e10bea17cc2be85811f5e1ec466582db1f4d024611787010aee15cc04880c51d0e365c7d08d990242120413380a101563e9c279953c8123024406281219f4204847e2405b8f0e016c0628faf05b60b7c7d3953f1f8503c63c380c51fa500ae0a4812d01e1007e0159625003d04a62c0844880cb019404641278a5a085a091c7eb048e0e6a090c6ad0a2a117a08fc067186a023208ec30f0ac5046e205810a82330464085411580da03049e4403b89b600ec39e400181920004046410fa1ca0202074cc350bf20274054400b81d2002a086c6c30199042e0198be6820f01b42b4410580d602cc2e1400980ca002204ec1270139040e09387b28137049c04d4101824e047a07ec12708f103ee0938120804b053c01240af815e0092044c089004903e60e7802481bb037401240f786360092077c59b004903b60a5802481d7050c01240e982020092047c08f004903960a08024800701240014035839a00d2021c0d30085012e02592c281c7012410440e1809232ca06cc0d3194500c602a803081af012417140d380921d0a04ec4c90139033626484b281971324257408d89fe0232064c4f70119031e27c808c8183164404640bb89d2023205cc4eb011902ce24f808c8163128c04640af8b320232055c4ed011902a6270808c8143137c046409f89ba023204cc6f90119025e250808c81271bec046409189e20232045c4e701190226048808c810f024c046407d812e0232035c60b0119019e25f808c80cb12f4046405f80421a7202cc73104b609b44b1404f8bce577200fcf712b763f0a00dd38f00a61b1ca4a8085242d002633387d90bf10006023800100121b1c9c79495260e) (ReplayFast.packedGroup 6 0x6461f8315008604e42604005802a012439e80090032020c008876b003a01fc0029379013a4904005400580921cf400780090a223a7c73a81251de23bbc00280370e020d4427a400b833a012439e800f001201440c681c70016006200ec0090032005400880490e7a005c3b5819d0cd2003c0418051031a071c08b800d003a0234005c00b03d500760248009001e014439e8541002e17cc2f380a90f62298a00ac0190022012439e800f0012071c2a08019003a553c02d80b104261fac00a803b03d5005600c80092a9e11240798049001e020c0288017002a00a405c80b5123a1d34048401d809200240078083002a00f439e8051031a005c00c801d0146027c341868b0a86472432a801f022e002c2058376803f0124004800f0106014439e8541002e005400c8581019a02e400f401d8092002400a873d002e1e3400e87cb0be60224445401f808e0dda00ec0490e7a003c0048051031a013400b878d0442150400a801900b6025c00e400f80321dac010877d002a0064445800f005a0042007c049010600843be80810082007c00a888b00260ad416183b900d6003c050401f802e002400c85e1001a1f2c02d894c801f06740418017001200642ca81bf06ee298c00f83710276003c1e38eac80830124010801511161df400982cb01be006437781bd01a200443338009003207c40f5885d0c6a03a4571402180920ad416582c3002e00243c68083002603140108059055e029ca19804a804301ac00b80090f1a020c0098015018a420c0db8053004203c41da80ae8043020c0628049003214441dc800f069e40b486190931fde1c0c209401781761e1c3bc8017003200840048133027201ac33481b5037a03143c08013008236242a086d729f9010600c86ef009d005e01081b5037a005406280090032004433480411116394c36b94fd0ef21e04009854115c61bbc00b40418032004402096d50eee5caa020c0210012020c06280192a42004c3c3800f216d00863c38020805b0ed423880f52cb90086062802d0f02010400c808300fe0034035819d0cd200240098021027606fc7299071070e327413390b68083006400a803d018a002409d8070805b005401e802d0f020cea016c041001a024c04c80c51ac601ac0ce8669001200b406380670f02024c00485410c2a2b8c02b8655095604145e3919f02f205ba02bc0150032474c3e287c1121e1a6c1ef8a96805b0054059802d1205010600a80c500123bd401e801900b6390c3c0806f0d6e0cea015c20f023100a603d80ad00550086004801927060f7c028401d91160104044401580121964069801d0a8604243c3800900420edc0698659003a150c28480ab0a0e25440248051031a004c04280150176003404d807300c9005606980090cb200742a180ab2686038400c8015008e020c02d805709b100260048049003a031405d808301be006401480a5013a067c030878b0f12018c047801080c700f402b80628053031400c80a50f1200a404040bd84261faa05dc76b003101a6034810a80bf0f0402f40b987822bf2011c023021502de0d7810a807f0f0401f40b5a6d2042a057c3c111ad028e1e0968281430a34085409f878256fa04dc4a70215023e815810a81174ba40854089a50e042a043c80d021502161e0829680f3118c08540178ed630fc008400981060024052400f8426048a004c58d00321dac00880790026012400d80c50e7a207c61f8009271a020410987eb091a0e6a004c07f0012005c007809d0109002603f8009010b020444586ed0f123bea03cc0490036038a034d2a3268201a4080406b80220062031c40b01a90176575800680a7028c0674051800e01e2026c2890215010e83890b704d245f201dc063033a026a01cca590f361e4c1ac85bd077a4b641dc40359516042a00dc01b010500b63c987c0803f2a0474b86e3206d006e00d80bb0172001c00f80c50f16016200fc0c5003602ec04f80b90116001c009878b150a007c72c85cb1ac5007e27995c080370314040801b003e14b4297852b01de4fa43c480130f1600a4041800b0dda3f3c0958f86803f006400f8789008e020406280298f165744041401f803600b40148007042e1b0c1ac8019003e32f41f492e90021006e0168007003601341c4401b80360634076852f29a900b6007801b002e031400380350a5e03bc0c687890f1602dc041809d14a201fc0958e86805303140038051038a006c0168029002e00e4297818d050e03bc3c4878b010602740e8803b055d00e6016802900a200d600b8019042e1a0492c80c5000e004c3c58083013a098402c402d80a214ac2de80ca8053014400d81c5005a09ec01e8029003100b6028801b000e006400f852f031a088401682f505ee1404008402d800e014400c801b003e14bc0c682970d0608840e2868b008600f4014c78b010601fc07e833a803f085ca6a83890026289200dc6bf024d0056361810d042e1efc010400b816e00260308100800f485c02986c7007208740fa8007271e006c10b806b00160b0c16282b1018a00f40048081076a00a4a4c94b101f2021c02e819d002a00b407480351856044c080801f08ee3a3a02ec213137500a61da821d269e30940cf819d06de021401a80290216441402e80c2803f1f5491b878c80130ac4162800700164e3c3638053042e))) (q (ReplayFast.packedGroup 5 0x123442c917d005e01e41cd40038066000c1da839a8007020c00c8001001e0314246808080030014009800f0066002c48e844f0846228400c80c5000615cc224806d001202ec006839b000e0004046803d07a227c40ff8285126e21fc04a8487033a02e49dc809b00e5001e0028033001a0e6c05d8009084600640018573089201b4009936f0cca228400782d500160314049809901061a740ff81230b5221fc0ce85f91b76001c00a83b8800f001401988a1084600640018573089201b4009936f0126026434e80090b52199405d800d03fe21fc0ce85f90f36002c6dd8049018e001c01c940106b1005604180810dd201d4a7e827127ea23a401389cf2615003600280bb001200cc2118019000615cc224806d00264dbc33288a103420034049809914b2248c34e400d800a004c01984230032000c2b98449001202ec040806d001e002c48e844f000200f4aa68188801300cc00c800d0055000e00c811100660024224806d00264dbc00c8011001e002c48e844f11420b54062801501b6458400b809301321de4041869d020e000c1888079024642da00bc005001e00cc005891d089e004c0628009089201b400a916101b6006400882d501920004046805d017201e4a83804301050056002888b0f0e0002004c005001e00cc005891d089e108c06280090031004e002800f0066002c48e844f0846031400c856d0026030422480098e9a070c2ea80088027020400280190206003c019800b123a113c3048013023a169400a948b26a6147c01e87ef0cae07fc43f876b033a022c2ae808e802b00140078033001624742278423018a27ac4be8049003602ec30693c10f425e1c9fa803d2a9a0252009c013000a00cc005891d0846003c227856b007a012424a86490ada036403e80c50a3e043c30c87f9002a17fc3f1896b108e147200ac0550f4201da009c0050066108c00c89eb129626fc041400f802600cc3f5400b810201aca7380190016001400a801300d6003c01f80c5002e060c01880d7004e1e8431f8033084611241cd87eb023a197c28193290b42271c9de891107922d0404140178032084c002801300d6003c01e840b0176003400a819d018a006421184490ae6020c2ca812302b61e2c0674015802601ac00780bb033a199c06280190eca059400a800d018201b408a805f0c4618c431c80d704ca17e498e803d10ba102c14a80bc802b0064005c2130026031400c839b00161faa007c019006a1d9405b8025010e008c034400b891a020a004d2a9021d000e349869b0d1a102c202803d00060252002c01300d602ec0248009001e020c002877d00a21cf40e380c5002e) (q (ReplayFast.packedGroup 1 0x3c16a80c500fe1e1c77a87790f025264a8291852cde511cb814003800a004c00c8001008a004400780330016247422780c50006025404180810dda) (ReplayFast.packedGroup 0 0xc876b0006020c00280190002011400980330846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39820 : (runProg 6 (evenMask 217) (s39820,get4 s39820 0) p39820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3134 109),Z7247,(R u1 Z3 1)⟩,⟨(R u16 Z786 16),(R Z4031 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1518,(R (R Z5167 u78 78) u112 112),Z1518,Z1518⟩,⟨(R u43 Z2245 43),Z6438,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z161,(R u32 Z3277 32),Z7487,Z161⟩,⟨Z1067,(R Z4536 u112 112),Z1067,Z1067⟩,⟨(R u32 Z1629 32),(R (R Z5411 u84 84) u112 112),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2506 113),Z6742,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z328,Z3557,Z7697,Z328⟩,⟨(R u88 Z1182 88),(R Z4884 u112 112),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1889,(R Z5701 u112 112),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6882,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z3759,Z7838,Z501⟩,⟨(R u92 Z1346 92),(R (R Z5081 u78 78) u84 84),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2067,Z6082,Z2067,Z2067⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7027,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3182,Z7292,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4144 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1535 32),(R (R Z5190 u78 78) u124 124),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3351,Z7535,(R Z192 u84 84)⟩,⟨Z1103,(R Z4706 u112 112),Z1103,Z1103⟩,⟨Z1769,Z5481,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z350,Z3595,Z7732,Z350⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z4914 u78 78),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1970,(R Z5814 u124 124),Z1970,Z1970⟩,⟨(R Z2755 u56 56),Z6935,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z3800,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1389 92),(R Z5100 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6198,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7081,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3207,Z7435,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),(R (R Z4180 u78 78) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1574 32),(R Z5253 u112 112),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2330 45),Z6628,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3418,Z7562,Z247⟩,⟨(R u88 Z1132 88),(R Z4760 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u107 Z1827 107),(R Z5539 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6814,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3637,Z7786,(R u88 Z385 88)⟩,⟨Z1292,(R Z4974 u112 112),Z1292,Z1292⟩,⟨Z1992,(R Z5872 u124 124),Z1992,Z1992⟩,⟨Z2778,Z6960,Z2778,Z2778⟩⟩,⟨⟨Z618,Z3847,Z618,Z618⟩,⟨Z1466,(R Z5120 u78 78),Z1466,Z1466⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨(R Z2993 u124 124),Z7144,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3252,Z7468,(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z4318,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1609,(R Z5326 u84 84),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6698,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3501,Z7608,(R Z294 u78 78)⟩,⟨Z1164,(R Z4798 u84 84),Z1164,Z1164⟩,⟨Z1867,Z5600,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3694,Z7807,(R u65 Z446 65)⟩,⟨Z1326,(R Z5062 u78 78),Z1326,Z1326⟩,⟨Z2038,Z6016,Z2038,Z2038⟩,⟨(R u120 Z2819 120),Z7003,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z724,Z3878,Z724,Z724⟩,⟨Z1498,(R Z5140 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2228 107),Z6372,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3063,Z7198,Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3143 109),Z7263,(R u1 Z12 1)⟩,⟨(R u32 (R u16 Z791 16) 32),(R Z4104 u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 Z1522 32),(R Z5172 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u43 Z2250 43),Z6498,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z165,(R u120 Z3292 120),Z7493,Z165⟩,⟨Z1077,(R Z4612 u124 124),Z1077,Z1077⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5418,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6749,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z333,Z3564,Z7702,Z333⟩,⟨Z1186,(R Z4896 u112 112),Z1186,Z1186⟩,⟨(R u109 Z1925 109),Z5741,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z6895,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3763,Z7843,(R Z508 u78 78)⟩,⟨Z1350,(R (R Z5086 u78 78) u84 84),Z1350,Z1350⟩,⟨(R Z2075 u56 56),Z6098,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7031,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3189,Z7407,(R u65 Z34 65)⟩,⟨Z900,(R Z4156 u78 78),Z900,Z900⟩,⟨Z1544,(R (R Z5203 u84 84) u112 112),Z1544,Z1544⟩,⟨(R u109 Z2318 109),Z6594,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3359,Z7545,(R u1 Z199 1)⟩,⟨Z1113,(R Z4733 u78 78),Z1113,Z1113⟩,⟨Z1774,(R Z5494 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6792,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3604,Z7774,Z354⟩,⟨Z1266,(R Z4920 u78 78),Z1266,Z1266⟩,⟨Z1979,(R Z5836 u124 124),Z1979,Z1979⟩,⟨Z2759,Z6941,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1393 92),(R Z5104 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6210,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2959,Z7098,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3211,Z7442,(R u65 Z66 65)⟩,⟨Z953,(R Z4188 u78 78),Z953,Z953⟩,⟨(R u32 Z1578 32),Z5278,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2334 45),Z6646,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3454,Z7584,Z267⟩,⟨(R u88 Z1136 88),(R (R Z4765 u78 78) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1837,Z5559,Z1837,Z1837⟩,⟨Z2574,Z6834,Z2574,Z2574⟩⟩,⟨⟨Z392,Z3653,Z7791,Z392⟩,⟨Z1304,Z5023,Z1304,Z1304⟩,⟨Z1996,Z5972,Z1996,Z1996⟩,⟨Z2802,Z6965,Z2802,Z2802⟩⟩,⟨⟨(R u109 Z657 109),Z3859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1472,(R Z5125 u78 78),Z1472,Z1472⟩,⟨Z2206,Z6326,Z2206,Z2206⟩,⟨Z2997,Z7162,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3260,Z7474,(R u65 Z125 65)⟩,⟨Z993,(R Z4402 u112 112),Z993,Z993⟩,⟨Z1613,(R Z5339 u84 84),Z1613,Z1613⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6710,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3512,Z7617,(R Z298 u78 78)⟩,⟨Z1168,(R Z4821 u112 112),Z1168,Z1168⟩,⟨Z1875,Z5626,Z1875,Z1875⟩,⟨Z2628,Z6865,Z2628,Z2628⟩⟩,⟨⟨Z469,Z3710,Z7817,Z469⟩,⟨(R Z1330 u28 28),(R Z5067 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2047,Z6042,Z2047,Z2047⟩,⟨(R u120 Z2823 120),Z7007,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z764,Z3882,Z764,Z764⟩,⟨Z1503,(R (R Z5145 u78 78) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6400,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3076 u28 28),Z7206,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3151 109),Z7277,(R u65 Z21 65)⟩,⟨(R u32 (R u16 Z796 16) 32),(R (R Z4128 u78 78) u84 84),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1527,(R Z5177 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2299 45),Z6520,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3320,Z7499,Z174⟩,⟨Z1090,(R Z4675 u112 112),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z6760,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3572,Z7711,Z340⟩,⟨Z1191,(R (R Z4905 u78 78) u84 84),Z1191,Z1191⟩,⟨Z1943,(R Z5750 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6902,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3769,Z7850,Z512⟩,⟨Z1360,(R Z5090 u78 78),Z1360,Z1360⟩,⟨(R u120 Z2081 120),Z6118,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u49 Z2902 49),Z7036,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3197,Z7414,(R u1 Z38 1)⟩,⟨Z906,(R Z4164 u78 78),Z906,Z906⟩,⟨Z1563,Z5229,Z1563,Z1563⟩,⟨(R u109 Z2322 109),Z6599,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3378,Z7552,(R u65 Z225 65)⟩,⟨(R u88 Z1122 88),(R Z4751 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1780,(R Z5502 u112 112),Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3616,Z7778,Z360⟩,⟨Z1278,Z4929,Z1278,Z1278⟩,⟨Z1984,(R Z5846 u112 112),Z1984,Z1984⟩,⟨(R u120 Z2764 120),Z6945,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z593,Z3820,Z593,Z593⟩,⟨Z1403,(R Z5109 u78 78),Z1403,Z1403⟩,⟨Z2176,Z6230,Z2176,Z2176⟩,⟨Z2966,Z7119,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3235,Z7455,(R u65 Z70 65)⟩,⟨Z959,(R Z4236 u112 112),Z959,Z959⟩,⟨(R u32 Z1582 32),(R Z5298 u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2338 45),Z6660,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z271,Z3488,Z7599,Z271⟩,⟨Z1141,(R Z4779 u112 112),Z1141,Z1141⟩,⟨Z1853,(R (R Z5578 u112 112) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3675,Z7796,Z406⟩,⟨Z1312,(R (R Z5048 u112 112) u124 124),Z1312,Z1312⟩,⟨Z2012,Z5996,Z2012,Z2012⟩,⟨(R Z2809 u56 56),Z6969,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 Z664 109),Z3863,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1488,(R Z5130 u78 78),Z1488,Z1488⟩,⟨(R u43 Z2218 43),Z6334,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),Z7169,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3264,Z7478,(R u65 Z130 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4414,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1617,(R Z5382 u84 84),Z1617,Z1617⟩,⟨Z2456,Z6722,Z2456,Z2456⟩⟩,⟨⟨Z309,Z3522,Z7622,Z309⟩,⟨(R Z1173 u24 24),Z4836,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1879,(R Z5651 u124 124),Z1879,Z1879⟩,⟨(R Z2650 u56 56),Z6871,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z483,Z3716,Z7826,Z483⟩,⟨(R u92 Z1336 92),(R Z5072 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2051,Z6052,Z2051,Z2051⟩,⟨Z2839,Z7015,Z2839,Z2839⟩⟩,⟨⟨(R Z775 u80 80),Z3886,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1507,(R Z5158 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z6416,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3108 45),Z7218,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3173,Z7283,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4136 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1531 32),(R Z5182 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u45 Z2309 45),Z6572,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3325,Z7531,Z185⟩,⟨Z1095,(R (R Z4699 u112 112) u124 124),Z1095,Z1095⟩,⟨Z1754,(R Z5459 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6782,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z346,Z3589,Z7722,Z346⟩,⟨Z1200,(R Z4909 u78 78),Z1200,Z1200⟩,⟨Z1959,(R Z5797 u112 112),Z1959,Z1959⟩,⟨Z2731,Z6913,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z532 43),Z3794,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1383 u28 28),(R Z5095 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2088,Z6168,Z2088,Z2088⟩,⟨(R u113 Z2930 113),Z7073,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3203,Z7419,(R u1 Z42 1)⟩,⟨Z929,(R (R Z4170 u78 78) u112 112),Z929,Z929⟩,⟨(R Z1570 u78 78),(R Z5242 u112 112),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3403,Z7557,(R u65 Z233 65)⟩,⟨Z1126,(R Z4755 u78 78),Z1126,Z1126⟩,⟨(R u43 Z1789 43),Z5521,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3620,Z7782,(R u16 Z368 16)⟩,⟨Z1283,Z4936,Z1283,Z1283⟩,⟨Z1988,(R Z5856 u112 112),Z1988,Z1988⟩,⟨(R u120 Z2774 120),Z6955,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z606,Z3825,Z606,Z606⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R Z5114 u78 78),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨Z2196,Z6300,Z2196,Z2196⟩,⟨Z2979,Z7139,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3241,Z7459,(R u1 Z89 1)⟩,⟨Z980,(R (R Z4294 u84 84) u112 112),Z980,Z980⟩,⟨Z1587,(R Z5305 u112 112),Z1587,Z1587⟩,⟨(R u109 Z2363 109),Z6686,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z283,Z3495,Z7603,Z283⟩,⟨Z1160,(R Z4791 u84 84),Z1160,Z1160⟩,⟨Z1862,(R Z5585 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6853,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z3686,Z7803,Z429⟩,⟨Z1316,(R Z5058 u78 78),Z1316,Z1316⟩,⟨Z2021,Z6008,Z2021,Z2021⟩,⟨(R u120 Z2815 120),Z6988,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z685 16),Z3873,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1494,(R (R Z5135 u78 78) u124 124),Z1494,Z1494⟩,⟨(R u43 Z2224 43),Z6346,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),Z7191,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z151,Z3270,Z7482,Z151⟩,⟨Z1057,(R Z4504 u124 124),Z1057,Z1057⟩,⟨(R Z1621 u96 96),(R (R Z5392 u84 84) u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2495 49),Z6727,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z321,Z3536,Z7628,Z321⟩,⟨(R u88 Z1178 88),Z4858,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1885,(R Z5682 u112 112),Z1885,Z1885⟩,⟨(R u120 Z2660 120),Z6875,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z489,Z3735,Z7832,Z489⟩,⟨Z1341,(R (R Z5076 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2058,Z6070,Z2058,Z2058⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7022,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u16 Z781 16),(R Z3980 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1514,(R Z5163 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2241 107),Z6426,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3117 45),Z7239,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3137 109),Z7259,(R u1 Z4 1)⟩,⟨(R u32 (R u16 Z787 16) 32),(R Z4032 u112 112),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1519,(R (R Z5169 u78 78) u124 124),Z1519,Z1519⟩,⟨(R u43 Z2247 43),Z6442,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z162,(R u32 Z3280 32),Z7488,Z162⟩,⟨Z1068,Z4546,Z1068,Z1068⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R Z5415 u84 84) u124 124),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u113 Z2507 113),Z6743,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3559,Z7699,Z329⟩,⟨(R u88 Z1183 88),(R Z4889 u112 112),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1892 45),(R Z5727 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z6883,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z505,Z3760,Z7839,Z505⟩,⟨(R u92 Z1347 92),(R (R Z5082 u78 78) u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2072 u56 56),Z6086,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7028,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3184,Z7398,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1536,(R (R Z5191 u78 78) u124 124),Z1536,Z1536⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3352,Z7536,(R Z193 u84 84)⟩,⟨Z1104,(R Z4708 u112 112),Z1104,Z1104⟩,⟨Z1770,Z5482,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z351,Z3596,Z7770,Z351⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R Z4916 u78 78) u112 112),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1973,(R Z5823 u112 112),Z1973,Z1973⟩,⟨(R Z2756 u56 56),Z6937,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3810,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1390 92),(R Z5101 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6200,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2947,Z7086,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3208,Z7438,(R u65 Z63 65)⟩,⟨Z934,(R Z4182 u78 78),Z934,Z934⟩,⟨(R u32 Z1575 32),Z5257,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2331 45),Z6630,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z261,Z3447,Z7563,Z261⟩,⟨(R u88 Z1133 88),(R Z4761 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u107 Z1828 107),Z5541,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6817,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3639,Z7787,Z386⟩,⟨Z1293,Z5003,Z1293,Z1293⟩,⟨Z1993,Z5954,Z1993,Z1993⟩,⟨Z2780,Z6962,Z2780,Z2780⟩⟩,⟨⟨(R u45 Z628 45),Z3848,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1467,(R Z5121 u78 78),Z1467,Z1467⟩,⟨Z2203,Z6318,Z2203,Z2203⟩,⟨(R Z2994 u124 124),Z7151,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3255,Z7469,(R u65 Z116 65)⟩,⟨(R Z986 u84 84),(R Z4350 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1610,(R Z5333 u84 84),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6700,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3505,Z7611,(R Z295 u78 78)⟩,⟨Z1165,(R Z4808 u112 112),Z1165,Z1165⟩,⟨Z1870,(R Z5603 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3696,Z7811,(R u65 Z449 65)⟩,⟨Z1327,(R Z5064 u78 78),Z1327,Z1327⟩,⟨Z2043,Z6026,Z2043,Z2043⟩,⟨(R u120 Z2820 120),Z7004,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3879,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1499,(R Z5141 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2229 107),Z6384,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3073,Z7200,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3145 109),Z7264,(R u1 Z18 1)⟩,⟨(R u16 Z792 16),(R Z4122 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 Z1523 32),(R (R Z5173 u78 78) u112 112),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u107 Z2270 107),Z6504,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z166,(R (R (R Z3313 u96 96) u112 112) u124 124),Z7495,Z166⟩,⟨Z1082,(R Z4632 u112 112),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),Z6753,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3566,Z7703,Z334⟩,⟨Z1187,(R Z4897 u112 112),Z1187,Z1187⟩,⟨(R u109 Z1930 109),(R (R Z5744 u112 112) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6896,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,Z3764,Z7844,Z509⟩,⟨Z1351,(R (R Z5087 u78 78) u84 84),Z1351,Z1351⟩,⟨Z2076,Z6100,Z2076,Z2076⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7032,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3191,Z7408,Z35⟩,⟨Z901,(R Z4157 u78 78),Z901,Z901⟩,⟨Z1550,(R Z5217 u112 112),Z1550,Z1550⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3372,Z7546,(R u1 Z200 1)⟩,⟨Z1114,Z4734,Z1114,Z1114⟩,⟨Z1775,(R Z5496 u124 124),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6793,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3613,Z7775,(R u16 Z355 16)⟩,⟨Z1267,Z4922,Z1267,Z1267⟩,⟨Z1980,(R Z5838 u112 112),Z1980,Z1980⟩,⟨(R Z2760 u56 56),Z6942,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1394 92),(R Z5106 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6218,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,Z7102,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3220,Z7443,(R u65 Z67 65)⟩,⟨Z954,(R Z4233 u112 112),Z954,Z954⟩,⟨(R u32 Z1579 32),(R Z5280 u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2335 45),Z6650,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z268,Z3456,Z7587,Z268⟩,⟨(R u88 Z1137 88),(R Z4766 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R Z5561 u112 112),Z1847,Z1847⟩,⟨Z2575,Z6835,Z2575,Z2575⟩⟩,⟨⟨(R u88 Z395 88),Z3654,Z7792,(R u88 Z395 88)⟩,⟨Z1305,(R Z5024 u112 112),Z1305,Z1305⟩,⟨Z1999,Z5976,Z1999,Z1999⟩,⟨Z2805,Z6966,Z2805,Z2805⟩⟩,⟨⟨(R u109 Z659 109),Z3860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1473,(R Z5126 u78 78),Z1473,Z1473⟩,⟨(R u43 Z2212 43),Z6328,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2998 u124 124),Z7163,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3261,Z7475,(R u65 Z126 65)⟩,⟨Z999,(R Z4404 u112 112),Z999,Z999⟩,⟨Z1614,(R Z5341 u84 84),Z1614,Z1614⟩,⟨(R u16 Z2450 16),Z6712,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3517,Z7618,(R Z299 u78 78)⟩,⟨(R Z1169 u24 24),Z4831,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1876,(R (R Z5644 u112 112) u124 124),Z1876,Z1876⟩,⟨Z2637,Z6868,Z2637,Z2637⟩⟩,⟨⟨Z478,Z3712,Z7819,Z478⟩,⟨(R Z1333 u28 28),(R (R Z5068 u78 78) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2048,Z6044,Z2048,Z2048⟩,⟨Z2828,Z7008,Z2828,Z2828⟩⟩,⟨⟨(R Z772 u80 80),Z3883,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1504,(R Z5146 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z6406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3077 u28 28),Z7209,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,Z7280,(R u65 Z22 65)⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z4130 u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1528,(R (R Z5178 u78 78) u112 112),Z1528,Z1528⟩,⟨(R u45 Z2300 45),Z6526,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3321,Z7500,Z176⟩,⟨Z1091,(R Z4676 u112 112),Z1091,Z1091⟩,⟨Z1731,(R Z5440 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6762,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z341,Z3574,Z7714,Z341⟩,⟨Z1192,(R Z4906 u78 78),Z1192,Z1192⟩,⟨Z1953,(R Z5791 u112 112),Z1953,Z1953⟩,⟨(R u113 Z2720 113),Z6904,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3771,Z7851,(R u43 Z522 43)⟩,⟨Z1371,(R Z5091 u78 78),Z1371,Z1371⟩,⟨Z2082,Z6134,Z2082,Z2082⟩,⟨(R u113 Z2921 113),Z7052,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3199,Z7415,(R u1 Z39 1)⟩,⟨Z907,(R Z4166 u78 78),Z907,Z907⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5230 u112 112),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),Z6600,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3380,Z7553,(R u65 Z226 65)⟩,⟨(R u88 Z1123 88),(R (R Z4752 u78 78) u84 84),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1781,(R Z5506 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6802,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3617,Z7779,(R u16 Z362 16)⟩,⟨Z1279,(R Z4932 u112 112),Z1279,Z1279⟩,⟨Z1985,(R Z5850 u124 124),Z1985,Z1985⟩,⟨Z2769,Z6950,Z2769,Z2769⟩⟩,⟨⟨(R u92 Z594 92),Z3821,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1412,(R (R Z5110 u78 78) u112 112),Z1412,Z1412⟩,⟨Z2177,Z6232,Z2177,Z2177⟩,⟨Z2968,Z7124,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3236,Z7456,(R u65 Z71 65)⟩,⟨Z960,(R Z4244 u124 124),Z960,Z960⟩,⟨Z1583,(R Z5300 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2339 45),Z6670,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z272,Z3489,Z7600,Z272⟩,⟨Z1146,(R Z4785 u84 84),Z1146,Z1146⟩,⟨Z1856,(R Z5579 u112 112),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,Z7797,(R u1 Z414 1)⟩,⟨Z1313,(R Z5049 u112 112),Z1313,Z1313⟩,⟨Z2017,Z6000,Z2017,Z2017⟩,⟨(R Z2810 u56 56),Z6970,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z665 u78 78),Z3864,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1489,(R Z5131 u78 78),Z1489,Z1489⟩,⟨(R u43 Z2221 43),Z6336,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),Z7171,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z139,Z3265,Z7479,Z139⟩,⟨Z1042,Z4416,Z1042,Z1042⟩,⟨Z1618,(R Z5383 u84 84),Z1618,Z1618⟩,⟨(R u49 Z2490 49),Z6724,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z310,Z3524,Z7623,Z310⟩,⟨(R u88 Z1175 88),(R Z4844 u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1881,(R Z5658 u112 112),Z1881,Z1881⟩,⟨(R Z2651 u56 56),Z6872,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z484,Z3719,Z7828,Z484⟩,⟨(R u92 Z1337 92),(R (R Z5073 u78 78) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2053,Z6058,Z2053,Z2053⟩,⟨(R u120 Z2868 120),Z7016,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z776,Z3888,Z776,Z776⟩,⟨Z1509,(R Z5159 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z6418,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3111 45),Z7221,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3176,Z7288,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4138 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1532 32),(R (R (R Z5184 u78 78) u112 112) u124 124),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2311 45),Z6574,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3326,Z7532,(R Z188 u84 84)⟩,⟨Z1100,(R (R Z4700 u112 112) u124 124),Z1100,Z1100⟩,⟨Z1755,Z5473,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6784,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z347,Z3591,Z7723,Z347⟩,⟨(R u88 Z1230 88),(R Z4910 u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1962,(R (R Z5808 u112 112) u124 124),Z1962,Z1962⟩,⟨Z2734,Z6916,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z3795,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1385 u28 28),(R Z5096 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u120 Z2091 120),Z6174,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2934 113),Z7077,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3204,Z7420,(R u1 Z43 1)⟩,⟨(R Z930 u84 84),(R (R Z4171 u78 78) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5244 u124 124),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2327 109),Z6616,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3412,Z7558,(R u65 Z237 65)⟩,⟨Z1127,(R Z4756 u78 78),Z1127,Z1127⟩,⟨(R u107 Z1815 107),(R Z5527 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6811,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3632,Z7783,(R u16 Z371 16)⟩,⟨Z1284,(R Z4941 u84 84),Z1284,Z1284⟩,⟨Z1989,(R (R Z5866 u112 112) u124 124),Z1989,Z1989⟩,⟨(R u120 Z2775 120),Z6956,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u92 Z607 92),Z3830,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R Z5116 u78 78),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨Z2989,Z7140,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3242,Z7460,(R u1 Z91 1)⟩,⟨Z982,(R (R Z4296 u84 84) u112 112),Z982,Z982⟩,⟨Z1589,(R Z5306 u112 112),Z1589,Z1589⟩,⟨(R (R Z2381 u78 78) u112 112),Z6688,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z286,Z3496,Z7604,Z286⟩,⟨Z1161,(R Z4792 u84 84),Z1161,Z1161⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6854,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3689,Z7804,(R u65 Z434 65)⟩,⟨Z1317,(R Z5059 u78 78),Z1317,Z1317⟩,⟨Z2022,Z6010,Z2022,Z2022⟩,⟨(R u120 Z2816 120),Z6991,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z687 16),Z3874,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1495,(R Z5136 u78 78),Z1495,Z1495⟩,⟨(R u43 Z2225 43),Z6348,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),Z7193,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z158,(R u32 Z3271 32),Z7483,Z158⟩,⟨Z1063,Z4518,Z1063,Z1063⟩,⟨(R Z1622 u96 96),(R (R Z5398 u84 84) u112 112),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2499 49),Z6730,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z323,Z3540,Z7629,Z323⟩,⟨(R u88 Z1179 88),Z4868,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1886,(R Z5688 u112 112),Z1886,Z1886⟩,⟨(R u120 Z2666 120),Z6877,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z495,Z3739,Z7833,Z495⟩,⟨Z1342,(R (R Z5077 u78 78) u84 84),Z1342,Z1342⟩,⟨Z2060,Z6072,Z2060,Z2060⟩,⟨(R u120 Z2874 120),Z7023,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z3986 u84 84),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1515,(R Z5164 u78 78),Z1515,Z1515⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u45 Z3121 45),Z7242,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3139 109),Z7260,(R u1 Z7 1)⟩,⟨(R u32 (R u16 Z789 16) 32),(R Z4050 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1520 32),(R Z5170 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u43 Z2248 43),Z6446,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z163,(R u32 Z3283 32),Z7490,Z163⟩,⟨Z1070,Z4589,Z1070,Z1070⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (R Z5416 u84 84) u124 124),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2508 113),Z6745,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z330,Z3560,Z7700,Z330⟩,⟨(R u88 Z1184 88),(R Z4891 u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1918 109),(R Z5733 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z6886,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3761,Z7841,(R Z506 u78 78)⟩,⟨(R u92 Z1348 92),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2073 u56 56),Z6088,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7029,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3185,Z7402,(R u65 Z31 65)⟩,⟨Z883,(R Z4148 u78 78),Z883,Z883⟩,⟨Z1538,(R Z5192 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3353,Z7537,Z194⟩,⟨Z1105,(R Z4724 u124 124),Z1105,Z1105⟩,⟨Z1771,(R Z5483 u112 112),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6790,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z352,Z3601,Z7771,Z352⟩,⟨Z1254,(R (R Z4918 u78 78) u124 124),Z1254,Z1254⟩,⟨Z1975,(R (R Z5829 u112 112) u124 124),Z1975,Z1975⟩,⟨(R Z2757 u56 56),Z6938,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3811,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1391 92),(R Z5102 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6204,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,Z7091,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3209,Z7439,(R u65 Z64 65)⟩,⟨Z936,(R Z4184 u78 78),Z936,Z936⟩,⟨(R u32 Z1576 32),(R Z5263 u112 112),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2332 45),Z6634,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z262,Z3451,Z7565,Z262⟩,⟨(R u88 Z1134 88),(R Z4762 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u107 Z1830 107),Z5552,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3641,Z7788,(R u88 Z389 88)⟩,⟨Z1301,(R Z5007 u112 112),Z1301,Z1301⟩,⟨Z1994,Z5956,Z1994,Z1994⟩,⟨Z2785,Z6963,Z2785,Z2785⟩⟩,⟨⟨(R u45 Z634 45),Z3854,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,(R (R Z5122 u78 78) u112 112),Z1468,Z1468⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨(R Z2995 u124 124),Z7157,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3258,Z7470,(R u65 Z117 65)⟩,⟨Z988,(R Z4352 u112 112),Z988,Z988⟩,⟨Z1611,(R (R Z5335 u84 84) u112 112),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6706,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z296,Z3506,Z7612,Z296⟩,⟨Z1166,Z4814,Z1166,Z1166⟩,⟨Z1873,(R Z5605 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3707,Z7814,Z455⟩,⟨(R Z1328 u28 28),(R Z5065 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2044,Z6028,Z2044,Z2044⟩,⟨(R u120 Z2821 120),Z7005,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z750,Z3880,Z750,Z750⟩,⟨Z1500,(R Z5142 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2230 107),Z6386,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3074 u28 28),Z7201,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3147 109),Z7271,(R u65 Z19 65)⟩,⟨(R u32 (R u16 Z793 16) 32),(R Z4124 u78 78),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1525,(R (R Z5175 u78 78) u124 124),Z1525,Z1525⟩,⟨(R u107 Z2272 107),Z6506,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z167,Z3317,Z7496,Z167⟩,⟨Z1083,(R Z4654 u112 112),Z1083,Z1083⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5430,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6755,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3569,Z7704,Z335⟩,⟨Z1189,(R Z4901 u124 124),Z1189,Z1189⟩,⟨(R u109 Z1931 109),(R Z5745 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z6897,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3765,Z7845,(R Z510 u78 78)⟩,⟨Z1353,(R Z5088 u78 78),Z1353,Z1353⟩,⟨(R u120 Z2078 120),Z6110,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2887 120),Z7033,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3193,Z7410,(R u1 Z36 1)⟩,⟨Z904,(R Z4160 u78 78),Z904,Z904⟩,⟨Z1552,Z5223,Z1552,Z1552⟩,⟨(R u109 Z2320 109),Z6597,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3373,Z7548,(R u1 Z206 1)⟩,⟨Z1115,Z4740,Z1115,Z1115⟩,⟨Z1778,(R (R Z5500 u112 112) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z6795,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3614,Z7776,Z357⟩,⟨Z1275,Z4923,Z1275,Z1275⟩,⟨Z1981,(R (R Z5844 u112 112) u124 124),Z1981,Z1981⟩,⟨(R u120 Z2762 120),Z6943,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,⟨(R u92 Z1395 92),(R Z5107 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2155,Z6220,Z2155,Z2155⟩,⟨Z2962,Z7103,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3232,Z7453,(R u65 Z68 65)⟩,⟨Z957,(R Z4234 u112 112),Z957,Z957⟩,⟨(R u32 Z1580 32),(R Z5287 u112 112),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z269,Z3460,Z7597,Z269⟩,⟨Z1138,(R Z4767 u78 78),Z1138,Z1138⟩,⟨Z1849,(R Z5567 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6837,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3656,Z7793,(R u88 Z398 88)⟩,⟨Z1306,(R Z5031 u112 112),Z1306,Z1306⟩,⟨Z2006,Z5978,Z2006,Z2006⟩,⟨Z2807,Z6967,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z660 109),Z3861,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R Z5127 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2213 43),Z6330,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z7164,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3262,Z7476,(R u65 Z127 65)⟩,⟨Z1005,(R Z4410 u124 124),Z1005,Z1005⟩,⟨Z1615,(R Z5364 u84 84),Z1615,Z1615⟩,⟨(R u16 Z2453 16),Z6716,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z300,Z3519,Z7619,Z300⟩,⟨(R Z1170 u24 24),(R Z4833 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1877,(R Z5645 u112 112),Z1877,Z1877⟩,⟨Z2648,Z6869,Z2648,Z2648⟩⟩,⟨⟨Z480,Z3713,Z7822,Z480⟩,⟨(R u92 Z1334 92),(R (R Z5070 u78 78) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2049,Z6046,Z2049,Z2049⟩,⟨Z2831,Z7011,Z2831,Z2831⟩⟩,⟨⟨(R Z773 u80 80),Z3884,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1505,(R Z5147 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2235 107),Z6414,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3078 u28 28),Z7211,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3169,Z7281,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4132 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1529,(R (R Z5180 u78 78) u124 124),Z1529,Z1529⟩,⟨(R u45 Z2301 45),Z6530,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3322,Z7517,Z178⟩,⟨Z1093,(R (R Z4697 u112 112) u124 124),Z1093,Z1093⟩,⟨Z1742,Z5441,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6763,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3575,Z7719,Z343⟩,⟨Z1193,(R Z4907 u78 78),Z1193,Z1193⟩,⟨Z1955,Z5794,Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z6908,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3773,Z7852,(R u43 Z528 43)⟩,⟨(R Z1381 u28 28),(R Z5093 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u120 Z2085 120),Z6156,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u113 Z2924 113),Z7068,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3200,Z7417,(R u1 Z40 1)⟩,⟨Z908,(R Z4168 u78 78),Z908,Z908⟩,⟨(R (R Z1568 u78 78) u96 96),Z5234,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),Z6604,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3388,Z7555,(R u65 Z227 65)⟩,⟨(R u88 Z1124 88),(R Z4753 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1782,Z5515,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6803,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3618,Z7780,(R u16 Z364 16)⟩,⟨Z1280,(R Z4934 u124 124),Z1280,Z1280⟩,⟨Z1986,(R Z5851 u124 124),Z1986,Z1986⟩,⟨(R u120 Z2771 120),Z6953,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u92 Z599 92),Z3823,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1442 92),(R (R Z5112 u78 78) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨Z2971,Z7127,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z87,Z3237,Z7457,Z87⟩,⟨Z962,(R Z4258 u84 84),Z962,Z962⟩,⟨Z1584,Z5301,Z1584,Z1584⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z273,Z3491,Z7601,Z273⟩,⟨Z1148,(R Z4788 u84 84),Z1148,Z1148⟩,⟨Z1858,(R Z5580 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3683,Z7798,(R u1 Z417 1)⟩,⟨Z1314,(R Z5050 u112 112),Z1314,Z1314⟩,⟨Z2018,Z6002,Z2018,Z2018⟩,⟨(R Z2811 u56 56),Z6986,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u16 Z682 16),Z3866,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1490,(R Z5132 u78 78),Z1490,Z1490⟩,⟨(R u43 Z2222 43),Z6342,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),Z7188,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3267,Z7480,Z141⟩,⟨Z1044,(R Z4450 u112 112),Z1044,Z1044⟩,⟨(R Z1619 u96 96),(R Z5384 u84 84),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2491 49),Z6725,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z315,Z3525,Z7626,Z315⟩,⟨(R u88 Z1176 88),Z4850,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1882,(R Z5660 u124 124),Z1882,Z1882⟩,⟨(R Z2653 u56 56),Z6873,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z485,Z3722,Z7829,Z485⟩,⟨Z1338,(R (R Z5074 u78 78) u84 84),Z1338,Z1338⟩,⟨Z2054,Z6066,Z2054,Z2054⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7017,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u16 Z778 16),(R Z3978 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1510,(R (R Z5160 u78 78) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z6420,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3113 45),Z7224,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3180,Z7289,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4140 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1533 32),(R (R Z5185 u78 78) u112 112),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2312 45),Z6576,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3328,Z7533,(R Z190 u84 84)⟩,⟨Z1101,(R Z4703 u112 112),Z1101,Z1101⟩,⟨Z1756,Z5474,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6786,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z348,Z3593,Z7728,Z348⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4912 u78 78),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1964,(R Z5809 u112 112),Z1964,Z1964⟩,⟨Z2743,Z6932,Z2743,Z2743⟩⟩,⟨⟨(R u107 Z545 107),Z3797,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1387 92),(R (R Z5097 u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u120 Z2094 120),Z6176,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2937 113),Z7078,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3205,Z7421,(R u1 Z44 1)⟩,⟨(R Z931 u84 84),(R (R Z4172 u78 78) u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1572,Z5245,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6624,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3415,Z7560,(R u65 Z239 65)⟩,⟨Z1128,(R Z4757 u78 78),Z1128,Z1128⟩,⟨(R u107 Z1818 107),(R Z5529 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3633,Z7784,Z380⟩,⟨Z1286,(R Z4961 u112 112),Z1286,Z1286⟩,⟨Z1990,(R (R Z5867 u112 112) u124 124),Z1990,Z1990⟩,⟨(R u120 Z2776 120),Z6957,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u92 Z611 92),Z3842,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R Z5118 u78 78),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨Z2199,Z6308,Z2199,Z2199⟩,⟨Z2990,Z7141,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3244,Z7464,(R u1 Z100 1)⟩,⟨(R Z983 u84 84),(R (R Z4302 u84 84) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1590,(R Z5310 u124 124),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6694,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z289,Z3498,Z7606,Z289⟩,⟨Z1162,(R (R Z4794 u84 84) u112 112),Z1162,Z1162⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z6855,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3690,Z7805,(R u65 Z437 65)⟩,⟨Z1324,(R Z5060 u78 78),Z1324,Z1324⟩,⟨Z2026,Z6012,Z2026,Z2026⟩,⟨(R u120 Z2817 120),Z7001,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z688,Z3875,Z688,Z688⟩,⟨Z1496,(R Z5137 u78 78),Z1496,Z1496⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),Z7196,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z3274 32),Z7484,Z159⟩,⟨Z1064,Z4522,Z1064,Z1064⟩,⟨(R Z1623 u96 96),(R (R (R Z5409 u84 84) u112 112) u124 124),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2502 49),Z6734,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z324,Z3542,Z7631,Z324⟩,⟨(R u88 Z1180 88),(R Z4878 u112 112),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1887,(R (R Z5699 u112 112) u124 124),Z1887,Z1887⟩,⟨(R (R Z2678 u84 84) u124 124),Z6879,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z499,Z3756,Z7836,Z499⟩,⟨(R u92 Z1344 92),(R (R Z5079 u78 78) u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2062,Z6074,Z2062,Z2062⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7024,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4029 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1516,(R Z5165 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2243 43),Z6434,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3124 45),Z7244,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),Z7261,(R u1 Z8 1)⟩,⟨(R u16 Z790 16),(R Z4052 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 Z1521 32),(R Z5171 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u43 Z2249 43),Z6448,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z164,(R Z3285 u56 56),Z7492,Z164⟩,⟨Z1076,(R Z4604 u112 112),Z1076,Z1076⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(R Z5417 u84 84),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u113 Z2509 113),Z6747,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,Z3563,Z7701,Z331⟩,⟨Z1185,(R (R Z4895 u112 112) u124 124),Z1185,Z1185⟩,⟨(R u109 Z1924 109),(R Z5738 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6892,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3762,Z7842,(R Z507 u78 78)⟩,⟨(R u92 Z1349 92),(R (R (R Z5085 u78 78) u84 84) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2074 u56 56),Z6094,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7030,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3188,Z7405,(R u65 Z32 65)⟩,⟨Z894,(R Z4154 u78 78),Z894,Z894⟩,⟨Z1539,(R Z5199 u84 84),Z1539,Z1539⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3357,Z7538,(R u1 Z195 1)⟩,⟨Z1112,(R Z4728 u124 124),Z1112,Z1112⟩,⟨Z1772,(R Z5489 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6791,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3602,Z7772,Z353⟩,⟨Z1255,(R Z4919 u78 78),Z1255,Z1255⟩,⟨Z1976,(R Z5831 u112 112),Z1976,Z1976⟩,⟨(R Z2758 u56 56),Z6940,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3813,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1392 92),(R Z5103 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6206,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,Z7094,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3210,Z7440,(R u65 Z65 65)⟩,⟨Z941,(R Z4186 u78 78),Z941,Z941⟩,⟨(R u32 Z1577 32),Z5267,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2333 45),Z6638,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z263,Z3452,Z7579,Z263⟩,⟨(R u88 Z1135 88),(R (R Z4763 u78 78) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1833,(R Z5554 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3652,Z7790,(R u88 Z391 88)⟩,⟨Z1302,Z5021,Z1302,Z1302⟩,⟨Z1995,Z5970,Z1995,Z1995⟩,⟨Z2787,Z6964,Z2787,Z2787⟩⟩,⟨⟨Z639,Z3858,Z639,Z639⟩,⟨Z1471,(R (R Z5124 u78 78) u124 124),Z1471,Z1471⟩,⟨Z2205,Z6322,Z2205,Z2205⟩,⟨(R Z2996 u124 124),Z7159,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3259,Z7473,(R u65 Z118 65)⟩,⟨Z992,Z4379,Z992,Z992⟩,⟨Z1612,(R Z5338 u84 84),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6708,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3510,Z7613,(R Z297 u78 78)⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨Z1874,Z5606,Z1874,Z1874⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3708,Z7816,Z459⟩,⟨(R Z1329 u28 28),(R Z5066 u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2046,Z6034,Z2046,Z2046⟩,⟨(R u120 Z2822 120),Z7006,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z761,Z3881,Z761,Z761⟩,⟨Z1501,(R (R Z5143 u78 78) u112 112),Z1501,Z1501⟩,⟨(R u107 Z2232 107),Z6398,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3075 u28 28),Z7202,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3150 109),Z7274,(R u65 Z20 65)⟩,⟨(R u32 (R u16 Z794 16) 32),(R (R Z4126 u78 78) u84 84),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1526,(R Z5176 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2277 107),Z6518,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z172,Z3318,Z7497,Z172⟩,⟨Z1089,(R Z4656 u112 112),Z1089,Z1089⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5437,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3570,Z7708,Z336⟩,⟨Z1190,(R Z4904 u78 78),Z1190,Z1190⟩,⟨Z1939,(R Z5746 u112 112),Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z6900,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3767,Z7847,(R Z511 u78 78)⟩,⟨Z1358,(R Z5089 u78 78),Z1358,Z1358⟩,⟨Z2079,Z6112,Z2079,Z2079⟩,⟨Z2893,Z7035,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3195,Z7412,(R u1 Z37 1)⟩,⟨Z905,(R Z4162 u78 78),Z905,Z905⟩,⟨Z1554,Z5224,Z1554,Z1554⟩,⟨(R u109 Z2321 109),Z6598,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3375,Z7551,(R u65 Z221 65)⟩,⟨(R Z1121 u24 24),(R Z4746 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1779,(R Z5501 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3615,Z7777,(R u16 Z358 16)⟩,⟨Z1276,Z4926,Z1276,Z1276⟩,⟨Z1982,(R Z5845 u112 112),Z1982,Z1982⟩,⟨(R u120 Z2763 120),Z6944,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3818,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1397,(R Z5108 u78 78),Z1397,Z1397⟩,⟨Z2175,Z6226,Z2175,Z2175⟩,⟨Z2965,Z7106,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3234,Z7454,(R u65 Z69 65)⟩,⟨Z958,(R Z4235 u112 112),Z958,Z958⟩,⟨(R u32 Z1581 32),(R Z5293 u112 112),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 Z2337 45),Z6658,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z270,Z3465,Z7598,Z270⟩,⟨Z1140,Z4771,Z1140,Z1140⟩,⟨Z1850,(R Z5572 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3672,Z7795,(R Z401 u80 80)⟩,⟨Z1307,(R Z5037 u112 112),Z1307,Z1307⟩,⟨Z2009,Z5994,Z2009,Z2009⟩,⟨(R Z2808 u56 56),Z6968,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),Z3862,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1487,(R Z5129 u78 78),Z1487,Z1487⟩,⟨(R u43 Z2214 43),Z6332,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),Z7166,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,Z7477,(R u65 Z128 65)⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z4412 u124 124),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1616,(R (R Z5368 u84 84) u112 112),Z1616,Z1616⟩,⟨(R u16 Z2455 16),Z6718,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z303,Z3521,Z7620,Z303⟩,⟨(R Z1172 u24 24),(R Z4835 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1878,(R Z5646 u112 112),Z1878,Z1878⟩,⟨(R Z2649 u56 56),Z6870,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z481,Z3715,Z7823,Z481⟩,⟨(R u92 Z1335 92),(R Z5071 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨Z2833,Z7012,Z2833,Z2833⟩⟩,⟨⟨(R Z774 u80 80),Z3885,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1506,(R Z5157 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6415,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,Z7214,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3171,Z7282,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4134 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1530 32),(R Z5181 u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u45 Z2307 45),Z6532,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z182,Z3324,Z7518,Z182⟩,⟨Z1094,(R (R Z4698 u112 112) u124 124),Z1094,Z1094⟩,⟨Z1749,(R Z5449 u112 112),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6780,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,Z3578,Z7721,Z344⟩,⟨Z1194,(R Z4908 u78 78),Z1194,Z1194⟩,⟨Z1956,Z5795,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6912,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3793,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1382 u28 28),(R Z5094 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u120 Z2087 120),Z6166,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2928 113),Z7069,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3202,Z7418,(R u1 Z41 1)⟩,⟨Z926,(R (R Z4169 u78 78) u112 112),Z926,Z926⟩,⟨(R (R Z1569 u78 78) u96 96),Z5241,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3390,Z7556,(R u65 Z232 65)⟩,⟨(R u88 Z1125 88),(R Z4754 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1784,(R Z5516 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6805,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3619,Z7781,Z366⟩,⟨Z1281,Z4935,Z1281,Z1281⟩,⟨Z1987,(R (R Z5854 u112 112) u124 124),Z1987,Z1987⟩,⟨(R u120 Z2772 120),Z6954,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u92 Z605 92),Z3824,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5113 u78 78),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨Z2195,Z6298,Z2195,Z2195⟩,⟨Z2978,Z7137,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z88,Z3239,Z7458,Z88⟩,⟨Z979,(R Z4262 u84 84),Z979,Z979⟩,⟨Z1585,(R (R Z5304 u112 112) u124 124),Z1585,Z1585⟩,⟨(R u109 Z2361 109),Z6676,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z277,Z3493,Z7602,Z277⟩,⟨Z1159,(R Z4790 u84 84),Z1159,Z1159⟩,⟨Z1859,(R Z5584 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6852,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3684,Z7802,(R u1 Z420 1)⟩,⟨Z1315,(R (R Z5057 u78 78) u84 84),Z1315,Z1315⟩,⟨Z2020,Z6006,Z2020,Z2020⟩,⟨(R Z2812 u56 56),Z6987,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z683 16),Z3868,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1493,(R (R Z5133 u78 78) u112 112),Z1493,Z1493⟩,⟨(R u43 Z2223 43),Z6344,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z7189,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z147,(R u32 Z3268 32),Z7481,Z147⟩,⟨Z1056,(R Z4496 u112 112),Z1056,Z1056⟩,⟨(R Z1620 u96 96),(R (R Z5385 u84 84) u112 112),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2492 49),Z6726,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3531,Z7627,Z320⟩,⟨(R u88 Z1177 88),(R Z4854 u112 112),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1884,Z5662,Z1884,Z1884⟩,⟨(R Z2654 u56 56),Z6874,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z488,Z3733,Z7831,Z488⟩,⟨Z1340,(R (R Z5075 u78 78) u84 84),Z1340,Z1340⟩,⟨Z2056,Z6068,Z2056,Z2056⟩,⟨(R u120 Z2871 120),Z7021,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z3979 u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1513,(R (R Z5162 u78 78) u124 124),Z1513,Z1513⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),Z7226,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3181,Z7291,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4142 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1534 32),(R (R Z5186 u78 78) u112 112),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3337,Z7534,(R Z191 u84 84)⟩,⟨Z1102,(R Z4704 u112 112),Z1102,Z1102⟩,⟨Z1768,(R Z5476 u112 112),Z1768,Z1768⟩,⟨Z2522,Z6787,Z2522,Z2522⟩⟩,⟨⟨Z349,Z3594,Z7729,Z349⟩,⟨(R u120 (R u88 Z1237 88) 120),(R Z4913 u78 78),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1965,(R Z5810 u112 112),Z1965,Z1965⟩,⟨Z2754,Z6933,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),Z3799,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1388 92),(R (R Z5099 u78 78) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2097 u112 112),Z6182,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2942,Z7079,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3206,Z7422,(R u1 Z45 1)⟩,⟨(R Z932 u84 84),(R (R Z4178 u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 Z1573 32),Z5247,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,Z6626,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3417,Z7561,Z244⟩,⟨Z1131,(R Z4759 u78 78),Z1131,Z1131⟩,⟨(R u107 Z1819 107),(R Z5537 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3635,Z7785,(R u88 Z382 88)⟩,⟨Z1287,Z4967,Z1287,Z1287⟩,⟨Z1991,(R Z5868 u112 112),Z1991,Z1991⟩,⟨Z2777,Z6958,Z2777,Z2777⟩⟩,⟨⟨(R Z613 u80 80),Z3843,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R Z5119 u78 78),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨Z2201,Z6314,Z2201,Z2201⟩,⟨Z2991,Z7142,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3246,Z7467,(R u1 Z104 1)⟩,⟨(R Z984 u84 84),(R (R Z4304 u84 84) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1592,(R (R Z5322 u84 84) u112 112),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6696,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z292,Z3500,Z7607,Z292⟩,⟨Z1163,(R Z4797 u84 84),Z1163,Z1163⟩,⟨Z1866,(R Z5593 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6856,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,Z7806,(R u65 Z440 65)⟩,⟨Z1325,(R Z5061 u78 78),Z1325,Z1325⟩,⟨Z2035,Z6014,Z2035,Z2035⟩,⟨(R u120 Z2818 120),Z7002,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z696,Z3876,Z696,Z696⟩,⟨Z1497,(R Z5139 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2227 107),Z6368,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u124 124),Z7197,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z160,Z3276,Z7485,Z160⟩,⟨Z1065,(R Z4534 u112 112),Z1065,Z1065⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R Z5410 u84 84) u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2505 49),Z6739,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z325,Z3553,Z7632,Z325⟩,⟨(R u88 Z1181 88),Z4882,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1888,(R Z5700 u112 112),Z1888,Z1888⟩,⟨Z2681,Z6880,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3758,Z7837,Z500⟩,⟨(R u92 Z1345 92),(R (R Z5080 u78 78) u84 84),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2064,Z6078,Z2064,Z2064⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7026,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4030 u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1517,(R Z5166 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2244 43),Z6436,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3125 45),Z7246,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39820 ok39820)
