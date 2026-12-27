import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23279 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 94569274638376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 8781695104366632828964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 131405666967751) (lf 208915800211572)) (node (node (lf 13624270987) (lf 139652204838996) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766673) (lf 1153049056546455608) (lf 106114751766673) (lf 106114751766673)) (lf 1777877) (lf 3408201)) (node (node (lf 12013707411) (lf 7600959378354602573878) (lf 12013707411) (lf 12013707411)) (lf 66524816023593) (lf 16577798375) (lf 1144021517400522768)) (node (node (lf 4362330137) (lf 1062947377989959692) (lf 4362330137) (lf 4362330137)) (lf 9371810785588751548574) (lf 1657395038999347248) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 1062946280491581482) (lf 11611185293) (lf 11611185293)) (lf 663625) (lf 1153061709118554302)) (node (node (lf 43433863553039) (lf 6862972514117985091624) (lf 43433863553039) (lf 43433863553039)) (node (lf 8929061900174174208146) (lf 1099008064604766276) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1810635) (lf 3473749)) (node (node (lf 1237015) (lf 15839420472) (lf 1237015) (lf 1237015)) (lf 12550840493) (lf 136904835899561) (lf 13087637548)) (node (node (lf 8412526040113556504708) (lf 7010564466812788293646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630403) (lf 136905641320629) (lf 6715389541134645952528))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 7231979457584931782704) (lf 131403384971431) (lf 131403384971431)) (lf 64327135043605) (lf 17249067201)) (node (node (lf 96217938911367) (lf 7600959370658021179432) (lf 96217938911367) (lf 96217938911367)) (lf 134702322573461) (lf 17181671640) (lf 3408241)) (node (node (lf 3825410069) (lf 8781388844198808289288) (lf 3825410069) (lf 3825410069)) (lf 69823350956063) (lf 16846250155) (lf 13826023502)) (node (node (lf 31338833174565) (lf 801722101290909716) (lf 31338833174565) (lf 31338833174565)) (lf 8486430125394151096454) (lf 16712130743) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 116560715481146) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719377) (lf 9445804919216218685488) (lf 3288719377) (lf 3288719377)) (lf 1777863) (lf 3277107)) (node (node (lf 3288473613) (lf 7822347324439237607470) (lf 3288473613) (lf 3288473613)) (lf 9076653868811560468630) (lf 1990851) (lf 3473789)) (node (node (lf 10671579275) (lf 1153051256106778632) (lf 10671579275) (lf 10671579275)) (lf 140200686117047) (lf 140203773485231) (lf 1144021519950659638)) (node (node (lf 57728185999369) (lf 1062942981553995812) (lf 57728185999369) (lf 57728185999369)) (lf 7969930299079227113608) (lf 9445854497302812360920) (lf 7600959361861928157208)))) (node (node (node (node (lf 1335429) (lf 102265856147496) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 8560081975002093977638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 131405532684431) (lf 25502417012)) (node (node (lf 1155085) (lf 6862945487022662680606) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 1099009158747635768) (lf 864788446778294416) (lf 864788446778294416)) (lf 1777865) (lf 3375437)) (node (node (lf 99516071190675) (lf 9371846814931498893376) (lf 99516071190675) (lf 99516071190675)) (lf 11585104751532957909018) (lf 16040911015) (lf 13087473688)) (node (node (lf 319523) (lf 1062957273594757132) (lf 319523) (lf 319523)) (lf 4362592313) (lf 1657395038596497456) (lf 94567664025616))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 1062953977073090602) (lf 26941189349415) (lf 26941189349415)) (lf 14027448521) (lf 8658083961)) (node (node (lf 87420906365067) (lf 9371729708147047514152) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579221) (lf 9445777915210640457808) (lf 31339638579221) (lf 31339638579221)) (lf 1728667) (lf 3424599)) (node (node (lf 10268893331) (lf 129756533751888) (lf 10268893331) (lf 10268893331)) (lf 12483723436) (lf 1117020816129425576) (lf 13087703092)) (node (node (lf 96218610196615) (lf 1044913185855307790) (lf 96218610196615) (lf 96218610196615)) (lf 6778593349) (lf 1117027414004498644) (lf 9371810759746200797200))) (node (node (node (lf 40133852274697) (lf 136351522422836) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 9002866888664269963312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003002018649834406084) (lf 3285391)) (node (node (lf 6420178585566483398790) (lf 9372062974519473537064) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 134702322458773) (lf 1892581) (lf 3506545)) (node (node (lf 84628054252196339615170568) (lf 792708304966385672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638576082975) (lf 130307833233580) (lf 16644595832)) (node (node (lf 57727649128487) (lf 1153002877057695764) (lf 57727649128487) (lf 57727649128487)) (lf 99135754527527676485877768) (lf 17114783927) (lf 7084261376612771282968))) (node (node (node (lf 7379382255801213173892) (lf 113262583201856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416572945) (lf 9445588747533616136242) (lf 35737416572945) (lf 35737416572945)) (lf 1728663) (lf 3408183)) (node (node (lf 114908697059465) (lf 9150404814656219037748) (lf 114908697059465) (lf 114908697059465)) (lf 66524279136309) (lf 15906709733) (lf 3383707)) (node (node (lf 837756402512576650) (lf 1062930885315297292) (lf 837756402512576650) (lf 837756402512576650)) (lf 105015911309487) (lf 1144045712696983726) (lf 900825489529700416)) (node (node (lf 128104447385737) (lf 1062946280088928292) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443753096) (lf 1153058410315186392) (lf 92369580261406)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1044926379994841126) (lf 24741897609229) (lf 24741897609229)) (lf 1071971074416623758) (lf 115457138711704186097745982)) (node (node (lf 79174300680324) (lf 7822284265248361283614) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 1062963874020065342) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14564270233) (lf 3359055)) (node (node (lf 117108257235077) (lf 9150539933640156676168) (lf 117108257235077) (lf 117108257235077)) (lf 12550824107) (lf 8121032805) (lf 900827138058944536)) (node (node (lf 1368227) (lf 9445831921022773657612) (lf 1368227) (lf 1368227)) (lf 11806492703664705568816) (lf 16577880243) (lf 102264245534736))) (node (node (node (lf 13221798021) (lf 105564793733166) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 801737494453698608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 114912791167120) (lf 70927023808577)) (node (node (lf 96216999387271) (lf 7600869298665473605672) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 1099008067020685416) (lf 64324987412501) (lf 64324987412501)) (lf 1126020867216195738) (lf 3473755)) (node (node (lf 10671546515) (lf 6493884492663606050824) (lf 10671546515) (lf 10671546515)) (lf 35738356244527) (lf 7449960491) (lf 13087752250)) (node (node (lf 127005875364007) (lf 1062957273728974862) (lf 127005875364007) (lf 127005875364007)) (lf 954873085387358340) (lf 1117027413064843444) (lf 92369177608216))) (node (node (node (lf 92919001325703) (lf 109963377180726) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715618958) (lf 9445615768031868780592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9003002017000365523092) (lf 3408153)) (node (node (lf 7600842271574581174406) (lf 9150422824656682041388) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 93696104730989123407855638) (lf 1876131) (lf 3449251)) (node (node (lf 972861642219094152) (lf 801715504221143048) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216672799) (lf 1957999) (lf 1116999921246863400)) (node (node (lf 26940786647049) (lf 9003083046053221351444) (lf 26940786647049) (lf 26940786647049)) (lf 114912455614601) (lf 113643749955258445950943320) (lf 9150395792063801491480))) (node (node (node (lf 7379454317793767399556) (lf 113263120072776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526761) (lf 1071961172301299768) (lf 97318524526761) (lf 97318524526761)) (lf 1108004269683425430) (lf 3522875)) (node (node (lf 792713258540826760) (lf 9150449850652492824628) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136297) (lf 16443613413) (lf 3506559)) (node (node (lf 86441664369572064459407374) (lf 6567806579146423091212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140200551866543) (lf 9372022478413690945710) (lf 954870336271843392)) (node (node (lf 8560081976655523119240) (lf 129753378390052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053955576127045770) (lf 1007731) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 15906218155) (lf 1071986464827228198) (lf 15906218155) (lf 15906218155)) (lf 663631) (lf 141304358887615)) (node (node (lf 94567664820356) (lf 6420241649148895789096) (lf 94567664820356) (lf 94567664820356)) (node (lf 102816619585683) (lf 9445831948510564352062) (lf 102816619585683) (lf 102816619585683)) (lf 614427) (lf 3490127)) (node (node (lf 954846693886673028) (lf 9372062995410194464846) (lf 954846693886673028) (lf 954846693886673028)) (lf 138001528610987) (lf 66527500509225) (lf 13087522846)) (node (node (lf 99517145063557) (lf 8781397854696597929998) (lf 99517145063557) (lf 99517145063557)) (lf 17248559281) (lf 8121131061) (lf 116557896908816))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 1044931877552980016) (lf 131403519221927) (lf 131403519221927)) (lf 1745107) (lf 1056833)) (node (node (lf 113811198713999) (lf 7822239234749645635624) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 9445831974898843418734) (lf 64324987297813) (lf 64324987297813)) (lf 778271) (lf 3228003)) (node (node (lf 12282159239) (lf 1062930885046861832) (lf 12282159239) (lf 12282159239)) (lf 35738356211743) (lf 15906726059) (lf 13087801408)) (node (node (lf 8486322021408760414342) (lf 6567779561946705330196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5302198343) (lf 8523800631) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 139650191573046) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622121) (lf 9445777897618454413360) (lf 35737416622121) (lf 35737416622121)) (lf 680007) (lf 3490079)) (node (node (lf 26939175854093) (lf 7822239238048180518958) (lf 26939175854093) (lf 26939175854093)) (lf 1107989974220161190) (lf 1892515) (lf 3375485)) (node (node (lf 118757524668552) (lf 1098953083654176776) (lf 118757524668552) (lf 118757524668552)) (lf 106115691405471) (lf 8523735087) (lf 954870335466537012)) (node (node (lf 57727112224777) (lf 747687701855387684) (lf 57727112224777) (lf 57727112224777)) (lf 128106595131529) (lf 113643749955257345633878072) (lf 7379562404179991855128))) (node (node (node (lf 11476770955) (lf 116562057658446) (lf 11476770955) (lf 11476770955)) (node (lf 97318524493969) (lf 1153029265336860728) (lf 97318524493969) (lf 97318524493969)) (lf 5973385241) (lf 3473729)) (node (node (lf 936845489248239752) (lf 9371900851529957670964) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023605) (lf 15369543845) (lf 10939924496)) (node (node (lf 104464276209806) (lf 792710503989641228) (lf 104464276209806) (lf 104464276209806)) (lf 140200551833759) (lf 8657952817) (lf 1117002671837872200)) (node (node (lf 32438747504683) (lf 1062953976670437412) (lf 32438747504683) (lf 32438747504683)) (lf 100949364644900102929465414) (lf 17114816755) (lf 113260301500446))))) (node (node (node (node (node (lf 1106053) (lf 95668786282536) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 1153051257985826852) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 114912858267791) (lf 208915800211572)) (node (node (lf 11476885643) (lf 139654620758136) (lf 11476885643) (lf 11476885643)) (node (lf 106114751733905) (lf 130857722298424) (lf 106114751733905) (lf 106114751733905)) (lf 14564368585) (lf 3424585)) (node (node (lf 7748434236364146507923) (lf 9372062982216054931510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023577) (lf 15638257863) (lf 10200834072)) (node (node (lf 4362330129) (lf 1044912086343680012) (lf 4362330129) (lf 4362330129)) (lf 9371810785588751483038) (lf 1657385142991847472) (lf 6346364587667236257808))) (node (node (node (lf 10000343173) (lf 113261241024556) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 9445525692740786323498) (lf 15906218125) (lf 15906218125)) (lf 5436416017) (lf 1153061708850118846)) (node (node (lf 43432789794827) (lf 7084333443002902364200) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929061901273685835922) (lf 1153051260133310532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2056413) (lf 3490133)) (node (node (lf 2080579607) (lf 134154579509304) (lf 2080579607) (lf 2080579607)) (lf 12953493677) (lf 128108474212521) (lf 11678277678)) (node (node (lf 1368103) (lf 1062947378124177422) (lf 1368103) (lf 1368103)) (lf 1663171) (lf 136905641205941) (lf 7600833256674315042832))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 7674701315354766327856) (lf 131403384971407) (lf 131403384971407)) (lf 12544308436063486623812) (lf 17249018049)) (node (node (lf 113810124955783) (lf 7822320299542938452008) (lf 113810124955783) (lf 113810124955783)) (lf 12148056213) (lf 17181671632) (lf 3441009)) (node (node (lf 31337759285257) (lf 6494001586253917896712) (lf 31337759285257) (lf 31337759285257)) (lf 34638576148527) (lf 15772246187) (lf 14228414548)) (node (node (lf 22542605918217) (lf 9002812830075578630164) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 17114783987) (lf 116558433779736))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 9445831940813982957616) (lf 3288703017) (lf 3288703017)) (lf 2023641) (lf 3391797)) (node (node (lf 3288473609) (lf 9371900848231422787630) (lf 3288473609) (lf 3288473609)) (lf 35737953558581) (lf 1990819) (lf 3506557)) (node (node (lf 12550660251) (lf 9445831918823750402056) (lf 12550660251) (lf 12550660251)) (lf 106115691307167) (lf 140203773452463) (lf 864793393975787578)) (node (node (lf 97318121824393) (lf 6567833613938326896676) (lf 97318121824393) (lf 97318121824393)) (lf 8560226109437932765320) (lf 1153058410315284712) (lf 9371846792941266337816)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8781442903887011250214) (lf 1417261) (lf 1417261)) (lf 1071971074416656582) (lf 2089087)) (node (node (lf 3020038157) (lf 9371702681051725103134) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 1153055653616320568) (lf 1466419) (lf 1466419)) (lf 2040025) (lf 3391821)) (node (node (lf 117108257235091) (lf 9371873836529263165504) (lf 117108257235091) (lf 117108257235091)) (lf 11585104751532957843482) (lf 16577781927) (lf 878300893584719896)) (node (node (lf 352291) (lf 1062963870664622092) (lf 352291) (lf 352291)) (lf 4362592305) (lf 16577896691) (lf 95667175669776))) (node (node (node (lf 13221601413) (lf 98967723868206) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 1071986465095663658) (lf 26941189349391) (lf 26941189349391)) (lf 114912858284177) (lf 1056895)) (node (node (lf 96216999387275) (lf 6715425583125804515368) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864371) (lf 1071986467645800528) (lf 64325255864371) (lf 64325255864371)) (lf 2056395) (lf 3490135)) (node (node (lf 10671562903) (lf 129757943062632) (lf 10671562903) (lf 10671562903)) (lf 12886376620) (lf 1049465172316979368) (lf 12215148598)) (node (node (lf 100616656707719) (lf 129751901995022) (lf 100616656707719) (lf 100616656707719)) (lf 6778691653) (lf 1117027414004498612) (lf 7600959357463881646096))) (node (node (node (lf 40134926082057) (lf 139650057355316) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 9445588746434104508464) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8117540287063797563540) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 7600869300864496861228) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1499191) (lf 1925349) (lf 3375481)) (node (node (lf 84122774184073) (lf 7010555456314998652936) (lf 84122774184073) (lf 84122774184073)) (lf 69823216705583) (lf 15906717868) (lf 17046986878)) (node (node (lf 57728185999399) (lf 9445588731040941719572) (lf 57728185999399) (lf 57728185999399)) (lf 99135754527527676485861384) (lf 16577781943) (lf 7822176175558769311768))) (node (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477609) (lf 1062957276144894002) (lf 4362477609) (lf 4362477609)) (lf 2023623) (lf 3522871)) (node (node (lf 114910844559503) (lf 7379562419573154644020) (lf 114910844559503) (lf 114910844559503)) (lf 35737953558569) (lf 16443580645) (lf 3408255)) (node (node (lf 1302559) (lf 6567779557548658819084) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 1076488969238724782) (lf 900827140743299136)) (node (node (lf 128104984289417) (lf 801730897383931940) (lf 128104984289417) (lf 128104984289417)) (lf 1663051) (lf 1153058410180968664) (lf 94568603549726)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1098969576328593446) (lf 26941055082509) (lf 26941055082509)) (lf 1071970524325265550) (lf 115457138711701987074490430)) (node (node (lf 774698310208405636) (lf 9150449838557864919070) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 9002947961154144174142) (lf 102816619602099) (lf 102816619602099)) (lf 16711884953) (lf 3408207)) (node (node (lf 117110136316053) (lf 9371900862525073948744) (lf 117110136316053) (lf 117110136316053)) (lf 12550758555) (lf 8121032777) (lf 954870333587488792)) (node (node (lf 1400995) (lf 1062939681542668302) (lf 1400995) (lf 1400995)) (lf 12953575601) (lf 16846315699) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 109962840309806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524510351) (lf 7231925414389403238448) (lf 97318524510351) (lf 97318524510351)) (lf 696403) (lf 8658083905)) (node (node (lf 113809185431687) (lf 9150395800859894513704) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638464533) (lf 1153051262549229672) (lf 31339638464533) (lf 31339638464533)) (lf 1810645) (lf 3490139)) (node (node (lf 12282159251) (lf 7010393326728413020168) (lf 12282159251) (lf 12282159251)) (lf 35738356244511) (lf 16040960235) (lf 12885426211)) (node (node (lf 6715398561535624495238) (lf 1071986463216615438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1026930679425286276) (lf 2023543) (lf 94568200896536))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1062963873080541232) (lf 1450033) (lf 1450033)) (lf 729171) (lf 3359007)) (node (node (lf 7600842271574514024582) (lf 9150485875051465343020) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 93696104730989123407757334) (lf 1925351) (lf 3473785)) (node (node (lf 118757524684948) (lf 855758700152291336) (lf 118757524684948) (lf 118757524684948)) (lf 69823216607263) (lf 7449960527) (lf 1116999921515298860)) (node (node (lf 57727649128485) (lf 9445804903823055896596) (lf 57727649128485) (lf 57727649128485)) (lf 128106595147913) (lf 113643749955258445950943288) (lf 7822239225953552613400))) (node (node (node (lf 1138699) (lf 116561655005256) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1098982770468175928) (lf 106114751783085) (lf 106114751783085)) (lf 1777753) (lf 3375425)) (node (node (lf 936828446616682632) (lf 9371846808334429126708) (lf 936828446616682632) (lf 936828446616682632)) (lf 66524279136281) (lf 15906676933) (lf 3539327)) (node (node (lf 105014031999119) (lf 765688906225369100) (lf 105014031999119) (lf 105014031999119)) (lf 140200551866527) (lf 8657952873) (lf 1144019869408149568)) (node (node (lf 1044931881915957384) (lf 1071946878650089508) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 182524299526212) (lf 1007723) (lf 102265185058846)))) (node (node (node (node (lf 1597587) (lf 100067101294636) (lf 1597587) (lf 1597587)) (node (lf 11879686309) (lf 1153051258120044582) (lf 11879686309) (lf 11879686309)) (lf 5436465169) (lf 140204310388927)) (node (node (lf 1171471) (lf 9150359772062875484200) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 1062977068562448452) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1007643) (lf 3375445)) (node (node (lf 954862087250813074) (lf 950373879711924232) (lf 954862087250813074) (lf 954862087250813074)) (lf 9224227823600260169882) (lf 136904835915945) (lf 11275624488)) (node (node (lf 6641602578041397330052) (lf 792711603501269006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140750441922736) (lf 66528305913909) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 129754183696432) (lf 105015240155279) (lf 105015240155279)) (lf 1728707) (lf 8658034753)) (node (node (lf 96217938911371) (lf 9371765736944066543656) (lf 96217938911371) (lf 96217938911371)) (lf 11363716797751741530132) (lf 17248788689) (lf 3260771)) (node (node (lf 6715326495144419672198) (lf 6125057697579801018376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823350956087) (lf 16846282987) (lf 13422362659)) (node (node (lf 8486322024707295297670) (lf 738671706507608084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893181639) (lf 16712130803) (lf 102264782405656))) (node (node (node (lf 92919001325701) (lf 105565599039546) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189333009) (lf 1071986465498316848) (lf 26941189333009) (lf 26941189333009)) (lf 974931) (lf 3293473)) (node (node (lf 1140973577) (lf 9150404811357684154414) (lf 1140973577) (lf 1140973577)) (lf 1107989974220161174) (lf 1990891) (lf 3391869)) (node (node (lf 1269787) (lf 1062953974791389192) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 7449731119) (lf 878307492667850806)) (node (node (lf 31339370061833) (lf 8560036937906308562980) (lf 31339370061833) (lf 31339370061833)) (lf 128107668971721) (lf 136905775554793) (lf 7600923333064909127704))) (node (node (node (lf 13624254603) (lf 136353267253326) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783057) (lf 129756331376696) (lf 106114751783057) (lf 106114751783057)) (lf 8120901705) (lf 3522881)) (node (node (lf 3422724115) (lf 9372062981116543303732) (lf 3422724115) (lf 3422724115)) (lf 31339638497305) (lf 7449927719) (lf 9664225296)) (node (node (lf 104464276177038) (lf 7010555458514021908492) (lf 104464276177038) (lf 104464276177038)) (lf 140200551768223) (lf 8657903665) (lf 1144024269602144328)) (node (node (lf 90068884478223274941366282) (lf 8781505953182282924068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 100948774286038799349235726) (lf 17114816747) (lf 116558836432926))))) (node (node (node (node (node (lf 1138821) (lf 98967321215016) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 9445831934216913190948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 131405666967695) (lf 25502417018)) (node (node (lf 13624500363) (lf 6420223629252828135454) (lf 13624500363) (lf 13624500363)) (node (lf 864788446912544912) (lf 134156257230904) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711885013) (lf 3457353)) (node (node (lf 1220629) (lf 7379562422871689527354) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 15638257831) (lf 10939990040)) (node (node (lf 4362280977) (lf 129751767777292) (lf 4362280977) (lf 4362280977)) (lf 9371810785588483047582) (lf 1657395038999150640) (lf 86871082516496))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 129753781043242) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 663569) (lf 1148555360443678910)) (node (node (lf 43432789794823) (lf 7600842277067709333544) (lf 43432789794823) (lf 43432789794823)) (node (lf 1482805) (lf 9445804930211334963268) (lf 1482805) (lf 1482805)) (lf 1810587) (lf 3359063)) (node (node (lf 3691192343) (lf 1044939574134595646) (lf 3691192343) (lf 3691192343)) (lf 12886425780) (lf 136904835670185) (lf 13087653934)) (node (node (lf 30239724216359) (lf 8781451897892126474254) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 136905641074869) (lf 9371720687753653223440))) (node (node (node (lf 1122313) (lf 113261777895476) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 1062953977475743792) (lf 131404458746023) (lf 131404458746023)) (lf 12544182333624451366932) (lf 141304291852480)) (node (node (lf 113811198697607) (lf 9371846801737359360040) (lf 113811198697607) (lf 113811198697607)) (lf 16443154597) (lf 17181638864) (lf 3457393)) (node (node (lf 3825410057) (lf 8560036922513145774088) (lf 3825410057) (lf 3825410057)) (lf 34638576148511) (lf 15906717924) (lf 14228676692)) (node (node (lf 57727112241189) (lf 129752304648212) (lf 57727112241189) (lf 57727112241189)) (lf 99135754527527676485877828) (lf 16577880247) (lf 136349643374616))) (node (node (node (lf 110512261177481) (lf 139650460008506) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477613) (lf 1098976173398360114) (lf 4362477613) (lf 4362477613)) (lf 1777815) (lf 3506485)) (node (node (lf 79724190736521) (lf 9372062977818008420398) (lf 79724190736521) (lf 79724190736521)) (lf 31339772813353) (lf 8929278100447367282850) (lf 3539325)) (node (node (lf 12550627475) (lf 6493893502061884063756) (lf 12550627475) (lf 12550627475)) (lf 140200686117039) (lf 140203773255855) (lf 878307492936286266)) (node (node (lf 128104447402121) (lf 792723698129174564) (lf 128104447402121) (lf 128104447402121)) (lf 8560262138234951729288) (lf 1153058410315284696) (lf 9371873814539030609944)))) (node (node (node (node (lf 1138823) (lf 109962437656616) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 9445525690541763067942) (lf 26941055131685) (lf 26941055131685)) (lf 936862535504150670) (lf 115457138711704186634747998)) (node (node (lf 95117487743115) (lf 6715389548831227346974) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 7674728344649111994430) (lf 32439284441139) (lf 32439284441139)) (lf 1777817) (lf 3457357)) (node (node (lf 117110136283283) (lf 9150539929242110165056) (lf 117110136283283) (lf 117110136283283)) (lf 12819325107) (lf 15503777959) (lf 878301993096364056)) (node (node (lf 417827) (lf 1099008060846669836) (lf 417827) (lf 417827)) (lf 4362543153) (lf 16846332147) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 1099008062859935786) (lf 25841409253391) (lf 25841409253391)) (lf 14027448465) (lf 8658083905)) (node (node (lf 113809185431691) (lf 6862999535715749363752) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140480991253) (lf 1153051260938616912) (lf 29140480991253) (lf 29140480991253)) (lf 1663131) (lf 3359067)) (node (node (lf 10268893319) (lf 130857723125870) (lf 10268893319) (lf 10268893319)) (lf 1564735) (lf 1117020816129196200) (lf 13087719478)) (node (node (lf 127005875314855) (lf 1071934784022183950) (lf 127005875314855) (lf 127005875314855)) (lf 117111478853765) (lf 1117027414004367540) (lf 9372062961325334003728))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (node (lf 8781442908838841073806) (lf 1062957276010676272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003002018649834406036) (lf 3514795)) (node (node (lf 7600842263877932630150) (lf 9371756731943835041836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 34638441930803) (lf 1990885) (lf 3408249)) (node (node (lf 119307280490633) (lf 8560081958509419560968) (lf 119307280490633) (lf 119307280490633)) (lf 69823216705567) (lf 130307833233580) (lf 17047249022)) (node (node (lf 57727112241161) (lf 9002947938064399990804) (lf 57727112241161) (lf 57727112241161)) (lf 110514274869385) (lf 9372063017957968363702) (lf 9371729699350954491928))) (node (node (node (lf 7379454317793297612932) (lf 136352327729216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670225) (lf 1153051258925350962) (lf 3288670225) (lf 3288670225)) (lf 1630359) (lf 3359035)) (node (node (lf 114908697043081) (lf 7600923348458071916596) (lf 114908697043081) (lf 114908697043081)) (lf 35737953558553) (lf 15638241477) (lf 3441023)) (node (node (lf 4228112411) (lf 738667308461096972) (lf 4228112411) (lf 4228112411)) (lf 140200551866551) (lf 1144045712696787118) (lf 927847087293972544)) (node (node (lf 792726454291169416) (lf 9002812838871671652388) (lf 792726454291169416) (lf 792726454291169416)) (lf 647243) (lf 2056315) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 139649252048936) (lf 1204363) (lf 1204363)) (node (lf 11879686315) (lf 9445588740936546369574) (lf 11879686315) (lf 11879686315)) (lf 1712209) (lf 115457101795695841518534718)) (node (node (lf 94567664820362) (lf 9371810767442782191646) (lf 94567664820362) (lf 94567664820362)) (node (lf 100617462112403) (lf 1062977068159795262) (lf 100617462112403) (lf 100617462112403)) (lf 1007699) (lf 3440975)) (node (node (lf 117110136283269) (lf 9372062992111659581512) (lf 117110136283269) (lf 117110136283269)) (lf 16845856939) (lf 8121032745) (lf 1144021517937393688)) (node (node (lf 1466531) (lf 747675607227482126) (lf 1466531) (lf 1466531)) (lf 17248559295) (lf 2007157) (lf 109960827043856))) (node (node (node (lf 9597689991) (lf 113261375242286) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221931) (lf 9445534703238575964208) (lf 131403519221931) (lf 131403519221931)) (lf 942163) (lf 1056889)) (node (node (lf 96217938927759) (lf 9371756729744811786280) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 1153052362329292910) (lf 64325255864357) (lf 64325255864357)) (lf 778319) (lf 3318163)) (node (node (lf 10671546503) (lf 1062926487000285192) (lf 10671546503) (lf 10671546503)) (lf 69823350956091) (lf 16846266603) (lf 12886237248)) (node (node (lf 8486322024707362447522) (lf 9003083042754686468110) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1026937276495052932) (lf 8523817079) (lf 95667712540696))) (node (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622125) (lf 9002947953457562779696) (lf 35737416622125) (lf 35737416622125)) (lf 729159) (lf 3408159)) (node (node (lf 1187857) (lf 9371900847131911159852) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 1990887) (lf 3506553)) (node (node (lf 972861642219094152) (lf 1044909887320424456) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405495) (lf 7449927759) (lf 878307492130979886)) (node (node (lf 31338833158153) (lf 9445831925420820168724) (lf 31338833158153) (lf 31338833158153)) (lf 128107132035269) (lf 113643749955258445950812216) (lf 9150404799263056248856))) (node (node (node (lf 9597722763) (lf 136352864600136) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 1153025966801928248) (lf 97318524526737) (lf 97318524526737)) (lf 5973385289) (lf 3408193)) (node (node (lf 936845489248256140) (lf 9150512901047276126260) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737953542185) (lf 16443547845) (lf 878285499884830736)) (node (node (lf 87421510402190) (lf 1062942979943383052) (lf 87421510402190) (lf 87421510402190)) (lf 105015642808479) (lf 7449944145) (lf 1144021520621748288)) (node (node (lf 1044931881915941000) (lf 1098968476816965668) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 182524299526156) (lf 1007675) (lf 105563719991326)))) (node (node (node (node (lf 7158066364012550996100) (lf 102266124582956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686285) (lf 6567833617236861780010) (lf 11879686285) (lf 11879686285)) (lf 5436465225) (lf 1153061709118619886)) (node (node (lf 25840603766799) (lf 6641611585233067819048) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929061901273753084066) (lf 9003056050843736145988) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 12765696389844098957338) (lf 3391829)) (node (node (lf 954862087049461892) (lf 950373882396278832) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953542837) (lf 128108608430249) (lf 13087604776)) (node (node (lf 8412490009117514285188) (lf 1062946278612533262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 565315) (lf 7852433461) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 1098975073886732336) (lf 131403519221903) (lf 131403519221903)) (lf 1728659) (lf 17249067257)) (node (node (lf 113810124955787) (lf 9371783751342576058408) (lf 113810124955787) (lf 113810124955787)) (lf 12148170901) (lf 140752254075088) (lf 3309923)) (node (node (lf 1253401) (lf 6493992579054663139336) (lf 1253401) (lf 1253401)) (lf 35738356146207) (lf 16040943819) (lf 13422362691)) (node (node (lf 1384489) (lf 9002749779680795328532) (lf 1384489) (lf 1384489)) (lf 13490512007) (lf 17114800375) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 109963645616186) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622097) (lf 1099008063262588976) (lf 35737416622097) (lf 35737416622097)) (lf 974919) (lf 3244331)) (node (node (lf 3288473615) (lf 7600923345159537033262) (lf 3288473615) (lf 3288473615)) (lf 1107986125593821334) (lf 1925315) (lf 3416479)) (node (node (lf 3959676955) (lf 1062957273326321672) (lf 3959676955) (lf 3959676955)) (lf 106115691372719) (lf 69826438094895) (lf 900827140072210486)) (node (node (lf 57728186064937) (lf 6567806592340562624548) (lf 57728186064937) (lf 57728186064937)) (lf 128107132035209) (lf 141303956300009) (lf 9150449835259330035736))) (node (node (node (lf 10403045515) (lf 139651802185806) (lf 10403045515) (lf 10403045515)) (node (lf 106114751766697) (lf 129757942186040) (lf 106114751766697) (lf 106114751766697)) (lf 5973286937) (lf 3547567)) (node (node (lf 10134659219) (lf 9150449851752004452406) (lf 10134659219) (lf 10134659219)) (lf 66524279119913) (lf 6912794663) (lf 13087408144)) (node (node (lf 855771350710796430) (lf 1062946278478315532) (lf 855771350710796430) (lf 855771350710796430)) (lf 7084410014100092207262) (lf 7047094321) (lf 1117009268907638868)) (node (node (lf 102816082665643) (lf 9445588739837034741796) (lf 102816082665643) (lf 102816082665643)) (lf 100949364644900102929465358) (lf 17114816699) (lf 136350046027806))))) (node (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 792724797640802342) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 131405532717199) (lf 25502367860)) (node (node (lf 7453250302387237781643) (lf 6641584558137745408030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 864788446912512144) (lf 140753327095864) (lf 864788446912512144) (lf 864788446912512144)) (lf 14564368537) (lf 3490121)) (node (node (lf 46732801155093) (lf 9372062984415078187066) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 16040911047) (lf 10201096216)) (node (node (lf 158333969563664) (lf 1062953975059824652) (lf 158333969563664) (lf 158333969563664)) (lf 1581121) (lf 13577380159482652917808) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1098971775351849002) (lf 1433647) (lf 1433647)) (lf 5436416017) (lf 2105473)) (node (node (lf 43433863667727) (lf 9150368779262130241576) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579237) (lf 1062977069367754832) (lf 31339638579237) (lf 31339638579237)) (lf 2056403) (lf 3408215)) (node (node (lf 3691241495) (lf 129755123441726) (lf 3691241495) (lf 3691241495)) (lf 12886425772) (lf 1117020816129425608) (lf 12080930868)) (node (node (lf 100617059377319) (lf 855761998687174670) (lf 100617059377319) (lf 100617059377319)) (lf 5704851525) (lf 134705544077493) (lf 9150404794865009737744))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 8781505959779352690736) (lf 131403384938639) (lf 131403384938639)) (lf 12544308436063486623764) (lf 3252619)) (node (node (lf 113811198828687) (lf 9371873823335123632168) (lf 113811198828687) (lf 113811198828687)) (lf 16443154581) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 5973155865) (lf 8781397851398063046664) (lf 5973155865) (lf 5973155865)) (lf 69823216705591) (lf 130307833233580) (lf 16644333688)) (node (node (lf 31339370061863) (lf 1098959680723943444) (lf 31339370061863) (lf 31339370061863)) (lf 99135164195684672269221896) (lf 17114783975) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 8781505960878864318514) (lf 3288702993) (lf 3288702993)) (lf 2023635) (lf 3359031)) (node (node (lf 97316511015049) (lf 7600878312461798129716) (lf 97316511015049) (lf 97316511015049)) (lf 31339772813337) (lf 7047258181) (lf 3359103)) (node (node (lf 12550627467) (lf 1062927586780364812) (lf 12550627467) (lf 12550627467)) (lf 140200686117023) (lf 1144045712696983758) (lf 1144021520219095098)) (node (node (lf 97318121808009) (lf 8560081973902582349860) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443769480) (lf 1121531563521933528) (lf 9372062965723380514840)))) (node (node (node (node (lf 1204359) (lf 113260972589096) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 801731996895559718) (lf 26941055131661) (lf 26941055131661)) (lf 1071971074416656526) (lf 115457138711704186634616894)) (node (node (lf 95117487743109) (lf 7379562407478526738462) (lf 95117487743109) (lf 95117487743109)) (node (lf 63225878470707) (lf 1062957276950200382) (lf 63225878470707) (lf 63225878470707)) (lf 16711885001) (lf 3490125)) (node (node (lf 99516071190661) (lf 9371900858127027437632) (lf 99516071190661) (lf 99516071190661)) (lf 12819325099) (lf 1908841) (lf 878307490654584856)) (node (node (lf 1351843) (lf 1153051256375214092) (lf 1351843) (lf 1351843)) (lf 8657575993) (lf 16443662515) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 102266258800686) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 1153051258388480042) (lf 61026049810471) (lf 61026049810471)) (lf 14027399313) (lf 8658083961)) (node (node (lf 87420906365063) (lf 7379508369780556333096) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 1071986469256413288) (lf 64324987412517) (lf 64324987412517)) (lf 2056347) (lf 3391835)) (node (node (lf 12282175639) (lf 5239505895649074839560) (lf 12282175639) (lf 12282175639)) (lf 35738356244535) (lf 1117020815994978472) (lf 12483584058)) (node (node (lf 100617059360903) (lf 8781505941087655018510) (lf 100617059360903) (lf 100617059360903)) (lf 1026937276696404162) (lf 1103514964915290292) (lf 86871619387416))) (node (node (node (lf 92918464454791) (lf 105565330604086) (lf 92918464454791) (lf 92918464454791)) (node (lf 8781505959783715651726) (lf 8781532981377116962864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9002984002601856041108) (lf 3375385)) (node (node (lf 7600842271574581174410) (lf 9150404810258172526636) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 31339772796967) (lf 1876163) (lf 3424633)) (node (node (lf 84122707067016) (lf 1062946278209880072) (lf 84122707067016) (lf 84122707067016)) (lf 69823216672815) (lf 15906668716) (lf 810740302842593320)) (node (node (lf 31339370061861) (lf 1153051256912085012) (lf 31339370061861) (lf 31339370061861)) (lf 128107132035271) (lf 2039929) (lf 6715425574329711493144))) (node (node (node (lf 7379454317793767399558) (lf 139650862661696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477585) (lf 129755123269688) (lf 4362477585) (lf 4362477585)) (lf 2023575) (lf 3391803)) (node (node (lf 114910844559497) (lf 7822284277342989189172) (lf 114910844559497) (lf 114910844559497)) (lf 66524816023607) (lf 15638241445) (lf 3473791)) (node (node (lf 4228112399) (lf 1062939681408450572) (lf 4228112399) (lf 4228112399)) (lf 105015911243935) (lf 1144045712428351662) (lf 954868685058244672)) (node (node (lf 1044931881915957412) (lf 1044925280483213348) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13893197963) (lf 1040507) (lf 98966650126366)))) (node (node (node (node (lf 1597579) (lf 95669054717996) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 8781695105466144456742) (lf 11611234469) (lf 11611234469)) (lf 5436465225) (lf 141304358985919)) (node (node (lf 94567463469188) (lf 9372062969021915398174) (lf 94567463469188) (lf 94567463469188)) (node (lf 102816485367955) (lf 1071986466437840958) (lf 102816485367955) (lf 102816485367955)) (lf 1007691) (lf 3457359)) (node (node (lf 810731505810817156) (lf 9371900865823608832078) (lf 810731505810817156) (lf 810731505810817156)) (lf 105015911211163) (lf 7047028777) (lf 10940039198)) (node (node (lf 99517413531813) (lf 7010510423617259749390) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744817) (lf 8121131093) (lf 113259361976336))) (node (node (node (lf 10134560903) (lf 116559910174766) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 855780690384846896) (lf 97318524477583) (lf 97318524477583)) (lf 679955) (lf 8658034753)) (node (node (lf 113810124972175) (lf 6863008542915004121128) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864341) (lf 1153055660864176244) (lf 64325255864341) (lf 64325255864341)) (lf 1040479) (lf 3514795)) (node (node (lf 12282224791) (lf 6493893499862860808200) (lf 12282224791) (lf 12282224791)) (lf 35738356211759) (lf 15906726091) (lf 12885450816)) (node (node (lf 8486285992611741450374) (lf 9445831922122285285390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 8121147447) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 136351656640566) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719405) (lf 1062977067220271152) (lf 3288719405) (lf 3288719405)) (lf 974937) (lf 3473695)) (node (node (lf 1140973581) (lf 9372062976718496792620) (lf 1140973581) (lf 1140973581)) (lf 855784546461073558) (lf 1892547) (lf 3539321)) (node (node (lf 118757524684936) (lf 129751499341832) (lf 118757524684936) (lf 118757524684936)) (lf 106115691405487) (lf 8523735119) (lf 1144021519413788718)) (node (node (lf 57728185999397) (lf 6494001601647080685604) (lf 57728185999397) (lf 57728185999397)) (lf 114912455598217) (lf 113643749955258445145505848) (lf 9371765728147973521432))) (node (node (node (lf 10403029131) (lf 139651399532616) (lf 10403029131) (lf 10403029131)) (node (lf 106114751783081) (lf 129755525972024) (lf 106114751783081) (lf 106114751783081)) (lf 8120901717) (lf 3440961)) (node (node (lf 936845489248256136) (lf 9371873829932193398836) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953542169) (lf 16443547813) (lf 9663963152)) (node (node (lf 104464276209814) (lf 6567833600744187363340) (lf 104464276209814) (lf 104464276209814)) (lf 140200551833775) (lf 7449944113) (lf 954873085252239432)) (node (node (lf 1400875) (lf 1153011673150717988) (lf 1400875) (lf 1400875)) (lf 182524299477004) (lf 8523833403) (lf 109961766567966)))) (node (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 15906250925) (lf 792726996664057898) (lf 15906250925) (lf 15906250925)) (lf 5436465169) (lf 1153061709118619838)) (node (node (lf 43432789811215) (lf 6715398561528040243240) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 1071986466840494148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810643) (lf 3424597)) (node (node (lf 954862087250813060) (lf 129756533489712) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953542829) (lf 136904835899593) (lf 11544059948)) (node (node (lf 8412526037914533249156) (lf 9445525677347623534606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1614019) (lf 136905641320661) (lf 6641584550441164013584))) (node (node (node (lf 13355835527) (lf 102266661453876) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 1153018270220484656) (lf 96218744414351) (lf 96218744414351)) (lf 1744981) (lf 141304358969537)) (node (node (lf 113811198697611) (lf 9371810772940340330536) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 14765719760) (lf 3375473)) (node (node (lf 1677893641) (lf 8560027915313891016712) (lf 1677893641) (lf 1677893641)) (lf 69823350956079) (lf 16040943787) (lf 13423370312)) (node (node (lf 26940786663461) (lf 9445471637450629873684) (lf 26940786663461) (lf 26940786663461)) (lf 13893165191) (lf 16712130791) (lf 109961363914776))) (node (node (node (lf 110512261111941) (lf 113262180548666) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477615) (lf 1153051258791133232) (lf 4362477615) (lf 4362477615)) (lf 103367511432038938879508502) (lf 3457327)) (node (node (lf 1140957193) (lf 9371810776238875213870) (lf 1140957193) (lf 1140957193)) (lf 1107989974220062870) (lf 1925283) (lf 3441021)) (node (node (lf 10671579283) (lf 8781695088973470040072) (lf 10671579283) (lf 10671579283)) (lf 106115691372703) (lf 140203773485263) (lf 954870335600754742)) (node (node (lf 57727649128457) (lf 765702100364902436) (lf 57727649128457) (lf 57727649128457)) (lf 8560262142083443769540) (lf 141303956283625) (lf 9371810764144247308312))) (node (node (node (lf 11476787339) (lf 136353669906516) (lf 11476787339) (lf 11476787339)) (node (lf 97318390276241) (lf 1099005860212703288) (lf 97318390276241) (lf 97318390276241)) (lf 8120901657) (lf 3375433)) (node (node (lf 10403094675) (lf 9371810780636921724982) (lf 10403094675) (lf 10403094675)) (lf 66524279119897) (lf 16040927463) (lf 900827137522073616)) (node (node (lf 2080579601) (lf 9445525676248111906828) (lf 2080579601) (lf 2080579601)) (lf 9371810785588751548590) (lf 1657395038999347280) (lf 1144030866671910996)) (node (node (lf 96218878664843) (lf 1062977066414964772) (lf 96218878664843) (lf 96218878664843)) (lf 100949364644900102929432590) (lf 1144052310303654074) (lf 139648580960286))))))
set_option maxRecDepth 524288 in
private def p23279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeba55ec1931579040e21e8102833b063c0ce419b831e066a0dcc191037106ee0c881ba8403064c10041b7832206da0dac191036906ce0c881b288a310e4228444b8872112a227c439089d0fc61d183f087630e7c1d843b3873e0eca1e0c3a1078108260c982088407064c10142078326081a102c19304090a860ca82a085470654151429f832a0a7a14dc19505350a760ca829c9577065455d4bfd825e2afa35cc1930d712fee094815097f312242604bf7891613025fac3ed07e52fce05a816306de05e25f8cb710ba92fbe1bc8b2c960b171c5824bed88de054a5f5c3bb08e12fa60a9815702162e025f3c3a507c12f9625084be977b018c0958ac88d072ef43414be38dc61a3e35b868e96ef11d45bb4be18d461b8a340c6810d152f7e097815497bb1a741e24bdb815202bc00e4bd985e216dc2ea4bd78ba22f5636686db8dba1b6c3004b9382262e4a5e9cacf07212f4633d8390979f2bfc1c84bcd84d60e425e5c6d10d051b9e2eb86cb0dd212dc373860e979317dc25b83470b72183a5e3c5c10bd12f161788bc38b6e175a5e0c3a707952ece1bc88a28cff1a4433f444588661112329cbb30ca50f261dc83c8977f16243678bbd8da21b0a325c5bd0bc9000600086b50c952ea61b68ba89777124403180f901ee01d404b802b00522ee61f08bb788da05425dac0b915852eb65d686d28d471adc3514947891a130201fc03f019925064af8941038a251a348c6e90d212ec625b85b517612ece37486be976315642c38613175f2c9c35f4bad8b0e1b1636386c4975711bc2f24ba985262bf25d3c37315ed2e96095817502ae054c05481091701197e363865e9747175416cc2d90db52e8658e8674973f2e0c2ea4b9d82c605f25cdc46d08d60b6a577c3550c822bba16cc6dd0d990b5e16b846f05b12e662f78b85886611dc2cb8b84972f17d45cac5990c052d865b085d0972704bc5c8c48702a52e3e2198597088d2e361b68aee971710140674b2d894a2cb25c4c36d16452e1e0318ac8970b1a7c2234b83958e1b325c0c055009a00725bfc5f50d3d2df62cd85d496f712440a94b7985a219a618486690cdf1b743374b7788660e9c2214b758bde2c6a333c6e90ccd2dce2b08b6e96e32c9c36546a58dd21a9422f4b6f8b86171c272467b8cfa19ea5b6c6ef0d2f1b1c34b4b6b8b3217523eac5b705d21f52559c51315652da630f8b6788de05da5b2c3730fb92d8e23d85130bad2cce25b835316652d8622e83c896bf17042f24b5d86be2d6c01a817a96b70d7c5978af302be00725acc3a716af18ac5514b5588de2d4e1ac87dc95a710e45694b5182c205d25a7c6e70dd22d3636c8604969705d4074815695ff2bfc3734b4986ce2d1e30f84af02ed2d162fd85f909c92d0e01481171683005404b4b3f8bfa0dcc312444d88721132224c439089101c6080829a80df01bc0018070967b13a42954b3b8aa2161a59cc5610ac613922d1c5a10b46139259bc5f50c052cd62498152966715643084b3185ce0b42597c35f165b04dc0bb4b2b89262c0a594c161015205d2335c67d0cd52c9e37486e6964b170409b8b2385260b6a590c4b70b720cec3074b1b896e16e41a8860e890b12142598b1a963f0eec1f34b1d8dba1b6a34fc69f0c061b4436f42bb851a0aea58dc64309812c6635186b70dc618ac3014b1787961a7634e86818dba1a0258ac493160d2c4e368869e96230dac09b87dc961f0afc16d4afb896e17bc3168afb0c1e2c3636d86dd0dd5194634e86dd0ca12c2e2fe85bd0c7e0d6c30f4b098916187c25184c0960f04ac0a94b0589fe1872581c12f02a52c0624d860295ff1ba43394afd825e172416d4afb8c5a2be62f7860295ef04ac3ee4af58b4a12142f24af382c205da286c3ef1585142e286850b08e12bc629f856895df17f4451c5c90c3d17ae0c8850d0bd5227610f854a9133226444e832311452bb62828aec8a9b13c42a64099810612c204ac095000a0262576c03d03752bae237815495d3065408082c111a5123e24785250bcd2b9e03b809695cb120c2384ae389d614aa2f5c0430371178e2f184630bd52b860b3816500392b7e299854695bb136c2a24adb8a8212c256cc18f005a0b0c0d04ad7808611c21dac39f0769141e01e81b688130e8401f84090a0e0f02330c5450a6f14d429b84b08c9319243304ad5873e00c427c83b295a712cc22648d38b1e0a8235cc543010a081a323c6470d72131a2a7c4b3090212fa111c2230a97152c265854e81a31ba432940cf819e003406847ab8842109420c87aa9137226c28b88d295a307cc0f684ef0a4d2b3e36786d10ced1a1636386848a5f122421784be8a5b14bc264852c959b10e424084709597090447ec53f0ad515f651d857d14f914f647e817d07d3058400e43e387d211841f1453b8a7a14ec2584ac98922055a563c6dd0d391a661f784128c9b193434c4ac588520eec2084ac3877610a42064ac18bfa18822c9c53f041115be26a84db0b2615ac312456d8ade134c2b64abf8926055a32cc6590d6e1bc20acc5430961053e0ac8465029d2af61898083040d23f6098815f02f923a627585268fbb058c0bb47d5851a0b423e8c46b08c6019c1f242f788fe0bcc2ea407b85ee01ec47e82e711e10bde3ee87d505c61f4203dc2f705da23a203bc07700f612c255dc101053d) (ReplayFast.packedGroup 6 0x270a4bbca6513820ae44f5496b93ba25ac106897693bb084410789e292e325c450e821313b9346e014811c9a3312cc24084c09a2f00bc00e4c198b6a306203ac07501210efe28783be806300b4018844a9a2b135c26e856a9a2715945604d118ab2291a687c17b095a11b42094d0d8d662d8a685c5ef090212cc26086270a9e10541f68c530dd61a2c58e83f318ce1802378c3ed0aae0fd4378860c9a1313c42d54d05889234142264d07889a11240808d05805e045a681c6290bde34062ea8b710c1933fe256817c99fb0d3c6174cfb805200ac2254c2f8aba0ee41f68c2f0c292f6e0988bdb07d304c40bd8179026a0fa25b7cb6f0c4502c605580b1003933e602b804f00392dce30f8b730c410f960b18178877f119423683e481670efc059840c99ef031c43c4cc197923314660413182be04c40bb466982ba17d43344cf586b205e2679c5d519e30b643044cef87da0ff2676c63515312ec621083ed07722ec23eac0b502f119a614683450cd21f52675c42d09852d9e3208b6699d3049409187f099cf16dc2da885891c7245c2ad88e299cb0d8c05a817a96cf2d9c260846308ca2d22355c6ab0bad338e244842f07cd2d9e25284a306ce2d9c1b3861e99c3122421784c499bf144c4794cdd8bea181266dc0c702f11f5609387d499b30fc425843ff87fe05c264ac3a719291f561a287d499af1abc3714cd58b6e330a332c6650575334e23284c0972f16645cb4cd181fa04ea667c02d034313dc0d046b78a261ada281c0b901ed0f6e5b885d6879f0f6c1e784708a03140c280847097072e0c2234c2b87ea30ac2234ccd8ab209842c24ccb94c603744db4445874e1112664cbe115f12a3e1d38a8e97e317bc5f8860e998f2c4c36f8606998b19ac3794cc388ee317e2cb8c5e8ccb1a8c3324cc1868e1f5265fc2f7197b2dc45e44cbb8db22c9c5e44b9797462e5a08fc067025e2b2208dc11f000e046a65cc5970ba932de28281ba996b122c5af4c2d88ea30b2659c5590c2532c613085590b0d0ffe62583fe897b128425e4caf8d660bda656c3a30961318e2cc8c6299570d2c62445238b6a175213bc2770a3b069c0f744e58a3a148c27241a9835207b2654c3650c3d192e31f864a994f0c1428a85d8994b13cc1d94ca3803a32860b080bd02e931a62ab85ef164e31a4308809b065a05ea64fc6e9029d32761e08470993712340a94c9996261b7c3044c978db2180264ac44318560fda378c68f0de1324e2218b830ba11b562fa86ac8d571aac36a46ed8b72117c3764c9189d623a4647c4d50b55323627a83ae8ce319c43724c8b8c7a192a644c58d0b55321e17485d4990b17f43124c838776102a640c12f02ad31fe28a82fd0bb131f6033814e95d7118c5754c7b8772303a63cc0b3003902ee05d80c1003931de030814e98eb16f430e4c7380c2055a5dbc461176d31c62dc8c208a4314842724c3597961acc61a4c6f88de055a636c12b02ad31ae287858898d32c9c34885ef0aae183422e83fe98cf0e942ca844898cb0de40bb4c6385fe1752630c6970dde184a58bc3a7162e111262fcb9f088d31761fc8b6d0c19316e37481f4812701d40494c59820e16742234c57826e17241bc82da98ab17241bc862498a718d42f78c478b6a311a628c373189d01a6034800f022d313e2fe861e989b10fc1d38c371545312e34b8656989315643084c478aae1832622c37518291b3e24086ce98871a5c1fe4c418bde16d430646a788660f9c1f183b7074a1a9c5638442987f005408b4c3d87961a7634e8442983f04cc60f4be788f210cc09184b90b6e0bdc36586cd0d4a2b1c1db8be70885193632686e28a771b042c244078a76101c1f84bc385e62f0a61dc3bb081930e61dc83fa986f009c1d84c358b2e30ce2898b60986301d404b46c782721b1a286c0ad0a1930be5b683f8985b0e9c22283f318571a343504c29827e255a5eec3a717ba1112613c3f90afe309632686c88d030f1434083f2984716d4610c5ef0c1d307e14a8102983b13d41d945b19706110a2d6c5b1099a16b260dc09b07f530662fb860e982f13b41d94c15834e0b7a608cc110ba1304e29f820689f300c427c81a0982311741e24c0f87da0fe2606c29305ad302e34883f89813112422681150765301e24b8604980b00bc1d94c038ab20d3c3094be9834e0b5a5d8c55707f12d762f78b3296b717042f346e98046009c22546dd82721b4601d84708d9f12cc25e46c78266007235ec41907e60fe434886888d77121c5f446b78c5e2ec235ac13716b519f609b8b5c852318bc5cc41fb82fe1ef20c6c18d0521062e0c581fa87f712d41fd44478866111a221c4330885183e25b860e82e312e40b84611896e1842306c4b70c19185625b861487ff12d41ff43f9896a0fe21fec4b507f919c633e86708d5f1adc35746ab8d6e1aaa343c6b70d0d1a36363868c88bf1b4422f46b38da21b3a354c6dd0d511a2e36e868a8cc71b7433146ad8dd21ab2336c6e90cd9196e35a865a898f1aec26346b18d7a131a24ec6b109391abe359849c8d5b1ab424e46a98d5e127222fc6a908bd1aae355845e8d4f1a9c22f4c01825605da309c4b70c250bde2db82f697ff124c5e34071832a01c2576c19115d9141e0c8850691a706544694acb8a122b2a2c9c1930b2506860c781a0833f063c0cf43af873e)) (q (ReplayFast.packedGroup 6 0x4b402981508e2711ec1d3859b0e25333e19a8bdc996b05e40bd84a519a532a62da834115f5329e1a08bdc987710ac61d4c8b8b6a17dc2ab8c5c98cb09941c84ba39746182262cc5130842300e1f683b9184d2f762da859715f52f0e2448429097d2eae1d3871c974711ec21086df0dc21acc36285130bb20e342c44b9f866a0cbc42c4b89826e0dd40bd4b5d8b2e0e9c59b8be108852c5e05c856508212b962ab8ab988321612559c42d097e1184232840d095a05d226fc4d90322064c26f8567049515f62be8a7a9387270c40e4aaf8b6a340a552c47f194d2a8623a8b16953711d45ee4a178b72300a4f9c62b16b9274e23f8bc283f7060c0fd475d8c621d724dac5ef1a8909160208244806f00dc668495f80fe34820cdc025033525163218cb49283122c645477d826e31922c8c47918b115be2c8856e8ef704ac5a94779890235223bbc2c9199d1d762fb83350c1d1d660978c9a8c1f16d430747518d8a162239fc43915c91c762cb8713973e110a203c4b10102101a388c5c917110f062da8ba315f100ee01d83cd07811af61f686bc8dff058c0ba46f18256055c5948b808db710ec1d084930b7a11c234fc5990b2e1d622edc0610a550f7e2ce869e85ab165c55b419d8db61baa09dc4190de1032e1cf84e1099e04ec0ce80cb0b5216ac24084b31aba112a065c19d0276137400b84d7002605ac16a80cb0e9218d42ed86fd0e82027c4db86410e9a159c2ab89b485ab04ec0ce83df02761d242ed82d487bf0e7c1d084d7099e122421483df07c214a40338d548bb70e7c2bd85970e890b5609d84cf09ae149c31a839f0af606746b18ab715622a8432085131a961bfc3bd85ef02fe0414300871119361b640978b2716ea1d720cec13b1ac6067432081e1037a0b522bdc4810966112216ac4d709ba159c2678527128a1d343a08557155d07861d184dd0742135c2168ca9081906f61cf83a109ae133c244842f07be0f840328528833b138426b84cf1a3233842d48527033a06f43bb87790b2e18d455b41bd874e1df431a8ab2833b0e7c5518a9b0af618d452687790506145c3a8413b9ac6190c2458485098a1304251813b05aa06742a88c75037a3384216874d0c560e7c0f08d4b154507862ab8740837b358c3a6862b037a0c8c39041bd802e002c048898f01161bf20cec6430916121409d82d50982128c2628415033a06f4214842d03c2165419187210dfa1d1439f808b192907862458643191607843a642d58016138400d84cf023a16bc5d58b3483c317bc31585e50b662d3c30641bd89ba135c50b8566833b190c24584c1094631d46b1874d028f18ac55a413b8c86122c26084a3098a121426e84d71aaa33842168741142e159c3a685571aaa10546b184e10876006c1d084d7099e004c0b5819d0a1e14ac141839b150606f42ed85af058a11c409d82d503da01143848141028e1c4a0dec01b0016046454181bd03c205040a381450e271d1458b873e83c318ac38a41bd873e274c55c8aa502821104389419d9aaa002c26b84cf002617a42f185c1037a0a0c140827b01de1c740ce81b9140225044af81e103b227ca0dec4e1099e16bc16281bd0e3a07d43a2873f0e9a18ac62641bd8016135c00981bd00da06e40e64d6389ba133c2a24d618b7a18fc6924d5f873e138426784870896112408985aa9abb044c6aa477b8eee1dec1488778942f135c2de863f142d356e249864a9ab3052c2384d57874e2a6a654c0b90ad2102a4dec977138e0a9c4de4a1799521872500c55b0aae1d5a4afc95f142e070c5004d558e1205fc37e4945928a1d226a9cd1518e90c5e18b84b09aa310ec1d08a718b9229c26a7c49308760e842e08a71825e11c2533c13705bd27ee53889fb054e299a6a6c2571441352e3bd83a70efd1a0e20e83c90d061622680c0ad07de103229acd010a8a14d430e469f8d3e111a49dc4250b0907360e6893b1a9627bc0ed893e9a9724ec4f34d498966112a6a3c1a706d20b7a6a2c62d164114861b88c4e8a37146c2904d4384ce16126a0c07f0a7e348265ec47f197a2f0a69fc383034e0b7269ec1810f7d34ee0c9820709ba00720f4c4ef03d234e6012819c9a630794698454989a6152269bc1810fd534d642a8861068e2202699c509037134c62828039037134be28481b4983f042460f4d2d807a06ca695c02300d534a601c81b6915300e40d948a5807214140db48a18ab2155c4524885914222a41a688848b2701fc2c94d278a12141a692c4930bd133460a58cd09a4701fc11f82049a43090c10247d586c61f5268fc55d0c210916237861d0c3e142412282d50375167e26a859f11d132a626e8d151952159a68ec173073501d601080e500e93406299854493d700dc0a589ea984718a46114c9588ea3252655c4e909e21782630c0ff00fa0072532c5f7195528762ab8bb10b7231824f6c48700aa04440a843d9804e13b41ec83b2928b144c39f49438b6a340249ec2730ad124ee49d81c103aa251249dc95503862842457c5151019077e28988ae839b07340e981c903be24ea0e6c1cd03b207144a141cd839a24f244dc8010a2a226a4f5c02300d9278e0b484b093bb145440349c381161e424e0c53f040507360e689d683cf2124431828d10ad066e0f3819a937304c4579801c92ef25dc4e089ed056e26e24e0c2b50566) (q (ReplayFast.packedGroup 6 0xe941f143f99246060c3cc884700c60be45098d631ae2047c36c86e50a1e2154348867b163e338c19c839110f20edc1fc4a1385f2377c40849238922173c2d684770b2e060c65389230f1a212c217852f00c6127c509883d0b6e0bbc62f871d020a0e945dc4a13892204bc08f85c917d637c2491cca70306165c2488bad1426019c03189230f39284e17c859708ee358c37186df0d461acc22383bf020a2dea491c2f9124629cc19c8ddf100d248e17c892315160dc430c830f171e2a245138a13045e37d25d6cca703060e1c2e78bad0c8a33843ce4bad83060be408f85971be60cf41c58bad1beb377c4014bad823e0e1c1958df5175a37dc3c34bad8b920db464285511bea2eb26fbc42f04ea29526fac1fd0b920db464285650bfa12446a8812f082a12fc24f84a508e20c6c1de8195053237d420c87969beb018c13a8bfb01f137ce1b682f90b2e29ca6f8c805108a0c0420c8ac68f9f0bbc17c83030f9d37be17e80a29bdb0b6466e4deb88f6144c6ee8cdc9187144c4614ddf8a2a35c2649c3a7177d2b1e1358515158d02961d38513014930461f68dde977f11dc2214ba1832e07d2563cbbf0bb12a6e2e4836d190914462db8301166e1b6436f86e50cce1acc33d82d30ba607241c840a588f6029222dcba1072110ae2db8cf287770eec21583b488a711dc649443784ca161221ac3b91535029622186a1158e1a143668c10814714542e9401f8a860fc2000c41907da12e40ae85f5166e325c36c86e30dbe114c22c845b086a10dc34886ad0d1e1acc2e883fb0aaa154c1f983f50a22028c05286b1003e00026f4c3411845379e2cb8ba29bcb0ee43404de38d8224ea6f0c6c10b11377e20d83fa9bbb0ee41f684210db21b8c37086910d1e1a1c36283fb07ea0f242c4809b0112011412980f09bb7144c4e94dd98b6e2eaa6ebc4c90ad537562408ad29ba712241dd842907c123e62cc88f89ba310941308d689b9f069c6064c67890233ec6d24bcb8116263a125c31104950f163598bcb0bb2319c1e24dcd8b920ddc3124297874a009c14b850f163d02fe1dd80be9b97069c0f643f987da10642bb83f89b93144c6b84d8184e236026e3c2711aa9371622c86a88cab1aa432a4dc387da325a6e0c09b158536fe1d28dbd8b2a15ea6ddc42d0a9d36e608383de9b6f191468c4db58b6e0bbc2ea4d55834e3552338c5f50ce1161e28984210b0d359e20c80a71acd312e20c80a702e2312c6b3449d8d2e1272356c3ed0d221ab422c8c0e89c7134427185aa991f13246474db3899e13842d54db189ae13842e68d489b5f14042934aed83da2bb40fa48f98b2e23e226cc4d109b206440c7852703dd35e62fa8d7898ff0b7c16b85c505412e0e1d883af15aa009c27681f48dcf16d42fb834d0dcd067e2cd8107170631fa016c02d033d35360fc8d4c9b5b132c26685fe9acb10846b243db8b6a183c28a83da9b5728ec6d4c9f1042626126d3cad50af5162e2c585ab099217325c7c1b3036a0104285459f971e167c2bd4da589022b4c60e8778985306dc02082da87670f5c37483b28d73099c045897c83531ae4258404f809e06a2272c1f509ca22e2474c939185122e60fa81ed0a0a23a23e5c7cb060a0bcc45c4c1784da14542c448c38a2a230a3a8c7510dc1077e28a81de971f0f5460b47d388ee2e3a29cc5390a8913a6274852709a615122cfc4eb0b3e16aa3e5c7cb05e21f4a6d1c58d0bfd368626584db0b55367e04f83fa95bb2b746844d9d8b1a17fc2658c88833b17bc0ce4d9b869a29ba6ccc64106c2228a6cbc5b70b6a22ea6cac4cb09b616a20ecca7d13e207644ab49398282051449c4d93839e295a099c2d705be04cc1504d91947629f42bb8a829b1f099c51d4c978bea1b5464b419d833a308a6c6c58f1ae92b762668adc985330a44e24c7988f633ca36ac4b90da913f65ea85d4815b02b463c44c789ee067a0c6c2d105a6063427e84c69b1707f41274d898172103a28cc3bb0e7d031628c83a7052d02fe05f8411018a00726c3c35b1581361636c8b2716e9360e2d689c68ce333740fc8671061530661a68c189b03065c28e4d7f86b6313a6bec08b07e9321e2db8c869af700e40354d79963a35de2cb86009aeb13dc2d54d7388c611946a34d718b32358c6b7c2d90ba535b612f83310ab60e442c386798d8a19e2669c59719a535ae1c88ba10c1135a62ad8d67184a16126b3c55b19dd2c7e2448429163d35965df85d69ac716643044c0d86d230326aec47f0606175a364c68f0d91322e0d38271032e35541ee851c925b0fb41dc8c8a91df16642cb88ee925709c40d386c703fe092248fc91f125615dc4964d55832e07b26a4c3a1087611c25fdc08d011e00722d8c48702162fea14bc4770b61040e14b812902052fb62318bec9a8b06540c882dc88832a2c4e4844114f10ed61f383e109da0ed25bec47716f919be375866f061134863a18745003922be396872b00391a7628988ae8c931a741e244c78c92131a2e9c5d308ae1762681c4210a262a8257dc5b50b322bea5b6c5570c27184c5b68cee99a711dc6694bad8b3611dc1358515175a31fa669c513074e16c62d885d88dab057436a4c65825e31ca1dfc4770b2e110c2ec83a5077d30561bb85c9025e305234cc33318c902fe05f869898cb3374372867b07223194135880099a3) (ReplayFast.packedGroup 6 0x1c4227ac59708fe33c42ec43bf8b2e0294244843308fe17d46bc8c97170a180436683ed02821b8c55285d510d21a8c40585b317d601941df43ff800211fc09185cf0972153c6db8415085e10b443388690a260fb41dc8ddd184e15442ad88310d020e942bd85950c0212542f683ff1b9a213a052c0a50842219a052c0a510cd0ffe23f82f30b6e1aaa1fcc80b1b9e21021dec6b30ba10eae28985d285a31a8c2c8424d8692156c1ff423b80ae03c2079c54b11d10006079800081f711dc65c40f39bd203163758b1d005717bc302400183060fe400080c500561e3c2db82ef01e604140898cc30f3103ce3c78127067212e43c782ef0b6e1bdc37d82a509ea2eb43cc8c7d086611dc2cb8cc30f0e36d438e84fd0a22145407d402b818a123400083f9047600ac082810f02261c0c07982ef10aa21440c6c597144d03ce30c82650642334a015c23b018a12341c385cf02d631dc0c68ce10a5e10bc0318cd1094212cc5758bb719c60f841da84ed000a00ac07986450a5213fc6418c8506e2034a0c6c001018a0fe463b86c3049a08ec18382a509720ef434e861912460ce409385b70d8e1cec39e8873086611dc2cb8d710e3a13f407dc6ab0dae0eac2f985f10cd6063407d82d08d8f11ec6b243bd818a369402a814e84770314246800107f208ec082810f022604241de86c70e0710bc03183b508da2e1a363c61905de215442688510d3311dc5ae4619924616dc661887308f6144c6b243bd84a60e341de89230b6e330c43988611bda2d8a1dec48d085e018c1da80f917760ef404688af19aa348211dc001018a186424683870b9e05ac63b824d09ea1a64670852f085e018c66884a109462bac5db8ce307c20ed42768005005603e407986450a5213fc64186250476034a34cc6c30d3a1a62361c30105de201a34cc9250722248c2cb86770b6e343443944f5891a153c2598779089a13d41d9814e8c330ccc19c884c849b1234129838d0716093430c842f00c62eec07c8bb7011e0ed230cc9230b6e09ac406881108f62eaa126c48d0a9e12cc3bc844d085e13d42ca8c1d0d3a319c1d989ed0ba603c409086cb0d9a026c0688b1d160205c20b2c2d9166d0316000818107f21f1c3dc82ef0b6e06040c18781018a05943e184770b2e33ca0b2c54f090212cc20a842f0d8e1efc1e286c2818b06040c18781018a099419087b2818b094c093833905de16dc3dd815d0bea337412f86d90dbe1ed406886670cda1acc0b882d306162d8c04d81a303ee1efc124824d0c323382000c18307f205940008b93091a2c0c08280c50f3a1e645d485970fa62dfc3c840c5891a32040978b93170e018434c8881102a165c18080c48d3312346408061025e2e1c5c985cf17522b1c296869d10c220441808a7d0d32087c51c400182ca06040c183f90f8e1e042e4800105260db42fe8c850aa21c0c2a787c30b2e1c1c29784a1094a0c8418d853f12be182461d86e10f821b1455c47079bce1efa381c415085e10b43df8bd30f81000638387030f760ccc66e86e30dc21b9435186c50cf60e4418087b10d8e153c3e184770b2e2d7400084430f7e1f041d280651ba51b1e20a842f0b120dde28987be82cb060c1fc838d02ca2e4c246837718ca1b1a1bbcb9306ee1b1e3ce879917522b1a1bbc48d025e2e4c5c383771102165c062437797262ea45638d0282cb06040c1878102ca06043e3818107f21c1438485c904a6097c13287b50f660ddc3634165830209ac3d8410382ca040a65bc06104fe055c0fa81ed025a32da6aac05b1257043c0a746c7834e355416f80570d8e02ac4954ddf809a2fec07a4dd98b2e2cda69fcd3f05b5340e1358810958f12346408b03020a165c3e98b130dbe2cdc02284771a06217408f806310121e442128301158d3726439841710f12eb65d687989ae316dc6da8b630b2e21ca491c92310a9334e4128cd3104131ee67d8090875b0fcc6df860080670eb43748cfb006200ca62fc41718f5300e0d385c906ee0b7a5e9c51318052ee668c85ad151524965e985d28b3f10bc2a743f99772167c1fc81830f1a20fc2a784b3085a14bc4228deb1085167e1fc83870b9e12e45dc818303021edc3c6854f096614bc6db842d082a210c2fe884508f6144c1f683b9184e15442ad882b06e23734642883d08de16cc1778339024e27b4355859f1249302e302849707e52efe36286e097730fe40c181810b320be42a78415177e2ee421784290f1e1e5c2db83391ac635c41f68cf31ad61b6422a857718152ee62cc82f9177235c4289857710a20ce46b54bb9882a166417c8d631ae2144c36c86df10a21e5434886b3085a36d45dc8455181d2efe2a782f9177e10bc3c08d710a2a047c3c34bbf89020be46b885130d3a1e5463287be97730be46e488709747200c134878a878b144c23d86b3078a11745b143f987f22dee1c3832487f30fe45bd8873108e16645d14b7b87f22dec0c087b70f7e166c5d14b7b87f2173c2d6859716f6289c4214b7b994e165c0c1847705f22dec2158922975b11dc3ca8dd90f1d2dee24682f90b2e03141b68b7b0d3a30546328a73067a1e2a5bdc2f91ae1031643b879d018a319440a4a2788420292491ccd310a10fe61fc8923142706043e1492387f2165c0c181810f021edc21782f91ac635c4371850f0a2a1a8c3d88bbf00ca)))) (q (q (ReplayFast.packedGroup 6 0x22c3c04abf80c22afa29ec0bb0a79340e0958d551a06055c0a9843100a204246514c55825e351a25ec489085212f4641469b8d361112257c77d095e31526e7c0b5171137362e0849317fe2b8c2f243f781160fda6bec3ed1af92fc62cb85b517e136de2468b069b170dbc57b469b8d3635e63488c5e989f18f42de8c4e992f2d941b985fd08de325c0bc4be397c618126b8c09b02f100ce08a80329acb122c32184c49ab716f431e8c5097ef190c5fb4d2b8aa21842686c49302bd33f60a78bed07ba34925a4c5e313da143c67e450189d6140429546af8bea10cc2cb86af0dc62cda584c5650c41158e1b284930ac50f7e23a83de8bc313b42f0488b880a15b2444c88906920d2c445488991120d4c45e44f782562d22016c4f700590f4e23883d302ad18962de8b08832b06540c882d68827122c262417d86f6031c31284ab095e104c236817c8d6317042498bff0bca13ac3584d0380ce2b2259ac12902122cd267ecbed0aa604140228aa099b706540c9831a96fb04bc16f815702a600e46954b7181b6252a4b2c0db129d24c64be80df129d243606d80d712611b4609686d08a9313242a448f19b2a1532477c8ef121a16744784937926e037c4b24b258b6a2df21b5c36b16491b1e5b88c188847108c1d386c699a734942758d5a99a3124c2de812b0c7a251c24f84a3094a11c463a840902e91bfe09586fe9973155c20f85ef12761afc659c691164e303c22e860c995b170416d4c9f825e0b6a64ecb2b17fa008c08e4b458a96263a580cb0102f5188e249812f0b8225143218759128e17ac6928bfd15d2127c1e784eb0a020b740f2852a8ac718fc311864b0c3e17a42b184eb16891cee2d7858f0e7528fe6cc84a3128d19be146866f179128de51b8c9d072628fa64eca75146f0e541cc8a36989317bc6244bb3976612bc3be4c97880e189235bc25f0d6d321e1618224969312345a488ec807f123409b85c906f21df45f788ed15e612a425f8471080600fa591c5c1164531f619d862d18e230f43754043808606da637c6eb18d32c743994c6185c60e42626c12d00a62b2257fcaff179130f658e8be6987712cc61ac6e91b4930be2f7862b0c1930a601c83dd0a5a01bc6958b35025e34c21eac3d5075d17ae24684c4837317ac0dc804108e130760c1879b000318dc0004be78c5a00aa5e9c62b12752f161b18cda976f0ff406b83f4975b1bac58e8cdc9757097c6b44ba5969e31c25c9c0c7171102de21680b6815f04b4057817496db053c1d9854e957710645b642c185822aea5b5c00f002a033207fc0ff02d1111e31a84468cab2ae41f68654831f063c0c881ec888f16642234b5d83ea07bc01c81ba96932bac0bb4b3b825618fc2de8b489603124c575c15702a600d40118c6095b301fc1004ad398ee018456c81ec887b10f421c811c958f163c14e4ab982ba049c1a28170805b0b240164483800a0332019c483006515062a08206941f0b940d2828d141d2ace2e08d46940b190468c49ed892617920e4c9e513de07244ec49bb93760ac44fa47cf8a16327203dc3870f9e01ea4e6c9d515160acc502495f81fe045a492c33f1965248e2928067163d02de05b8ab309421294206846d02e923b6095817a91d717f430e48db89aa06ea0afcba502be1bc23ecc48b0c7a13022a1c54304091cf631a8a268e770b5c26a85c518511cde09785c11a891cce31c8cdc888b11d422247078c5631a237dc47518691bde1e18c4c8daf105c61746cb8b7233f2363c47518791b0e2fa86068d63163c2d7433d86720cf446d451b8a3607d2027c279009d1aae1a98c228d4f14541368b3a887710ec65640a38602028a34ac5130afd1a1617c8b6a8d03098449d466b8b920d84311465b84f202c407843e18cb205c21dac14f02ae11b41da802f07c1186628a8bc48be704a40848150892b155c434445f88422ec42ab83ed07721a5462e849508bd1146226845109062b522f8c2630b1117665fd80f08bab1234632455585de0c0c3dc455388c631ba294c3691b150cce199834110c902ae055807701e1040e084810281030204078451186720d0442c44ff85de0be441e42e1832a064417044f584ea03c2229c26b0a2a249220ec27f01ed0eee42581071101061e2168d00814b00040528453030e165c1dd8a2709e90eee2cb884f00c610bc23b8433091a12e409385b70d4e107428783ba89eb0004433445388a606340c3c187000221aa223c4471bdd114e052800108a513ce670886688a704bc5c38866888f1b3458e8d62883b018c2e8850f170e11b467143c78772105c1e343ff8d0a0f22052c0a500021ef20c3c54f085e00040c3847b10cd061e00080a5030d0ea625984810226327c6d241878a9e1054217842d07fe035439b873310ce21a428983ed0772377461386810c0215542a983a90be21ac432d818687ff12042ca859915a615ec1d283ff022623ac1df88ec87ff1f643ed83bf88f6144c1f68de48777114c36583a50d4a0edc1f0429789e613c4224424d8b32321a0cfc41d0772029c12640a588fe00042e783ff10d6165c0528ce10a5e191424f83bf033e050464c8446833f04f42cb80a5085e122423f85cf09ea21042d6811b020e067c4e6880b0832019443483bb052e374a27ac85b0b2e0294217848909ea143c28a880b00ca2f9c1f3884f08da) (q (ReplayFast.packedGroup 6 0x1d743758b1d0c620e7c005801b002e004c6678af91b7a34823bbc63501490aae3bc87770af5067e0ae819e85530aa44bb82ab055e26ea4ccc9a5135a0b3c4cc4d5382ba1c620b4cd530e3205a439c864316ce1d343a084dd09ae133c2b3854519d318ac6744d5382d2032c39c477f8aae31620b4cd5302d21c2236dc00b0036005c00988ae82d31b6c38c874107da05a421986d50db21cca0b4c30709ba138431c8df30c7a17fc3bf84b302d11dfe5f3877e9be7002c00d80170026348425989469bd310cc1d386d51bcf1a241f946db9aa61c2436d8740979b0bac5e646db8db618e46a78de717ce1d826f3cde718de2f226f3c74d0db704ac36d4db9830a1bf26a9cd531b711bb609286ed1791374e2fb85570c2136e60c08db89b8b1d8409b89f49b73002c00d801700261c643a6848b121622bc6b8cc6f1369354e6a981810e31354e31e87d90c4a128c1bd8d529a930e7c005801b0ef215ec2d2811693eb17046a449bd88f236e20b2c0fb0b2e0592156c5a5055910ee0b1843a8f4b12cc6af42ad890e1e92154c977137a0aa415689f49a93122c6a4490b8b8204dc6a448df9216156c46f4cc5863e152a62cc3b9074e1af2364c3ed08321b241fe86930d221a2c35f83f501c21612364c0d701ba24ec36483f4883b18d462c421780ca10720d0c2170341063631a818c92e70414222465188ea1944222448390660e9c41b4003823a000c241496d92f225b4106897287f7022c3c543c787720e9c1f683c70cfe0fea609c62905e62fc25c8c113172115be1af8363105a0d641b18367065a20ec417862b175a31c2128c0b517e61f54672827b04a212a40b0846508de06e42698509040e093a128c0b517e61f5413d824904a20584609429f8ade0a7a656c4a517ed303e0958abe9777155c6594b51868e16e44918bc89663042400e80bb16a119e633c85848383070451c4a1186ea13da35bc427067e1ada491ccc5024a0a3459847a58226113a3d1cc9d053232b23d0c37b016a23b232fc3b9082e097c2ad8587184a303a32ac5a51ba913f664683af09da178a16ac23d050908c641084fd0caa0b5440f823103061fac5d38b111b1620a440d881704ba108c50b850d8ab21bbc362893a84630b5421182310e421c7c3c4842f19c22eec03180a504a6209c31e8bfd1052206c2f78b1b0dde1b14572850d104508c616a87eb174e2bdc37f8b111b160cb404d8817177a207c12f84230f4a1e842dc8559124a2aec37787a30cbe10a411885eb034a191449188008a1b14345088dd297cf10642f78be7194b155c65986d885ab0ed416a878898bb17bc2da841907da314c2ab8ca518b90b561da80950a96108c2128d711046335c4148641140a2c2c18e8825104e16b416a4d718a96371232ac82109fa19541934cd78bde35c232ac54b084619541da809519ae207441484250bea35c44118dc5885217ac4c580e10732294a6b8c42507da155c65c8cb301c21a241fa4d3787ba178a66bc789076b167c1da4cd399ae33721dac48d085e018c1da46558c822d9c5028bf919c217ac25184291b321e2440e87eb104a208c40d85f50972027c0ae84330ca932966e286ea9683190c2468cd30c951c1e38386d889fb208427e87b28d530bbc215c4770b2e10aa27ec4fd103e1aa42978de68d5313f4354402980522d0408c46a9903e34dc40f854b0d5212ec0c28789016e3294411863d0832209c1818a7a994b20a405b88230832155c555856d17e60c9a354cce11bcd13f627e882088b30fb42da85ef096e310462e86eb0dde1164354869702b635c46774c43847a0e6a27ecca516ce20a43d984230a9613f44138d650c8610bc2148789012a208c65c80e1131d13f65b388290bde108c23f85b5188612942598b2f104a206c2cb82f309f9310e2da85ef0912108c5e184bf0a5e208c20a878901b3314c1f68557027632e437780d9188532963f587b3084637a44138df30f1233842cf8641104a20a42cb8291033a32941a6831d103937ce0bf87b29bd3190c6708de899d3155c55a44238c6a108a36bc5ef0b720d3c36b4c45826e1704622442399d218ac2114ce999d218ac46b4df188521b3a6ebcd2d186e053a674c60b084618d44134adf885a17aa3e7c5331bae2b7a329cad70f9d192623a83a7082e0ee43244423884618e440f44239be2108c4148627082610544a384a3161635845b386251b3231d428783650aa2205c66987890fd6207440d809d04c22ae4329858299a7104c6b08947094631d43128365160a16f46698d1919c210b4295856b18ee136c16385ae884737c42ca848b0c4e104c26084a3105216f45858b670c4a36642f4832d06ca205c3d9850f0c4e34643f5881d19d220940ae8c4b104610a421688210f1201242114df1928220a20acc159063537b616e88a583ca22925bcc12716f1163e1ab839a8583163c1604d1786ba34a25c3c4d50b960a8615082da80d3008c0344a1180c62e1c626814f0252345a332c59d020e1644173866483a728440e98a068ac716f42b14d2f89461f62253cd2f171e129c63a4d2d805e0ec2652cca510312de6146815d16f106d60da8d2d0366135c00183e882d3005c00d8169087537ae0bf87989bd305fc3c446518ca205226f3c1850f1132960838824804f009c6524de581161e6a6eec5990f19068616281a09a8f) (ReplayFast.packedGroup 6 0x28142c888488bdb032435d88410c82212441e82f3140a164642385970b5a18d454540c98e162d9c09e85fd0e1a046c2d680c910c6166c43040c98e1a16b409e811b0e1603242c8859b0ff5164625186690b22166c6f5459185fe1664320852f19d6271c083885510e621e433585510839032638685ed10fe032466385908e1b2814385c5fd06491c26083886a8b370bfc083859b138d1bd637a8b5e89db13b427584488e03165c42346fb8b7a122c4a086f589d617a236dc1810f891aee2fe8b7a84f3018413c81f48d5b2f3c638469f8ea21cca281c42d0a050f5627683d48d0b206c41483510fd518ce0f780c11001189607780ed044917861eb8c36841f26141078a248b7f16fc109820f13c116fe4b7820d12e900b656a802d089115a626484cb0ad10c661d3887e8193167443f4015801e0054064431786320c5a2d4c96d0b52279410789de8b53084c1088a1e875f0ebc64685e08b27165c64945798c5632e2229c63b08a511ce31784728a8b18bc38445438c5e311a28dc48118751396319892489c318f431241e18c523102042c1e10015007e042801e89bb02142a144d3847e141c2698d2289af146c272445f896e117a267cc65196d114e1808452896b12d43564473883224b222cc4770e39112e31a86fa886f18e421b444188fe318a1cfc6370d090e2e0508dd0833b18a40ce42478c6e2e520eec6351ac5028e31d80a283af12cc63341d3859e29a2020c1bb00822b5a0e5c5790c11072628281e51a2e34c20e3c5bf0a0a34920e2c021012507061238d26837f02d456c40c1837e03040e481c70396279a0dfc1bf03a6073c0eb8a08837f27644eb81dd13b503060df81c50381004e0c98131002e34ec100801301820fa200bc193000a005c03f83e882f32b64100816102f104fe09f89c68487106c6be41bd8486164a0d2c13718fd05f640281a51079056e31c833f1891034e2b2817c8197124c636401b823a007409686ba8017006c39c800b0002034a00dc0cb0017056c38c8b110e82034c38c844b08e611942e781bd07162d9c1ac87010c6a002c38a839f0de9002e005801b002e004c457847f0016006c00b801305e61d3469085570b2e2aba1cfc557083611621c5c38b0e7106f61c5874101a61c64225847308de173c0de8bf31a2a2cfc500839f083a1daa1cfc5cf0016138400d84cf0e4a16a408c831d0d3e0e7c544870d05d21c2a1cfc69f151205044e8438b81a6112c36d838b0c6e0e1c2e78645073e002c270801b099e346408c87450b5211021c5c71908e611bc0b184dd09ae133c1b98c8502f215ac2a2823d07130e2c1c4838d14890e2e51d838b14dd11ce38c8b6508e51b6e18182ef0e1911ce38c844b01a6173c6d8847309021b6c5a987dd0e1e1d6c3b88775065a304a36dc0d30b9e1c646d8848108e6112c3ee832d0c6e1b6c3af870d0ec20c0c5f846db865a1d3417786370016006c00b801317e23482225c71901a6173c095815b0896123436d444b8e322e9c0adc15b0e610b2622482c908951c965a984650e030c74227c39f0016006c08b8db3089d1b6e5888db08ae315c459f46cb98a215c62378b64828f0cfc5ee40d3828e1c6406580d30e710e162518bf681a71d240698d4f12ed034e36d815b0e62034c3a4838508770dc462743858e9a18b45f3874081a71c9400984d70376005c0a380d306720e1c3a084e10036029c1c282a306fa26844cb82cf134d0e163a080a7070e1d2426e84d7070a16f431e856b11d50e1600984d7002e051c069874109ba15c41c289430e9905a6045898a828f10ec0a3815b0e6205a44d2443b828e1d243a084dd09ae133c39c8b670c86159c2a2843b19d21c0221dc73916ce1d343a082cb8c56335a0a3c7490596056c0a3843b0eea356c3b2443b899e13742a2815b0e820e7c26b8b670c861d9c2b38ce1135a2fcc5008a9e828f056c3a084dd09ae182c2b384cf09ba151421d8bf30eca155c0a3443b8832133c26e85450aae1b2c21d81470ec91b2e3aa81478c86051a21dc4cf09ba122c2a2890b087610bc555443b8e5a0d3c21d85ef0d9510ee3b58359152d0b2e0ad874105961cc45f985570e4a18b42f7841904be32cc35f8ae48597056c165873119ca1d22165c74902b61d0426e84d7099e004c3b38dc50596159c5f981bb083218e42a287571402097c19b8ab5155635a450c8a97097608b421d8319145533965f98ce49367029c2ad89b29b73022c4b345298aa214a2306c5570b7218326a9c5170791352e2de852099eb09ec2c74ce58b7a345459f49af82c633d24a1c55d069e26ba0b4c01700261bfc6c580cc82b705a40ad87488e1317dc623415b8c6a056c3a0800b0036005c00987091a422814685874c8e133394384843f09c205a426785a90b2e17d4005801b19ca046423b815b0e82352c6a986410e9a155c0a089429aa713742678545156d352e2cb829113aa19043a64ce582b610cc3a0859719ca2d9c6e1871899cb1d3414881050196326c09587188ebb04ac67246af8116108a2d5c59717ad056e6a587390e8216ac31d8477096a002c00d801700260fb43ae8597166e1abc3a686df02b6354c3598db50efa22ba2d5c1690e8a0e7c2bd877909c2133c16385aa9a9705a43a44cd3826e300a4ddc5f5096a0fb466949ad9a32352a4d2cdb90e1125de0c087088ebb))) (q (ReplayFast.packedGroup 6 0xa942dd83970a9e10b45028d1909020e6421e8c6505ca0bfc3f187e50a261074558855b0f9a0d7413b8d8d17d110f62cf84b31a32153c2428a05054a0e5c2dd81490732166421682e505fa20520ecc51314f902ae0a485990b3e121425982a50b760e5c2a7842d1a32189c5028481087202ac01684d5087a03bc0ec84d50b3223146cb8c78887b135421e8a8489ab0bf417488ba887b0a946d08c8f0b16159c0dc80c111760ba46c840ab8292167c24284b3054a16ec1d08397140a02142a7842d090210e4141843d0ad231cc030801b025a07d40f98ad50b2215ec26a858d015515a63f187d70a260ba453e443d8b320a9417f82e5950a368464785671b2105262a7842d140a12cc2cf8485054a05242c884d509b6159c56a857b0b1a12041cb85bb087a240c17282830742021421c8d9105ce1f9c6398061003604b40f980ab815606ea0a4c59f09661214502854f054a0e5c2dd842d123210f448182e5050624540fa80450a36018408287e708fa0b9c09281491b22193c2a88d7885cb2454464851705ca29f221ec485140a153c216891907da167c48a83b9096616ec1cb84151a32189c240843d119200b428b8c2713fe15442ad88e504f6295c0e78d90887b167c24284b30b760e841cb8a05010a153c21684810872319421e82830ad207d444b86898dd219f22ddc4b30902324427687148ad30a0c48c827703ea15b447280e9136514362f787548a0f12142a7842d082a3464313887b075b155c2f783ed19661a2436c83ac8a0b0d346e944eb88fa012c6a94467803e12c2080c1011baa146c45c41018966120421c8101000e1ba445c870a82032d0c08b895f040a04041ca831502b2070221ecad5006216443bc83a38af6136c2c681c0805b00c401684c708a1006e6398c770252044400d43a189a2138c38a439789022b7414b871486cf1b7c0ee4151891a0542115c7090f79008607b802101e908a6114899b045a281a114c22904562652108ca25130a08444f842b9887233ec57342b792d625c215ac4a1094a021a159c3a10746102c0054019811e03c2004c009003204720e4c1c905b905360a6843d1ab1094605d83e88477373c12880b504750aa60d381a4853b04bc5f481a718fe0b7c0808bec84e709cc522408384022b640418174841f083c51d420d841a280a14dc9cd05360ad415b89be8537272415c89f684e727e41068a2883a7124c5af41c18bda257c66c41778a0a34a40bb41b58a2e2f020bbc12f17fa2b242964139895e07040bd41338226053a00ac323002a05dc1ad813304e60a0413e82530f0e04e43f48815100614344f94177850209f43c3827d002a0e5c0998273100a1fa468c88111012200c2fa859d013a181c36c80d1164e2ae44f9880706c22052099c015072e09cc140827d1a3204cc2f58947025612342528c9b02ea055c0018023006a10a40354133802a0d6413e880904fa00541af8367026615bc19687b1100e20542dc85590bee248c30a41398c562052099c27d002a0d9c45a835906be15bc140879f0c56156445685f7065a22ac2dc86150dde1b14129893a802b0e64139827d04a6082c18f821b002a05dc283880502661d8409c862b0c6a2322099c133114504e651b89fd02720ad41598a9915d2272a0bbc38702ee0a743a788ab116618d44568751068604c40da8a37142a0a6c0e9429d9a3216b414e875110250a7668c81310eb60a6c08d82a882ef2264453889f05d2166431a8bb8802b09cc13e8177002a200a0bbc5c11a32122c4a286f50e75005613e828104e60c7c3af8539043613ac231846f08ce16ec5c7829d02ee205468c8413002a046c4028767055215a42d74015902a326c0ab8023023a003c00a806b085215b43b888a113f505de656817689d709f4139831f0ebe14e410d8d19091617a42f284eb0b5e135426d893d158e1dac40a47718f3e22ac4438559013a26623b5c8050ecf15644fd475f8a72200c3af85c10a0e2224099861e8a0f04c409b817b034a2e1c2834761911222123afc75f06960d0c45d475f916e0d3c45e475b980212944a345398b7a032430f41db89e214e20e8c1d103aa076c4f341d1947207444f744c3897e130c24586448eaf04ac5808c008ea31d444024755969e2dd23a8c809100e19a43f444ef80c20a0c56981ed09de07ca001cb6b000503fe5d68bc880fb12a407f807700fa03c23a0c0610e6312346364499884a12620a8c12b02a116fe2b78c0089bb30bc5d7857e840b16fc4f48a21042225f207dc5ef0c5a0c0c2da859717aa03ea0b3c20509ba080c0b384b083532af40d44725900e0c0442b471d84b20e4238ac57b180a3752387c6390c111c3603f80cc8bf71014218449b8f6a156c3e0418b8a6208bc0c544998932126c5f183f4889b169c22645f9885a3622150c5f90bf62ce45b74139946e27f41538a68826717e42fe85c9026619ac28481b7001e04e4150470b8902341235dc6d90c0d06b60d682de8bdb001461f45919aea369a064c70b0192128c32089470b221f643e245918c6a1c2c32084a3128e03243db85fd0f762d9c3d786690f7219ac1b085990b9e28142d68a99069205bc3da8c43136d032669786bb0bf217f4064883f108221243208b670fde17b42e483610b220c140998805034e20ac1a48d190b5a211c2cb8cec8b231aec06488410c82) (q (ReplayFast.packedGroup 6 0x11fc18283da812f20443e188730842145c04b8879085a35942968aa6812f10846b3867f09d500861788881004221cc670864310fe025c41b8353033a166418e8846812f00844398ce10c8621fc29784a1085e0bc4440862b09720d5c5da831f10f2152c20c8c5d02da2a42010c2f1110218ac3e181230842008441b855913e61bbc34b86c51ace1a5443c887f085a3592010c4210f8611f417888810c560d5c2c7864310fe144c2da845f09ba21e42a8842d017217e412780f500420fbc0fe8096801b00343fd815d0f86048c0e6827b050220dc41283490ce2312c313863510f221fc2168412801b1fec0dc87fb02ba12e40068ce10a5e189c32086430942220443f834d18ba073c6e08878801b1f0c091887308420d6441b819f10f210b46b2887f0c6a144c0068641110216d42ac84dc86b321cc21087c306b221e421680b91aca03d443f86350a2600343208881069a07441ae822315210d661ac839b0c82190c440847310fd0d66196835d06ca2154440862b14390d561ac87dd08ca26bc262831781d63472188c8e30aae156447042f18c820bc2183c42909890756585864119c2075431a891083ab2c2c57782f10506075443f42f186b60e6a172c363018e32d2164c41b096909e62de8cab0a69080e320866b06c2080c670855104a60a0c461858084ef152c04a898e840719041cd41ef8ab21a020e6c1cd0f31077e063817a806f0d7c0ca8036837306e43cc41d58f9614b44618a8083a321fc42a88730a2632f20e7c7c30ff606fc091815d07c107363e1817f0ff506fe4408c1910fd06e60bf87c28253009433e40718eba20dc42a87430e8a0c1c58a80cb1a1a303c4238071102222a45074117826202ec0bd410d80c6176a080c33b067e236203ec36900f902ae299822481030d5403ec12f16461e8a036c0c7001500ee1a6815d0bee19ba01bc48d190219f40118758805b06143cc401b80c231b2007c2f50721003655484e91559001e2cf8481096600dc00381170059001e68c83990b3e121425980370902003400780050dd233ec07880070966006c18f8323072e3684112823f0411006e296854b09a60814400889b03a225344aa81cf127d001e2598481001e1ba467d80f1000e00342cf8485006e14b4055854f085a281468c8439072a00ec2a58633040a007c036831d0622006a036c007000a15040df89e2807734641ca8a05090a0c7c19188d300370b5c2598397003500be00f8316803714b468c8627090210e4647858b025206e40e688b31a1622c2007c59f1b4a003400d84b30a9e10b42428439001e00bc6d08278805f167c6d282c70019003e2a7842d140a12cc265800d0b4e13c4266859f1b4a006c05584151a32189c007400d89662814042854f085a12042cf84391baa112438a802f09961344006803b00da0c746d6810100fa12c41f88077010104061af8bda80db12040068a050966167c38a84c9099a11241d28485006e14b421c85cd037207342cf8485006e153c2168415140a204c03688c5077e231a036c037090a204c2a7842d1a16203a01dc4810966167c38a8297099a132c2248dd5005e006c055854f085a105468c8627140a003e21c81c10bfe0c7c1728b43062a0812006c54f085a2814259859f0e2a1324265848109a213342248dd5005e00dc00d8085090a27ac036803b159a003400785cd07e219f46828439063a36b44f1403789662814042854f085a1214240859f08720a0c26c8101022e077c13b8dd50e2a043426484cb099a13b40fa80ed19f200dc18e851d0646153c20a8d190c4e28142a58203040a075201bc28303de2d74178803702c21f5213bc1170b4e0ecc45c41df82021de4163857a83ab20a41d68822822f2b5416441018b3e12cc24282830036153c2168481087216ec0a48da503be045c2cf8481096602ac14184850b7605246d283970036153c216843903aa09dc2f6895f02020c7c312801f15b60822080c4b3090a0e5c2a784151a32189c502832902020b9646683ad1195045e2cf848109660a0c24285bb0292369400d8a050a9e10b421c81d503de0b9417880fd022d0bc6329850b0b990b9624084b30292369421c84cd09b61c5413ccc89038107562a7859f090212cc14184850b7605246d2801b085a10e40ea41df83ea075656a83a30b21006e24284810b3e0ea42dd801b0b3e121450284b31a32189c2a7842d01560ea41cb85bb090200b4094841503aa0eb447a41d58b3e121450284b31a32189c2a7842d01560ea41cb85bb090200b409481df1a1622c453e82f111ce32044ff80ef1b2504a647d88f719be23cc45a847b14fa27fc0e781d50d05006e1418c6518e6018400d812d03ea07cc46d8590811b0ffc369401b84f6167c24284b30b760e845028085090231cc030812904f2052432d801b15aa023415541498062316a055c54f085a105468c86270b3e02ac2f785070b3216d40a482e505fa0eb430088c10dbe11ec28983bc85cb167c0a480ab0a0e153c21684151a32189c2cc85ef096612041d686010dbe1acc1e28def1181052605585070b32167c24284b3054a16ec1cb854f085a281414182e50156141c2cc854f085a105468c86270902167c17f82e9083a144c6858148883b16d42f784dd0aae180436f86b30ba211ec0a4c90118ca1f82055c0ab029216642cf84850966) (ReplayFast.packedGroup 6 0x2be2468bbd016e04ac63680af02ea01141c2809b0ede1da41d1876c8a6b106465945339792233c60c888c8a4f1de424084b316d90efe28e8798852f0a5c1df451d8bde26f2109c21313e1071e0e38dcc8a172f842c9424f8a262f5a124c1ff049e34cc1244077887201da0e4c12f0b8232041a486b103922ffa283c42d098513e62ac855711b90d86130836089e317bc2fa890689df10642ab84eb99662d321d6c4190759106e06383e485532c4419240a18aba106c0508612847f0d8c15440318b8a08fc684803089d30d8c5e280c71a1d121e2438d5f15d513962f78ba489bb145400a44d78bde2d3c61041ad8b9606b220ec369083913562878d5c89a716dc17785d6899f2e0c53c44cd884e0f12036c375032a01b20a8cc371a5a0542036c8ed00da13da07bcddf01ed1326180871c892318ec30c8acf17990bc64a385eb094a0bc2225cb1d096106660cc8dca83af109c22541d583aa251a08bc25f09ca0cfc5e7406980d2146a048c481096633ec04885ed03ad00fe097803f06f2045a159c419099107de1a282b2807f057c01f41c58bfa07da072c0e5038908f6006886a81d708f40758b8a8037006c681418f831e135a1e9c49107a5132631c8baa82cb18dc0b244b58c5a2f9a159c5f516f107960f28c28817f0acc05f44b18c6e3762249c63b0cbd12162fa84738dbe1812237c03308610fce60383f280ef01dc63d42ab89f20aaa1d9c3b30ef111ae0958b9085430dec150445f857a0afc6ea444982c6325a21ec4ed0a4d00c667d803104490fc61f683f085430a845b9441d97d235cc68343f38d162c741f98dbf0e1d102613585170d3d0ffe13f85d887b3065c57642ad8926169408982ad029e2fb41ec43f1882e30e20d7c12b13ea1cdc50841158b8204dc1ba82e10b4a06bc08a8dd487df1a4460843d987b2179a1f0c5a5181213b45ad43db88720a5c33041938322064c12441af826e06ba1e3c5c115e906be2e081ae877f14dc2a343bd83aa12fa1d1c475082e0f1a1c2c12b165202dc0058b81003a043c0a843618ab229821afc2e3179d0a562e08c9e8087010c16e41af86ea0b6c16f8295035e14f20bbc2dd0bce07940bb435d8b823152021c4710a16010a1accaff17990d5e34383ca869f179457185e88693170409786b105b50c2e2468d51025e17246a2837909ed0bc6246812b1695036624680d885cb10fc2ce8d82851704dc38840e781ce0f92141c5c906f2299a140c37b050204c4005825085030dec06980c708de05ea101c46308ca2d1a0fecb3f06e611bc5ce41f786e6058c18d41ef8c7a1bea0f6cb2b06f90756252817483a32efc2c241cf8c4a07b20e6c4db0ad506fe2d1894081873284061801c82bf12341bc8b2d0efa12bc476852f09521024538404f832e31dc030804f1aaa04240af41b9866e16646b5419f8cf20e420b6c5150d3d057e5fd865a8103031c67f8ac280e3143c5d0403786e210b42b28b1708d63212010c5850d7e1b043488b1d180e0ff2006c03700421fec006877b10c21d143a1875706be01c43cc8b3b110221542dc85f70ade0cb42ac82610c2a1bbc3628bd2806f21fc01b88550c6a003401087fb0ef621843a18745091a2d9c4408d35033a2f242cc86ef108e1b140af84f70f3207bc2b74037801a00843fd8745006d008601081b916162204315816d0f321094040819f10a90206040800c82db00840dc8b0b110218ac0b641b9804221840dc8799037e21540e688810c5614320e6c425001a1d0c3a2863f0ac6358441b850f013a098455c86570d8a160c2a8838518e906fe311800c8373218401081b910aa06fc440862b175a2dd20dfcb41001906e600686230041067e5ba83510dde1b140cf8ccd106d067e1ab831f0f3220942a580950116261a010c19f037221fc31a8799063e33144128021012a022c133839912f906e60cf887f0c6a003418e831f198a211c2d688250b32111c5428ab710220ba41cc84ef10aa29740d38257106d067e430887f0c6a067c3cc81b910aa0d1433488470f320c8c412854b004202540458395130d06e621285f502ba21fc31a800d0c0a1b64370866d164e1b140df836115fa0a2c1848349106e305460b8810833f21840cf885510fe19a442383450bea057431a83230c0a20942a586d90ce203443368b27106e2ae418581bf04f6026c0fb8365049e249c2b289bb10f1067e2fa887f0c6a181436c86e1164e1b1410181be82db35943218b0b085a33d4188856d198a2ad209dc055125503660cb84ce812f0d94584400d801a2d9c440862b012e26bc588809b10aa16e409d88370ab2285c1a786ef15761b1443c80b701b104ee0068b671102025c58888550b72058c2f7862b17e62f143cc831f10f22094045813a812f00345b388810c56218404b8837175a299206cc6810f31025e430800d16ce220431580970f32067c0b6864310fe036443c8bc5094a2f0a06cc5b5084a17bc31580d882db00345b388810c56025c0b68798833f00345b388810c561f0c439819f0c8621fc0e8847319ee2e220cfc799001a2d9c440862b02db0b9466b8878812f00345b38881016e1f546e78879094a215469a852f143a21ca006c7fb001a06e2010c799104a022c13b400d801a21843fd87c3004209ec1408283106e152c4088097078633840ea86270c86220443f85ef06a6))))) (q (q (q (ReplayFast.packedGroup 6 0xaf416d433b86820cec3f842a9870e0aa2288c1830ffd10d6132826f0f110ffe3cb81830ff10fc6135826f0f0d0f8631e83870c4e0f8404280f1064a0cac0c383370e96212c3ff81810f8e2ff4288885905c610d441d82750a0621f420c85290cea1a4c5e6881518ee2afc09680fd07fe2fec04d80f907e210bc43b4529963a0fcc341443584be0e446b586730b3a1a444408d671b7621f219bc02b096a1b64593815b136a0cdc42986b510590cde01586d9164e056c25a85ef066e2ff43d787c10f6a0d0405c82750a52184219bc02b0db22c9c0ad84b50cf1061e05b8b1117e60f9c425887d0a7e216441d841905c6097c19b819e81e3021424580f10b4a1d2c3ff81810f8e154c2f982ad02ae053c440846d025a041408782c70e0600742f388770a1e108421a818710f916962f7802b096a1b64593815b136a169436987f110a620b41a0842d017234ac20746d3891632043d787c10f6a0d0421680b90c221b4c2a8829306d22e6c20846d3870e0c9c35ac2750a05169601586d9164e26d42d281810fe1169601586d9164e056c25a86b107b230340c085a50ff208e411b836e87b31b64593815b07b11ac61c383270cf30f6413a85a58302140c3fc43d983021fb2078c731016e0f9c3e3887d07da10640e8885905da03c41908bf30a9614fc2b68a8281e321641c3832710ca171439986e30dca1a3c33d83f5179a0e44044881504a613d41ec80f083a302dc43e84191622373c432883b0a7e1ccc12f81d087cf02dc01584b50db22c9c0ad89b5106a373c42943e1891618f4313867907c216941f380d981b21ffa1f3c3e70f0200ac36c8b27136a32043c743e787ce00ac33fc6d9164e26d432ac1830fe10f9e137802b084a1b8436285890a1e2d6c1638bdf07cd169624587310f8e1e04015842504de1b643708b270d8a056c4da85890f6a1ee428783750b8204dc5878b5a87c30e1c09e82070c7a18fc33c863d0c4e077e2f781df030a1e3c1f08604891f06143c8878f0e660f8658e869483bf0dac09b81850f221ccc25a86d90f2e2c9c0ad878b06ea077a08ac1370b82122c21c865507c2169408a82bd091e010a33cc63d070e189c19286790cfe1ac458e86810d051ac6375869701961f1a34bc15b136a2c443dc8d8b105919fe313863d070e0c9433c86970d062c7433f46978c4e18f41c383250cf21a0433fc695162219fa34ac6eb136a18fa33fc1850f1d19e633c86830dc61b8435186c50cfe1ffc3f787850ff612d413784250b3a1fe42c48b770a1e2c7c3fb468380561c3c425859d110119e633c86810dd619fc3ff87af0bde2c845fe87f08cff19fc1f34681963a0fcc01584250f3919fe5fe81830cfb1e74286878e87e72c741f94679870e19c609e82068cdf156c62c466b8a26108434f46618dca0bbc1978bd088b73374197845a8623244c46a8917062209942c28c2518bd197e4ab80df1309119e3458b1d18150c5618a84668bbf155c20f8d4286bf26d419d835e89eb02d427a41f38bbe07ca32dc87b10ae2e4c41c40d983061e72027c04f01b10dbe216840e822f0e1c3ce878f022e0cec537836f0b1d00661408275016a006232bcb1f0ff1194e3d7864f870e02941034169884a05a226ac1810ffd0f9e1c3820685b30edc22e84d507cd0556420823d05b22e64174810502aa04bc427439f8a162be2123c5ef0b6a091c1cf463f830a1e72319c7c30c662f74588833b0f7118ce3e18ccf0f75188e3d780fb0ff50b662f78b2505b235da30ac59310cd184e00087ae8abb11fc434884f08de15741798aae8c03060c3fe45ff8f3606143e245ed8f3a17b43c0440f881e10422f6c0fb0f31103e207846117c9051e419887710ea051c43945db8b2e11dc1e042418a12090457845d99a3216b204cc6370c5a220a017c7c7009221da00fc01f005e026212dc803102a203440786d7100d096612d8ba304ba09643c345d78f1e0ba43c6425b9062202c12d87928ba300043c245cd90da18a4437424785b2091a2e5c86f109e21a450e8866892b125443745c58b8a2e7c432833b1099171642d886f068e213a2d5c4a509460dec5b4453d830a1e421a1c3430b5620bc197882c8687216c4188343109d0cfe29e85c506620cfc43245c5905e0cd441d45ab86620cdc42645a78b4e20c4137878a8b4f098412f87928b2310942108794860f1224183458f90621ed40c2878a83ab04ac0ea456390da158c3de458d8226146a2b7c877082e21f2053c56f0f2e029c3c5456f813a027c41a45698fee0e9c3fd437786ee1f122b3c7fd0a261fda2b1c17f014a1e4a2a3c3a710b915062ab887a8a7f20ec2ad887c84130e9c43b409981320822199c33310b60d34437453d9062216c1a5886e8a6f1e4c04f88688747094c1d144dd82ba26ea237c86d0b2e08f2228c4b510f50e8e26e8588870b1e6c0bf87c485af165c6b7423b83061e02103c1950fea1e140c287ae832b07ec09dc79303021e0208cc79d0ab21e2a07ac7b50ab21f1a03fc13705ae065435a803d02f5004e6ca8da3040e06a403f84bb01e90016003831d04160b0c002813b11da004c6188204800b04c410581190052001411d8201040905e616282c308a1005e0bc80170a7e004c274846e856b16d42f785aa802f005c10340af855a040c0b180ae8167128405980ad003a2fec07b82150569) (q (ReplayFast.packedGroup 6 0x1c00685db10ca17d42158b8510b2041435a80f30f8d0ae63208399072a001431382b881b725244bc80db19f6024c4cd42b986460ae416c879d047220a216cc323063a152c16c87910f1229bc51d88e9068e0d2c13182c30f1e1e2c6e5878685b30c8c2ed800d0a960c746c784b3090210e423f85cf103a08c41e18513009232f4373895510361fac27681371b5d0946098825085730c8c14f848d1902053c67381050226330c006429f8f6608e43c04253946e038c4a9423984ce152c51d4237975a3062113c82704ce1e6a0d5cb2f026e06b40b0817b15a2069c0d580cc80972e6c2064005800a012c1138395063a0c8c320854b1106366c4314227800a094c025c0190c4e190c31e804b011321bc3de802b0db22c9c5ba8bfd109d012e04482a510de00ac36c86e1164e1b144f98b751062213c108881f064e152c1fc8c0d12ae098c0258a3b15ca219c11c8237158a21a2108c86f064209d4199885b1ba6140c434408982d619c2002c00501121ff439887c48113006431386430c7a122c04482110f92225401582ad029e1b8c4488105021e1a8c2228703111d084639880b70fbe1f6c2f784ee800b08441138253072a0e64191854b0ffa00144134253803221b2113c01910da0c8c10bc0950a96197c3cd42118032189c321863d011204d63fa886f016e00ac2f78869092a14d436c4089803201ee245863d0c86189c3fa886f0f2600ac21285ef0db21b8459386c500f6213c3068bc9142e31c4434885b10620cb420d407b8b820dac09b885b14ca20c41ba8c4505b6202c15f826d18d62d6a002c00511d1013e132825f102d0066044801900f60e1c1f086450c4e013c09a82f9014a1fba09ac3870c4e0f84322807b003202240278135000204fe3f787f10b32077421586df0ff61acc25985d30a5e04fa09ac3870c4e0f84322807b0032022402783251536154405287ef0b32077422386df0fd21acc2ea85d30f5e143c2b38b1f091210bc1f182d90ff20e9435e404f870e013c09a830305de084410ac0a50fe1084635a8652826b0c842a585fd070e04d405283210fe21fac21587fb090212cc15c8191896605e421c82110626153c2168314826b2a6c35a85510c9e1fac09a86c1163a18242cb87fb0a9e10541f9413584ca161c21b85810fee10642878656809f0e1c193813503220c0c17787250e5a1cac02787b883230e1c05285e70fe21b7c2db842b0d661fec5b184b30a5e1fda09ac6b5032204d4181865283231ad43278387064e371c11386b50fe61ebc3f4851504d61a7c20c86b0826b193c3f985e70fda1b9412f8388811300641f087fd00f60e1c32286270112215c19c8135064a0cac42482e3011e20e401b827506e221ec20c813910fe12cc2cf83f310ea16ec1cb869318be2a542bb8a448273212421f859d0b5a1c3c54986e3085e1a8c5bb8874811f097c0478390826b00641f087fd00f6189c0c087c5091a053c0828113021e21fc3818875084202d62228c2d1626125c239408987c2006404487fc811f35ac339859d0d2221fc6b38dbb10f5022635a86da8033189c1f083870c8a01ec044808f0e6202ac2aa8018811f01ec05b800b070e0f843228325065603245f98b1106e6058c5b2813119b611a409a844917f612ec07c8215053e071200cc3870e6202ac00c832106e615c45b283e50a9611a46a08449038a12cc15e82bf11d22a142cb87c2803302dc0058387064e04e4129825f003216dc047882f02ca0642047c37b016a13d40c9808f07d106464178837106a337424084b30b3e106436f83c5106500663958019105904e61c38327016e04e42db8387085606441c8832f06861cbc43084f5050212042598cfa832319d433b8b1d0d661ccc5b188610b3e217209cc84d10a60fb420c869f0cd63374287851510a21b64403842f19c61a4410b83b7183502ae05b800b1622373c141813706f212bc19381910a1204e40d58acb026215ac13f819717f602aa044c0b710f60fb420c840710ae0fd4044873105da1f121fac0b710f62fcc1b983e507fe20e2044c387064e218c33c832f0dc61b94347867b07ea0e44044825f09ea20e2203c0b710f6373c09b8379107205ec1ffc09b05650e2633d8331072104fe000856680f70e1c1f086450c4e0e24192807b040e07c400087ef0f0a166417c81dd088e09bc33384250cc235ac37187e90aa21b34196868f0ba6321428785670fa22c7c1d28bf507fd01ee0648ba706e6058c5888b650ae20f942ff807b08d2154420384b30b5a046c3338ddd0f0204fc4ac466784de378c330cb1d084a077438783f30e01180613784251252087c48e4389870e0f84322862703460c842a5809505a60b540f880010f0a1fc4177865e85ab0c841c383730ae20f9416a838885a72c445d4820683471a0c0d1873103e200043c287f10fe6179c137866083e318043cd41a38bfe1b4c3c8878f0f02337417785b7065e049423f86d90dbe1b9421584910cce1acc33d87990f0e0b4c4e98391096605e40d1850f04a607c2369c26f030a1ee43dd845b85de116a341c3870d06081c35ac48d19011a0e1c38731050604dc1bc8bef027206ac0bd8af3180603342d38bc30bfe1a0c0c287910cd61e52341c7bb0cd61efa33cccdd10c5184e30987c48be70fc43fe87850fe61fa40b6c42502d9179e66e87f28b4b) (ReplayFast.packedGroup 6 0xddc5938b1f18a61f02049c19904a1005e00b820480f333ec049403b8c820e641ca80050c4e0b3401d80f300f2153c20a8111063e0aac096841f0f6e166417482fd0c121ee43d886d91b962c9c07a81e08223107c1948111025b0bfc3c6817f0fdd04463db87810f5e1eec17482fd069a30643dc87b101be1bbc11086c503ea372c2878cb10f6901e601d807881e70c8c2a5831d007619041cc8395000a03cc096811102fe1e72096c7850fd6099c090c145129d0446088817f0f2104461a6814512b503ce3c087af0f761f1c3d9834d04ce291203cc643078100ee1668481000a055c09086410c4e04cc640864307320e5401d827300f2175c18f80050c8204cc2408c8107d2055c096814f0222190c3d284b307320e54079881b0e56099c570809104e2024e04982e481e70ba41a8881901be099c1118a4480f309cc1f4838900f203ca139c7ef05d21fc203cc1f71832196403c40f3907e0ba4426407982ba05c406e8b70807712040ab812d0266053c08885b10f4a3204424874711061ff41f18857003a03cc111803b00f2218c18f82ab04e6209a166c00d0c8619041cc8395000a189c16683ef086f101c23b8597083e0ad457c850f08361b6458f8b2718a61f0417f8844883f212c17f87c688370ddc28982ff1085101e42487c50a3a220a1f7c00d091a32040a78157020a03f468d83e305220fa642582e910b10f8e3cd888301e6037a1c4c78d0f3a1e443c2803b0f1d0b3600686430c820e641ca80050c4e0c74191854b07c60c8c2468c81029e0af40a78105071202544138de504e226044c382cd0f4d0f8e1e085970c121b8c35187d30282165c30486d9164e1ebc3e38c190f750f861188513056a20a21e0c7c50f3605fc3fe43b79106218c1a687fc874b235c29988d08713165c1b3cc990fa50c4e24c89ba85af0b5c6bb42e592ca267214bc297121a24da14bc0e301ba0384497427184ce24c20f9c4f911bd037e06f80e101c624ca06fc97b01be252a0e5c41f0041036e13881a703e5024621c8296800b0064313800501b6072c048863d064a0b663de886d08fe21042cc82d9087212cc15c879305ca219c5e1844910d207743fa809f19e61b6422e83ee85cb12cc24084cd06cd0b6643687bd108216b411e829f8236166a048c01901b621bc0e587bd000a2104313829f064a17bc4de823d0a9e024415dc42d075a21a2048c6270f7a21042f789bd047a12cc2458793032a1fd40b183ad10d22f0c1ed80910cbd0a7e06d86448397006406d80050c4e072c31e886f064a094e5fe824d909e03142dc8c2116ea0cb457b87f48397036c00c886d000a21043138645064a2e9c3fa81cb096602943c9848d0a9e105422381dd10161b6436f86910d6613344338bc3023e21a442783ed1b3e115412641cb8032036c4368627000a210411e8599088e289c215880b10ce047c42740db800a189c1cc86410c86036c003800d0b5a072c11ac11b042e176c47c87c70776271a10bc8490f8a041c17241cb800e003424683b51902053c0ab810501fa346c07c842d0396046608c88828397339c661411990ea21ec2a0869a81b7001431386410c860e641ca821701b60464425879d0b32072c18f82351051072e3e3847f109621942fa89bd001a1204259817f0ffe04c468288d303960a3442c813705b616cc5cb41cb9462038c4a8411981b6085c15d82d9026204640e5831f16a60a7c232847f0bb600342598d050b2a0f0208ccddd0f0211fc55785510232155c274879683970ca410b80db05760b6412981310bb6003424084b31a0a16546ce803108fe148c55786cd163a072c4a480df00ee25e2018c1311a0a234c22787bb068e0d2c3dc80310f690b662da87ef0f5e0b64220831f0d9a2c742f342bb85760c7c14f847f02fe37741e042bb8b6a0aec3c687910f021b1c22042bb84a60d340bf87ba83ef0d341a8884c81b7085c2468c6d1902053c0ab8105024207dc18f82d901b620a442582bb0f390b663f787850fd60aee2cc823584ce28f451d8da10a99036e2468c6d1902053c0828157024207dc18f80db1bba1e3c6c2860881b7339c129868504ce252466180df001a12cc06d41f799ce08d4432884b0ffe07dc42c4235846a1e443f9884d06a2094a11ac2350fde33043f8423598320d3437582530cc637743c682bb0f1d085e42488830f3617bc12980f30f8a26f40068481096608d43fe81311a0a01fc18f821680ff04c442485ef137a00343a4832910c6234c5a8834b10ae20e4018c137034a01fc16d8031171108d60bf879a81e712346368c810ffa0d4442b40338e6207f2002c03301e600142e786450032189c11a82b98966120421c80a50b3e153c3fa8867082a11241e2848510b508d600c80f3006600142e786450c4e08f4215821f909e02ac0fec0a50fe907160c6890480e30c840e28285046a08cc0fe403381e600142e786450032189c3c98033043e0b62019c3130f7a1e4c39a8071090212cc2a782b9082a0c8442d820719ba1b7c1e2886700662f0c1408869071620c2038c7bd0b9e11bc1c4832110b62cdc36f86b3154a174c038880a8713207c1338a3b11e228f2189c48d1902053c099884f020a335411e42d985b21e4a10fc21f043a197a16cc54b012a197a15cc81f0a9623a451d8095058636a2079c0050c4e0c7419186410572))) (q (ReplayFast.packedGroup 6 0x21ec2d98a4308522df203bc5ef0c4e0044004864307320e54194854b012a005c2da807700fe022417f86b90f1901fe2a58017012a1dec03c87851bba1e3430482e905fa1b643c78787033a2c9c1a981e10f1615440d3824b17d101e62a586b880ef2064118859908f6093a00bc077104d0046320839906460044414879d0a96025435c401186460c7400486430c820e641ca80050c4e00442a5809500f201dc041808900fe005a044c6b90f01020e1918077012a0c7401586d9164e1ae43c88c190f0901fe0a0829080f3209c3c4871f0e421ecc03c817f05e600343f5881b090212cc34440798462209c3d9847d07c100462f7848d0a960254012800d0c0a1b64593801100ee11dc148860f03c20ad40828577160e1d644be81f70fe20d1c4e14077812a089c6f2897c802308c40088826802f0034259854f02f2005a01ec1051b6d009624684b3022611342934011878611ec28983a9056a0032004c6430c82001431380090022009418f8033001a16b411a4033887201a424084b30a9e1ba45e183d70af61de46d08d9d0381009600886430732009400240118c8619041cc83230a9602540198011064602542a5831d07320e540028a3b14de26144e180e1068e1bf43c486f90f1e04a46d54011864602542a586430c820e640088033807a003425981791b5620a2008c323012a152c1cc8011096605e451d8985042603843c440118c4e0024321800d0bb60f02004c6430c820e641ca80050c4e0044012831f001200cc6008db7025623b409884a5004604745e183a1090d00ce019884b11061ffc4328599088e19a40ee881510b21b7c08f86b3075621da019c03309662f0c2dd839700ee076442e8d9b0fed01de1db8a6e8013002c03580771b6e002427b4077801a10cc019887d0ffe1374432406b80161234259854f0dd210c41eb83d100ce3134246857b0ef2138c6478d9d15ba131c0a6814b0216007403b82250b1631fc0ff81b6806700342d685db011100962a58095130a28ec11380e10f1237741078213150a00940d040118c8619041cc8395000a189c18e83230a96025400880790752003401e80331b6e04ac47680c70046020c01a820f00d613642ed875309ed00f604a854b01b60b145428597007901e61e18bc3085208c4250820f190606f456140338a96190c3208627075230dc00685db00fd00463208399072a002c03c8033180213dc47681610022137c0664079864602542a586430c820e6400280790afa153c0f4800d01b736ac118818d11ad01e619180950a960c743208399000a12ec21883c300ce08c41078dab1a7224842658dad035100ce19180950a96190c1cc80050c4e00cc2be854f03d200346d5807880670c8c24686430c820e641ca8627097610c41e18231064602542a5831d1b5605e4019800c811321241db859d14e501e62ed8826807b235c11c87ac8067176c01586d9164e21ec2f785570c1a30bc2d9803300772c0c09785a480671e9c11c83a48063223c449818d112100a625b86ec803314741d68798800b001400c8029007618f44368031007a2102018c019005200ec31e886d0062001431380330f7a0bcc10f403b803200a401880050c4e21bc01d85ef026a00ac36c86e1164e1b1458d89f3109e20c45fe87bd0112024c420832b05f61474405823d096601e2049c36910de0a941908293181a0fe440f8b9b04c62b94434842d017210442068241095612b418d408990de27cc418832504220c9a01dc645005300c40028627072a0e643208643000e0034049803b086e0c74191854b1272041401480f9085a10bc04481188127001c006848d18da0ed40a781571902375c08280fd01b60c8c18e809281b7041468d80f9085a04645cc83e88127152c03f808997322e142fa886480ff0edc547887480771f1c2f780f28063001400c8031007605ac39887bd00fe01ec420832505ce2c44427407f803200c43c98425000a00ec39887bd0c4e21b417f830505e62104405884f026e19143888cd318ae172442d883108be17d41c5823d10d206345c2886702861224214891b17d500ee018803b040d01e606d841c8077006401880790c7a21bc01d83250c4e094a03cc03b00620064420800510da00f617f82e90f7a1ad4427403b806200643c987f502fe006401887f50c4e1ef401d863d011100ee01880190c4e21b4099814f047a11bc082836680630014313839507321904321803b00f21cc4098803100fe0c14179841f05fe201441e87290e4e1e345888137034a2cb421b883f047e05ec579803d001a20ac00e8481069633ec06f407f826221243cd8883080e0b9c17d800d10ae204c24084b30a9e34145888137047e01fc0bd88391116098468840318e6204c404987b70f021f1c17482fd086e1ee43d8800d162204dc596823f0902153c194817b0f6a03d4445803104c2291a049c7470e9213dc3e240798c4e0e64320864300760e54002873100f20c8c18e811108fe0c14179812d0242099c12b86f90dfa1e1c3c780930f150486191854b024104b609882310e421c7c1f0880110360f0c0068137165a06ac240817b035a030c21e814882231e6c4418863104e19e436c86e1164e1b145e48a650bbe196a03cc323063a1e043dd87c70f66099c2fb80f3001a1204259854b00f209c2079c7c51aee11dc15a86d90a1e) (q (ReplayFast.packedGroup 6 0x173c322801d17520c8424680050c4e02542a5806d047a01fc2598113089a0eca036c4770b2e182437186df0d461acc427806d0c290226033880a80db019c30c880a803b004c0028627003a01b4235808910c206342cb860910ba1b7c03386b301462022044c0830112019c1f8879902da2042044c58d0f3221cc137866a810712c401ec6e30d4600f43e9407d90e6215443c847b0a260234269406d803a004c2e780050c4e00043c287f30be609bc033866b0fed01363bc851b079a1cfa01fc799004b060c3fd401d8012004c2e78645000a189c42d801d0fea337437186df0d461acc01287390e6a173c237823d08ee1854033805d101600fc5ec884e803b00243c98013000a189c00e80250479007666e86e10d8a1b8c35186d9084a0574219861513761b54033886907d6202c21486a71905004e2468009000a01143138013003a01840318023186e0134190854b00da18f403e8083110221dc40a8859074e0bac53b4083903e243c45f8909074e108428b84670d8217c2036c54b0a5a21fc40988750a2e355a026c62700da18f4026407790fe21d443d866f107101b6437886510ee20542108408809b19e443f881310ea1b8c1d384750842145c1ab402380c6163200ec01300120014313801d0642040c0268d8b15ee2e9c58886ff02560c341878645013600d40728b1500460b0c03684350e9a1d2c3ce80c310fa14fc0e5406d850a207c3b988ff0f521dd42d48205056e099c0618549059e15b40f981bb141500762468009000a0074097804d1b6e01b418582bd058e19145ad85c11bd9013600480130099007600e8113055a36dc03b401d80120c9c009848d000a020c09580890c7a2cd458a8023058602bc3a6874b0f3a216427b837f017605d42548161003a00e402986d100a221dc2ee881505d6145c06089a9043a035c4c140af8c7a002443740898026020c00286270112218c42b887f065e19e437186e50d4619ec5e6881300ce36dc4b988748113002443640838012013203bc0090075013601d863d01b221ba01dc1f110d9004e2468009000a189c3058645055a00ec009807d009a0f9c057404d800a018c0308009008a189c126833b00561b643718b270d0e26d4610880710a2215422b84210369004e004860b0c8a2cd4002804d00c601540308085055a12343138327010601dc2e08737160604bc0098bfb003a0af4163838303fe0b745ad827503622cf464340838c16021468683e70e6901de0048327000a018c61b804d00aa018430580850c4e0e042e280830162130c03b808901661cbc39583590e350226305825b096a217c1ac885280ef09d403b80890172137a058cc370c16021407780e9085a022412d856d04d6291c5208559090502260c982490039020e11e85cb10ce0e9c2168421151901de13a80b101ed00ee03b803a80ff207c0b4879280ef0c84004860b0c8a1234002862700fa01dc6c58af7162a1bfc142830f020a0b0c072854b040a08c43c48825084a02d203ec5c100fa2c0c0978293058e05da03bc24d00561b6433f8b270f0a2dd43c7403b8012182c322848d000a00ec58a812b057a0b1c03b85c1035e0b744528b5a80ef01dc196862700fe1394426407f8012182c03b837f0076189c03f80ff10a901fe00280090c16191458a8023020a04ac59a848d0c4e01fc07f872b0e5a12d405d8853077a10a43c78425016a214203fc0090c1619140b5807a807700243058645091a0014313803b0b822c0c0978023057a0b1c16e8d3f16b635ec0f283d3093e130a03bc0090c16191459a848d000a189c009803b162a23b40958023006a2bcc01586d9164e22bc5e489b50eca1d8c27b403b807601dc3f88bc9161a179a03bc03b00ee1e3c5ba86eb18d21e4a03bc1830a1a213a01dc7910fe6060c42d40138b8200ea004c6430c820e6400286270012001c00680130b5a01dc03f884b0106018422388148107212c14f87c680ff16b423b85ef0b2e0ad46bb85130db22c9c0f085430aee15d452a842d085e21c203bc5ad1092101c2ce806100aa018c409852d076221d428b83a71539004e0048007001a190432180050c4e0c74009888310ca165c23b8cdd0dc61b7c35186b30886082403283b5102a2a943e3406b831a08c2009c009000e003431386410c860c74191803308ee0e6400285ef0b2e0ad46bb850f0a261b641188b2703c215442bb85750a96247c52e8a53058a03b400982048067001c006843309e2218c66e86d9164e2f2453288571072373c3fe83b70daa141430883eb10f600462a885f88013190c3208005008a189c00480110066212c3ce888305fa166420f881500ce21dc23d8513084e077437186df0d0e1acc5b040338c82189c00880090c860e641ca80050bde01dc18f807f00d600cc00685ad052211dc2cb8d77056a1b6420d8b2703c2150c2ba857714aa050421487c080d701fc03580830f221e146ee834d033901ae2468c011b6e04ac4768131094a008c08e84bf00d6121c21483a081070114041806700561b64593808918321fbc17e87e8811320fc17e8808810716d42f7842500561b643718b270d0e020c42e8c190fed020e23d8513031a2f5c1e58dbf001901fe3cd8679084a1b64593807f0066101c006407f90c62f2442b8a6510721d243cd8747091a13dc14e87fd076e204c2828c2104da) (ReplayFast.packedGroup 6 0x9bc02687c309620b5c37285150cf61ec41c88cd30662163a021c26f08b5009e00885cf00121912008c027003a004c00480110c7a1ff41fa83250156007400780110c7a1f1442b82ed004e004c3fe8747000a189c431832f0cf21b9433d8bcd0722204c12f8057050220e2008c027003a004c00780090c4e004419281870ffe1fbc3d7851d0ff6153c216805c8023002400e800f000a189c00880b7005a0c845f9854b009e15b41f3887d0a7e106452d80ef155500b605b804507ce1f1c43e88650832074466e85c510b21b6437186e505da1a44343867b07222f3440a806510ee11f462f857707910046004801d0026003c31387ff0f5e004419087eb04ca00b4149805d085a00ac26183d909420da405c804a805b1fc419d82ed0d590046009801d0ffe17bc00486270fe60cd402e85e7085a1b642618b270942056c30880110fd9009e0138043003a003c01640438c4e0024007801d064a010c02a80699622081a02ac63f030a1e343c7851d0d2a1a043cc4043803a004c00786270f6e1ebc3c087c704de0d7c15487b8804f00740078027005b18f42ff4027803a003c0048645004e00b40218321040e0dac313805510b21a0434a40558966122c0b180910c4e06143c782ed0b72045a021c0090c8a003c6a48027003a081c24784b3022900b601380090c8a0074007802d040e0dac31f81850f1e30f434a402d8c4e0024007801d0c8a081c01380050c7e123c29e804300de311401681850f2a1e2c0ad8591074e119c3754043830a0154021878a80ab04dc1ba8081096a1e5a013c01d001e1f1c00987af00121914013836b18fa1ee2013c00f003a1f1c00987af0012191400287bb064e009c00e800f0f02004c3d7848b1ae21ee42e08137096a1f04214860117d5009e3e3806f004e1ee462287b5008731bc0ad40279ae21f1a00ec00f0012189c00e85cf0c8a1ef4021801300121fd400787bd003a173c3228627004e02ac42782f308560ae411e4027802600243fa800f0f7a00742e786450c4e1e4c013832102c60a2c40f884f04ce0bcc215823d090212cc22f809100e228ea013c01300121fd400e85cf0c8a0014313885b004e120425986e909661e4c39a82810a9e20c42d3841519ba0e2c37088690d8a2f0c2c4851310cd009e004885b0bea007400787bd00261fd42e78645000a189c237823d1aee1b8c36f86a30d661f4c55282f71016213c66982830b4e315c0f182bf028228f200fc439090212cc374859f0a9e05e461a80ed01de0b1c2bd8715004e132c268822505022f6c30b801e803b004c0078009000a189c3de87f510da18f4245886f026a1e4c00e8841064a14740b1823d096601a41ed8425075a21a421480550b8204dc28c405590821ef442782e714f50076004886d00f6004e0098181003a18f4009816b001e184a00ec01303020074009800f0c4e1f1c1a085ef096a00ac3e086d9085a2c9c0ad86110f6a154405c840e80870c9442082ff05b1004e00780090026173c31385628027003c0048627002621043de886d0c7a21bc28e823d096600741d6850710d1007600780090329004e009800f0012189c436863d10de065401586d90dc22c9c36289f316ea20c4049884e8027003c004862703f61ef4436885b0f26048c31e85f502ba21bc199802b0db2034459381710a0a184404d88690aa20dba007c01300120c9400785cf0c8a2e9c00e80050c4e00043f782f90b32077422386df0fd21acc03380318ace174a007c01300120c9400e80050c4e003c030805500c600c431e881310ea09ac21085170b121b041f9831908cd00c6313818700da00c43f480430fed01b640a8877008709ac21085170a523782018c085091a17bc1a08023085a130c24f84a100561b6459389b502b6184461085510b6617e4207840b105a1c8c056846d0532010a011c4b50056211440786e505ea09ac5e8400f80260024192801d004604f43138645001e00c43ce8785018a1a5a018c26f00da212c3ff8af7162200c419688590cea3182036c07f027a01b413787ef06be109401887f10d821bac09785c10b12056c3f6835d06d21fa414a851705321fdc28c8c9c80ff04f403f87ff10fa362c1c5883a80ff0174036c69700621baa02ec4b50ff1003e322862703061e343ce8341005619f436c86e5164e19ec0ad878b06ba0fc400787868063109429440238c7a2e9c0f8401d803a001403180610026002431383251082202c433844710da18f443785ef049a00ac59586d9020a1a441ef8bb1047a36ec434401d80260024002801d008a189c42087930b32077422384250dc61b7c40586870d66019c433847b186500760098009064a0014313801d0c8a1e4c437802b084a1b643708b270d8a008c3fa8b110499008e43787350a1a27cc4278831025e2acc1b4880b052a09b414c85850b12154424a851710ce017421480be803b18f443640138012001402286270026173c322801d00c2018c01180a5006200fc05b815f174e1e841a1806d00fb372403e406d8b2e020c2298808807f1fdc0c687fa8063029401180630b9e00c45d3823d0b2e07145bf8614803b002400985cf0c8a0014313801d06422ea45d3806d086a01fc2a5803f00ce0a2451d82ef0e4900fe2c6803e80ff011423b85970c121b7c3598db501461e3c403806703ae2142036c0090026)))) (q (q (ReplayFast.packedGroup 6 0x562f687928013001468c800880231234002875b03aa04ac1b1800302a50026008800901aa001400f848d001a220c2628433082a0054424859d00ea01ec18f886300fa325443a407d860e21ec315831280f7025401240758bde038403a887516322dda03ac3070af221ea012c62b1689007e0088009001a220c00f862b080d007e00480111106005600283230c5603544138de504ed004631a8009003e00942d68005001a165c034884b002a002400f800d004a16b4034859701aa0254008882880d3165c002848d0bb60a4457c81050db21d64583814f164e09cc6118351065a07dc41e839b063e066c14d40258c6a002400680d5064602542cb8011004a0e7c1184015802a298c66580e301c2258c03a8990802b001400a82fd1771007e31a8009001a007c00280250b5a165c08d87c707762752012c00901aa0c8c04a88290b2e004200fc62f00120034004801f0bde176c2cb82910c061b645938c23065a04142d68005073605043db829b0436066c21b401f81aa0c8c04a85ef0b2e180c37186a30b2608c4008c0050116007a004c00910da01a40048883013203540f8800503aa12d4015887b0db2031c593815b10710026008886f000a34640348011004a0024477862f00e308f46648614804b01a400880710013009442d85cd047a17dc2378af900121b643fa8b27183101c60088069091a173411e88410bb6055417e8088804b004419080d5000a025440f85cd011611bc00fc99111e2263a008c0051a32004200ec7f70fde11ec123401180e2004443b818d1101004600f801100fa0092008c00500d2007c1928631091a03544a3875b02561cc4252832d17ba1d0c3a2801110aa307c5088b03021e007200fc069000a01c4040801f08ee01ec190818d048e210a040c75b1b160cb40a38bdd0d6e20da038c06900e2220423b848d0132165c040886509621b8c36f86a30d661f4c6da810516062162040c00500d201c428885eb03aa362c214809b10760acc43e407d8b2e333c65487f280e301a4002830700e20b2c43c4071800a01c43ad832d17b901c625a807080f718c406a809500ca329c3f54071994e1fe2034c06910da001468c8069047a1ef443785cd007300e4148406981aa06143e280051a32081c31987c680cb152c5e5405f83a6170409782bf05ba34fc0e340598b8204bc1ae8369038e0b7a02bc7f50c461ffa02ac6370b9901462de848b000a17a2027c6390c5621ba026cd190019010e0bf87f8801f17343de800f10d900f6203887e807305042ed4031820e02d2013c50b0961008618180fb10aa20dc0808825136a09545e7401f80021fea00ec5b518462f7437987450e8620dc33d86f109921e6440880a100a2328c43c401185de04ac6118bdd0de61d0c3cc867b0722004412e8811106e016c0288b311b6d004e26a87c6802309a41758390801f216c23f886f0bde11bc11e8cbf0bb60ad46bb884f060a143c36c880b164e360419f8c22801300f46bb4005803a004400783030072009c2e78013001200140228627003e0c940648021016e2c441b9816307ca002c0988cdb015203a45ed8cf90a9e0164296869d0b5a01f42cb8a7e80430c0c2e787ef0b32077422386df0fd21acc0328030803f0074008800f060600e40138005003e0c8401080b717e60dcc2b887cf009e039c51d4021803e0c8401385fd0072004400e8013000a189c38b871900861fc42e4836d052600843fd8439090212cc37486dd15c20c6c0ac8167006e0c52010c59719e20082021c01f0642007400987eb004e17f4008800f060600e4002862708561fec21c848109661ba42a58ae70321007e008800f08fe00741818039004e00240028627064e010c05b80ab003e0134426842b10c101360268054803f02dc005801f00090156022885500fa0cbc0328491102101362fa804b02ca0b5c03285b713b9012e2fa816505ae16dc289885080870074008800f060600e400980050c4e179c36f86b300421fec24084b30a9e167c20a83c50fed008621f8597007e028c03287e8801f00e4013801d0026003c00487af016e1f04010832517e60dcc1f283ff0f69008600e800f0072004c3d780b70f82009c0088009000a189c05587b900861eec1908bf306e60f94027849b0136106401040438b6e0bbc05b87c10e0a173c0b287c3090212cc374854f0b3e0a0420a83771ada1ed201cc043001200e4192800f00d100e6021802700120b4c01380430b920074008800f00120014313820706f204dc14182e10b4a00e402a86fd0f22013466e87990dbe165c0c686b301461e543c3805f1371010e02180110c4e012c02a8ddd0f1a1e3c17b86cd163a0772025c627003a004401380430012003c103830300ae058c19081850f1e10ac025879880af189c0028009001e00740088043040e0c0c01380550df21e443c785b702ca1e6424084b30dd2015c3ca8bc30a9e0a043cb84150b4e1e2c2ad83f30a75015e3c88043002200743138ddb18d21b3202ac01d030a010e009800f0f5e010c5888013001e00743d78043004e004431387b90d521f0c21c84b30891012e24084b301220b52021c01d001e1e0413780130f5e009c0088009000a189c19287bb00861ee42e4828306f204dc2d2804b0602315c3d882bf08be334c0f187c30f6a165c1988a48809704dc2e485f50f02) (q (ReplayFast.packedGroup 6 0x3464006862b003100fe0088005002600246b289af062e2d4a012c011016e00240098bf7094a1f542b6800519c23464006832309fa0092014c7c10f7e126c62c40258a962d64419862b0ab22ad2010cb130dbe008a008c013000a34640068025002200843c6801f0f2900860098005001200446b2843117ee1294010875b03aa16fc1c984050c560d82010c011004a004c0028d19001a00843db87bf003f18ac00f40218012004c0028d19004a2fdc2528b2f001a008418f862b0a3a00a40118cbb107d00860088025002600240028d19001a122c04a83290a9600b45aa83a7075e2d5a00cc433005211e428e8843108a008441f4011804a00140098d19001235942148011007e1e343cb87810c56006201fc013004a00240028d191aca10a4008800d00460b2c37187c105a22112012c0130012001468c800d0646025401284fd0a962d64016c795104218ac5e540258012004c19180950bde359420a83c3085208c4012808b0f2e155c015c62b09d500960098323000a009200ac985028205144b480151269009e21785ea804718ac0154013800a009c011886f009e004c42c802d0656212c1718d1919c22204036820904fe133a016c009000a009c011804f0e961d3443780f1005a251c2f58b35055a018c5c084a1094a105407680e9110221dc04386f703b62d22016c02310de1f1c26a8009000a009c011804f10de03c405b8ce1005a15bc43b8d1917e60c84188854b0ded004e0048005004e008c027886f03a2015400940238012001401380230bde013c09a802b0db22c9c5ba884f00aa1ef401f8841137a08f415d86ce807f008c004848b000a009c027813500561b645938b75109e170437186a3078e179411e859516ee13ca019c3ed0772105c3528de680470024002802700662b7c01f805506760164192832b009e0cdc030802280b300cc01f8009000a009c02a833b0bd601641908381009e03c453a80ef071a292a02cc005004e00cc00485eb0a96013c0788a8701de0e3452f4055928e127c670848b17fe074c09785d50a0100fe013800505e100ce0028009004e00fc209842d0066060402e403f804e013c1f34027809e009c0048005007e1e4c3c0879d0bde00ac25a86d90f2e2c9c4da815b0f1e1e2c0d78785068218442a884bd00b2017a01fc027007e015443787c704de144402bc0050bd6251c21484b310ee22040a883a7154622745284055807e009c00480050bde015402b80650fea109401586d90dc22c9c3628b3316ea20c44278bff0a1e16242bf826d0aa2202c25e835d00bf017c1924065884a09bc01586e10cfe1b146358bfe80af1ef411d87ae80ab0024245800500aa17ac3ad81d50256251c1968403093e11c42d984d680ab122c00287bd084a09bc01586d90dc22c9c36289b50b121ee42878bc6807f009c004803f10de1f1c43e838b1076144400285eb1b1610c400e8324807f00fc24a86c910d100fe01f818300b900fe013803f0f7a21a409584250e0e00aa01fc16b000a002401380330bd610c400e807f06490076002801c806712d43e04027809e009c31f886e804f001401380331082147468c823c8067009c09e8009040e1e4c0028033109e00ac36c8b271792216c1908095007b019440f40338bde122c00285c1026e0f1c11e85e50b2a0afc57c82db0db21b8c1968375164e1a8c418861116ee347c2a88867097a21a2013c005004e061468c83bf0f1900a641e851d10a9009e09e820703be0022010c3b9005100762f58db70e6200561638d36801f152c04a87831a8e263a004c009000a003c00a879b110618ac4248883003a3384003887510fe007e1d384750b3a3324221401d9106007468c803c803b008443640158c6a001468c801f002a003c0048005001a16b400e8ce1006633840134033831a21da00fc009001e00540028d19001a16b400e80b719c234640068355003d00763ce878d00d214743c04015800a00240078015006601540fe801d014a1ffa00ecce1014a0072019c5d10f2500560078009000a00546708d19064a2c4402a8ce70066212c44083e90e2621da019cce11a3201541f3846f00e100563ce87930f1a0c9457d8247065a11fc57b8780801f00240078015063a1e6c441862b006500e61f684171bd100ce0198882802b003c004800510da1e6c44180150ffa06043e2802195be114200ac00f110600243cd886d0c5a0f9a007c009000a003c00a8387063a00846708007047a165c01c862910ca21dc2fa8cc70b2500e61c3823d004e219434c8876804f0e1c11e859708ee17bc57c86d90dc62c9c351860f08860cb42b4839b0d5609ec24140218f0a1e743c88629046d00560028d1900aa003c0048005002a00842f580a5085e00fa010c7850f3a1e4c6538798802b01540078057014a003c004813b0f09003e0028d19001200140078387063a08f400a85eb03aa1cc46db80e9020a0a443ce40158012001400a8ce1016e18d400fc597003e219443b8b3717c2324a00fc59715f21b643718b270d46164c42e854510e100563ce87810c5200e2007c009000a003c2f5875b03aa1cc419680e90f3a1e645ee8792801f01540048005002a338400f8327001e0f9c4328881004e21da00fc009002a02dc02a832117e62c4400f886f0f8e220442c83030855007e00f87bd0aba20c200fc0210c65) (ReplayFast.packedGroup 6 0x1ae431a8285087621b2008c3210a96000c2fe831d000a3464004816b003e122c2de87d900a2104c2708d4b18ea004424f83d5061e169c1428b8b060e10045108a4d14be11c4241838f048a08a2010c79500561e5a00fcc1d0011007610282c5131a28b44e181f907f5006e1b88d12802718d426e4011801205ac00180050642148414280cf0b4e029c4ce4009800a346400180110b7a1f6420984a30c3a15440048ce1085a004c3fd87f718b21fe2009c005082610b4670848b000601442de87d90946187413c8b05093e2d9c3658bb300420c9c02088fd0ad6132c295827f032e073a004c0050022122c001841300a216f43ec84a30c3a09e42a88d1907aa2c1400487190e2e1e1400984310ad2157c55185a30c72192c3fa40138826105428783070a4a1fe43f483ed04da160c35f86c10d221a2c5db4009800a122c001841300a209e420a850f1a322d9c36580210b4e004c66880090c72006c34f87ba80371a7c29e4013800a104c00180510b7a1f64251861d16ce00842d384e1093e2c142458bb3008209e468c8307003a14941e788fd050e05cc00986390011004e5118a0d133e08b42c74011800a3464001801319c200443fd87fd031a1fda008cce11a322d9c3658bb300420044436823d031a219a008c0b700ee02dc31d801b00220c0c17780290e821c9200dc879106e124c4394011802216dc025884c8027001468c80130ff61ff43c284770b2e18d40c686090fee1b8c36f8489060e1a3c35984c50ff2090c1c582310fda0c8c19087f51b6a17cc64587f08027001468c800316ce0084009886d0f2608f44188635031a0e2c00cc867060e21a2009c00316ce001401085a717661b2c68c801f002600643a487470f8a21fc43a848d0bd605441d3863900360a1c5284019800a346400186cb17660084009801f16ce169c193863b0346006461b848d0bd607540958947086200d42fd80bd094618742d985c70376008c143805b02a6042469088af05de0042011c00514a229845068483045e297c10c8a2280430dec2d582030981007e0028003060e2fe42d5801f0f3621ec41c86390715007e0028d1900061b2c5d98bf90b56004c5b385a7093e12242628307064e082c31d81a307ba17841e880190eb60754095806700a62dac23881b3050e1c3406685c30c3628345118a5914a201cc1518a61031213ec298818b045e139c1ce8a350cba20bc416828f0c8d006636987808027000c5b385a7068604f42ff863b06060e440c286750f32112c3c840098f7a1e4c11e85bd07aa0024433843100920e9c069895d0b4e01bc0f58a4c80131e4c39a87390a3e14941ee82a1101609641438008802318dc22c81650a8d0026023894e800700440048013000a104c68c8415001a0064425859d000621dc1048b770d421a3400f879d085a2fd443e401f802600240028d19001a004400c884b0b3a000c43b8b7716261b7c350868d0412104c20a83f710520c7c36188648007004400980051a32003400c884b0b3a10cc00187ff060e21f41f6801f063e21942fa86d50d75007e0048013000600443ff800519c21e74183887d013e34640068019109616745fb84a50946104c1948829012a152c012808b003e2634067817f072608cc3e3834906360b0467e4019802600240028d19001a104c00180110ffe0c741918865004221dc27e8209003210b401c887c803320a43ce809500310086004800300221ffc00284130916338400a879d02fe1f1a00fc0791051004600880090026001401084131a320034011801f000a002400980110042104c0118d19001a0e9c19184fd0a962d5a011c4150f2a10b42f7862b00463294438401f805a10b400f877f108900b600f878c80570c7401c87908043004400180090026122c00284131a321054006802d005600bc0188b490b2a00845bb4031803e1eda017c7f70f7e0724315850d10a100b60098009000a34640068413082a0044001802b02fe1fdc3f7862b006100ae0098009000a346400680d500220c8c27e80950a9600b41d389890d5e2a8a008c01100060024009848b000a17bc2098d19060e1054011862b0db22c9c5dd87c10ff22dd400a81c910a50096002801319c20f0c18f8cc5012a36e4118401599fa0b1c2f185e507ba154a008c00519c200242098307082a00443cb85570bde00aa008c009000a104c20a8307000617bc31580230db22eec0214003802a0044004801317ee12940028d19001a359420a87c701961d6c0ea8b150b7e009402285e107260d8c082879d11160984001843110ee082402b8aa10ae6293a001c013000a1d6c1b18009004a2c540ea8d191aca10a400e8002802b0044009800917ee12940028d19001a005467080b70faa21dc43e853f18b1005600280090026004409e8bf7094a2cbc68c800d10b21e740928015060e21dc017803f10960eec1738650807f00240098011000a346400682090f3a0c8c27e8095105200662a5808b131100560028009002600443ce8bf7094a2cbc42c8d19001a11e46b28415086221f41f6801510960eec2ce866518562194045831f105100560028009002600443ce8d6506460254414854b01160052008c01300122fdc25280051a3200340088ce1016e1f5400c8029004b359406580e903a900660088013004a002401f8bf7094a02dc0028ce1165e))) (q (ReplayFast.packedGroup 6 0x215c43d8d7f024e16cc0194017831a1ff2009c87510a2167423b82e90b6e18d46794011800e16b40068ce10192366408d800f00221f142cc873d0f7d00462cd821705ce215a007c849031a210a000c00b0012000c064800506560c945c6800f0002122c2de853918ea352c13c832d061a15440088013002e00644a38adf004e12cc434886718b208f200cc7bd1a320b9c08d822b1389005e2a8848b05c6005c4a385eb004e12cc20a83af0c722a8c241825f033d005e17180171a32046c31c825f139e29b41588d6a802f06043da4013908220ac31c825f14be09fc253817d143500460048325000a000c005800f000214e4186832d091609e46a586cb06561fd43f787ed05c618e412f8d6b14da297c157821b140500065c686cb00220004009877710da20e419e82e30c72023a009c6cb171a004401b83710eee21b443d8339083204e468c887e80032124000884080231fd43fe82730c7604fa007c005000600240058325171a1b2c195884f0fe218e40078857091614e46a58279061e20b412f818114be1ee413f821b0bd6129c40386251406286c0e18960801f213c31c82148017002400180c90016003c0088b671b32004c00b879b0f221e343c2878f02ba0d1414685f50612250433685950d75005e001800b001e00440098009019236645b38005002a122c2de853918ea09e41c983651a32104c0f789410bd200345c585af158e2c141ea84db0ad60c1c00c8017003600744178483051a29aa00ec09d04c2267200dc7f30fda15a414682611465005e3f7882b002e210a00cc7f1105a214400bc09d074e26c200ac8490ffa218c42b81e70bea05741a283090cda346436c800d0b3a181a009c31f1616209a008c00f0012000c0028325171a00443cd87930f1a00543c74011800a000c004800f064a1b2c19580c90022004c00b803b091614e463a8d4b04f20c342d38183106202742098b8b133a268c10d8993054e26aa00bc7f50ffa0056171848b04f218e454340139082060c3f74011800a000c00483250d962e3432a884e801f002400180c9001e2d9c6cc801100261e443c687850cd21e3a009c009000603240078d9916ce001400883290026005417486350856013200ac005000600245b380c91b320ca400987ef107e109431a85f50c0a1b6437080d10d8a2ae406e80d70746297c111897e8027173c06487f1107a21342cc86350bea057422381dd100e1b6413e8013105a098452f8add14c5004e04b836510a618842a882c88023002400785cf0016001418f8819084616642a585d9156d003e004832500060014007879300021b2c3c2400f800a000c5c680090d96003c0088841109e20c417485b70b3218d41c58cf3085621a423d823d1be2219a008c5a70c76060c27f87f10fde06e43f6400f86e2006c56084250aa2003c42087f50a6e21a40ee864d19dd003e1b88ac10aa218ec333400b8012082c194800300162d9c007820b012a00141ad8cc51b0e2c2c3cd8de50ffa05a400b898701d605bc4b3400f841600241948009000603240058d99041602540028cc5001e1e343c7863505d22a1a007c0050416022c31a8b448017082c1958009800a3464001800f19c2004424587d900a2104c27082790946143c63a8009063a0c8c5a0800d0c960d944e08595058a0b1c0094009800a34640078ce1000600440288413085a1f642518c750aa2002c58285bd09160ebc13c84e1001205ac00c8321002a01544f6837d03de0d3c2d082c504ea1584086818e802b007400a83a718b22a8c31c8868803b34f44334019800a34640078ce100060044028850f082610b43ec84a318ea1384582848b04f200241938d4b061e15ac265852b1282165416282c718ee004c00aca130479004e216802911d203b40778205046219244114011800a003c6708d190012000c008831d064600342a5801319d610b425184c5012e11842318d010c3e08041c9801510c6209c6a68838802b165c31a818d156e28bc52f8821058a0832009c01310ea218c01c887a802710cc2cb8635031a21746e18870802300140078ce11a3200243bb887f10da21d431c8421074e02d42338105002219d463b848d1606204c42b833917990046004800f0eee1b6c436400f800a3464004816b0006004400a8323001a02542a5800f09161f6420984e10c96128c1b283930b2a31d45c589c1003a1e2411884230dee0a5a007c0150646152c04a80051a32003400880090006003c1838013147e008400c801e8027152c04a8013004301ac41340138026007e3ca818d0f35004e5e5817f0c6a1f12007c0051a32005400684330646152c04a80110012000c0078a3f0bd610c41e1823100321e443cb80130f35006604586b917960e4c31a898710c60d1442b400f802a0c8c2a58095000a346400680090006003c3d5843100422ab40b48422801f346400683c317f208c42518d99070a152c04a86350b2e18245e5800f0dbe32bc3c740158022001468c80090006005439c823d0e6a1e4c42d8433084a05742fa801910da1f6402884a3160a31d42a8801f0abe06fa00fc4b90a6e21a41f6849d07f9006668c823d086618d40c689bb00310056008800902d6000c002801f091616f43ec841309c2128c63a8195002a27b421882c70aca07b2008c003000a0c7419080950a9600443c9881f007a) (q (ReplayFast.packedGroup 1 0x3424585bd0a7231d42098365085a07bc4a085e90b5e2c140e6400d800e00342198ce1019236645b3801115be003c0098475074e005c25c818d002a) (ReplayFast.packedGroup 0 0x58001000e002400180c9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23279 : (runProg 6 (evenMask 217) (s23279,get4 s23279 0) p23279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h78 h92 h94 h102 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23279 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5073 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1089,Z7480,Z1089,Z1089⟩,Z2028,(R u62 (R (R Z3179 u46 46) u54 54) 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z5182 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R Z7762 u92 92),Z1241,Z1241⟩,(R u112 (R u107 Z2269 107) 112),Z3653⟩,⟨⟨(R u65 Z440 65),Z5673,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1431,(R u113 Z2603 113),Z4048⟩,⟨⟨(R u16 Z783 16),(R Z6988 u54 54),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1621,(R u56 (R Z2862 u54 54) 56),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5093 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1138 94),(R Z7574 u54 54),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u56 (R u38 Z2061 38) 56),(R Z3261 u111 111)⟩,⟨⟨Z310,Z5329,Z310,Z310⟩,⟨Z1305,(R Z7828 u54 54),Z1305,Z1305⟩,(R u109 Z2315 109),Z3712⟩,⟨⟨Z512,(R (R Z6554 u54 54) u92 92),Z512,Z512⟩,(R u94 Z1550 94),Z2669,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z934,Z7120,Z934,Z934⟩,(R u113 (R u65 Z1720 65) 113),Z2976,Z4801⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5117 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z7660,Z1187,Z1187⟩,Z2175,(R u112 Z3300 112)⟩,⟨⟨Z343,Z5383,Z343,Z343⟩,Z1343,(R u112 (R (R Z2484 u80 80) u111 111) 112),Z3827⟩,⟨⟨(R u16 Z577 16),Z6790,(R u16 Z577 16),(R u16 Z577 16)⟩,Z1582,(R u113 Z2725 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z991,(R Z7238 u92 92),Z991,Z991⟩,Z1833,(R u107 Z3035 107),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨Z184,(R (R Z5142 u14 14) u78 78),Z184,Z184⟩,⟨(R u56 Z1211 56),Z7686,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u107 Z2228 107),Z3559⟩,⟨⟨(R u16 Z367 16),Z5566,(R u16 Z367 16),(R u16 Z367 16)⟩,Z1412,(R u113 Z2518 113),Z3877⟩,⟨⟨(R u109 Z659 109),(R Z6880 u54 54),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1605,Z2828,Z4512⟩,⟨⟨Z1009,(R Z7419 u54 54),Z1009,Z1009⟩,Z1885,Z3099,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5077 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,Z7507,Z1094,Z1094⟩,Z2041,(R u62 (R (R (R Z3184 u30 30) u46 46) u54 54) 62)⟩,⟨⟨Z247,Z5197,Z247,Z247⟩,⟨(R Z1253 u120 120),(R Z7766 u92 92),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u112 (R u107 Z2273 107) 112),Z3671⟩,⟨⟨Z488,Z5760,Z488,Z488⟩,(R Z1489 u30 30),(R u113 Z2614 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7018 u54 54),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u16 Z1631 16),(R u56 (R Z2866 u54 54) 56),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5101 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,(R Z7608 u54 54),Z1149,Z1149⟩,(R u112 Z2080 112),(R u62 Z3265 62)⟩,⟨⟨Z328,Z5339,Z328,Z328⟩,⟨Z1310,Z7836,Z1310,Z1310⟩,(R u109 Z2324 109),Z3719⟩,⟨⟨(R u107 Z542 107),(R Z6658 u54 54),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R Z2676 u120 120),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨Z968,(R Z7132 u92 92),Z968,Z968⟩,(R u38 Z1743 38),(R Z2993 u126 126),Z4867⟩⟩,⟨⟨⟨Z159,(R (R Z5124 u14 14) u78 78),Z159,Z159⟩,⟨Z1195,Z7665,Z1195,Z1195⟩,Z2202,Z3324⟩,⟨⟨Z347,Z5416,Z347,Z347⟩,Z1353,(R u113 Z2506 113),Z3831⟩,⟨⟨Z589,(R Z6819 u92 92),Z589,Z589⟩,Z1586,(R (R Z2783 u102 102) u120 120),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z996,(R Z7256 u92 92),Z996,Z996⟩,Z1862,(R u107 Z3044 107),Z4927⟩⟩,⟨⟨⟨Z189,(R (R Z5150 u14 14) u78 78),Z189,Z189⟩,⟨Z1218,Z7711,Z1218,Z1218⟩,(R u107 Z2234 107),Z3574⟩,⟨⟨Z386,Z5595,Z386,Z386⟩,Z1417,(R u113 Z2549 113),Z3881⟩,⟨⟨(R Z665 u78 78),(R Z6913 u54 54),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1609,(R Z2835 u120 120),Z4554⟩,⟨⟨Z1031,(R Z7430 u54 54),Z1031,Z1031⟩,Z1889,(R Z3103 u92 92),(R (R Z5057 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5082 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z7526 u92 92),Z1101,Z1101⟩,(R Z2047 u111 111),Z3235⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5271,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1279,(R Z7804 u54 54),Z1279,Z1279⟩,(R u107 Z2277 107),Z3680⟩,⟨⟨Z500,Z5804,Z500,Z500⟩,(R u94 Z1497 94),(R u56 Z2639 56),Z4088⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7036,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1647 u30 30),(R u113 Z2934 113),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5105 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,(R Z7633 u92 92),Z1173,Z1173⟩,(R (R Z2098 u102 102) u120 120),Z3271⟩,⟨⟨Z332,Z5345,Z332,Z332⟩,⟨Z1317,(R Z7844 u54 54),Z1317,Z1317⟩,(R (R u109 Z2328 109) u111 111),Z3738⟩,⟨⟨(R u107 Z551 107),Z6719,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1574,(R u49 Z2694 49),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z980,(R Z7154 u54 54),Z980,Z980⟩,(R Z1779 u102 102),(R Z2998 u126 126),(R (R Z4905 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5129 u14 14) u78 78),Z175,Z175⟩,⟨Z1199,Z7672,Z1199,Z1199⟩,Z2206,Z3433⟩,⟨⟨Z351,Z5461,Z351,Z351⟩,Z1383,(R u113 Z2510 113),Z3861⟩,⟨⟨(R Z613 u80 80),(R Z6829 u92 92),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1591,Z2787,Z4304⟩,⟨⟨Z1001,Z7290,Z1001,Z1001⟩,Z1870,Z3073,Z4988⟩⟩,⟨⟨⟨Z193,(R (R Z5158 u14 14) u78 78),Z193,Z193⟩,⟨Z1228,(R Z7745 u92 92),Z1228,Z1228⟩,(R (R u107 Z2241 107) u111 111),Z3596⟩,⟨⟨(R Z400 u80 80),Z5614,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1422,(R u113 Z2553 113),Z3885⟩,⟨⟨Z750,Z6960,Z750,Z750⟩,Z1613,Z2839,Z4568⟩,⟨⟨Z1038,(R (R Z7449 u54 54) u92 92),Z1038,Z1038⟩,(R Z1939 u102 102),(R u62 (R u45 Z3111 45) 62),(R (R Z5061 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5089 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1130 94),(R Z7561 u54 54),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u56 (R u38 Z2052 38) 56),Z3246⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z5313,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1292,Z7817,Z1292,Z1292⟩,(R u45 Z2310 45),Z3686⟩,⟨⟨(R Z507 u78 78),Z5851,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1507,Z2648,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z923,Z7092,Z923,Z923⟩,(R u94 Z1666 94),(R u62 Z2959 62),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R Z7647 u92 92),Z1181,Z1181⟩,(R u109 (R u107 Z2129 107) 109),(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨Z336,Z5357,Z336,Z336⟩,⟨Z1327,Z7852,Z1327,Z1327⟩,(R u45 (R u43 Z2395 43) 45),Z3769⟩,⟨⟨(R u107 Z558 107),(R Z6760 u54 54),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1578,(R u113 Z2714 113),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z986,Z7191,Z986,Z986⟩,(R u43 Z1789 43),(R u43 Z3018 43),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z5137 u14 14) u78 78),Z180,Z180⟩,⟨Z1206,Z7681,Z1206,Z1206⟩,(R u43 Z2216 43),Z3465⟩,⟨⟨Z356,Z5526,Z356,Z356⟩,(R Z1408 u92 92),(R u113 Z2514 113),Z3873⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6846 u92 92),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1601,(R u56 Z2796 56),Z4448⟩,⟨⟨Z1005,(R Z7401 u92 92),Z1005,Z1005⟩,Z1879,Z3078,Z5012⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5172 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1233,(R Z7753 u92 92),Z1233,Z1233⟩,(R u43 Z2246 43),Z3617⟩,⟨⟨(R Z405 u80 80),Z5642,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1426,(R u113 Z2558 113),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6972 u92 92),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1617,(R u56 Z2849 56),Z4612⟩,⟨⟨Z1044,(R Z7464 u54 54),Z1044,Z1044⟩,Z2017,(R u109 Z3143 109),(R (R Z5066 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5074 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,(R Z7485 u54 54),Z1090,Z1090⟩,Z2029,(R u62 (R (R Z3181 u30 30) u46 46) 62)⟩,⟨⟨(R u65 Z237 65),(R (R Z5191 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1244,(R (R Z7763 u54 54) u92 92),Z1244,Z1244⟩,(R u107 Z2270 107),Z3654⟩,⟨⟨Z455,Z5706,Z455,Z455⟩,Z1432,(R u113 Z2604 113),(R (R Z4049 u14 14) u78 78)⟩,⟨⟨(R u16 Z785 16),(R Z6996 u92 92),(R u16 Z785 16),(R u16 Z785 16)⟩,Z1622,(R u56 (R Z2863 u54 54) 56),Z4736⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5095 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1141 94),Z7577,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u38 Z2062 38),(R Z3262 u111 111)⟩,⟨⟨Z315,Z5330,Z315,Z315⟩,⟨Z1306,(R Z7829 u54 54),Z1306,Z1306⟩,(R u109 Z2316 109),Z3713⟩,⟨⟨(R u43 Z519 43),(R Z6562 u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u94 Z1556 94),Z2670,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z936,(R Z7124 u54 54),Z936,Z936⟩,(R u113 (R u65 Z1723 65) 113),Z2987,Z4806⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5118 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z7661,Z1190,Z1190⟩,(R Z2176 u46 46),(R u112 Z3309 112)⟩,⟨⟨Z344,Z5384,Z344,Z344⟩,(R u94 Z1350 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),Z3828⟩,⟨⟨Z579,Z6794,Z579,Z579⟩,Z1583,(R u113 Z2726 113),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z992,Z7246,Z992,Z992⟩,Z1837,(R u107 Z3037 107),(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z5145 u14 14) u78 78),Z185,Z185⟩,⟨(R u56 Z1214 56),Z7687,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2229 107),Z3564⟩,⟨⟨(R u16 Z370 16),Z5576,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1414,(R u113 Z2519 113),Z3878⟩,⟨⟨(R u109 Z660 109),Z6883,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1606,Z2831,Z4514⟩,⟨⟨Z1021,Z7423,Z1021,Z1021⟩,Z1886,(R Z3100 u92 92),Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5078 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z7509,Z1095,Z1095⟩,(R Z2043 u111 111),Z3211⟩,⟨⟨(R u38 Z263 38),Z5207,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1254,(R Z7768 u92 92),Z1254,Z1254⟩,(R u112 (R u107 Z2274 107) 112),Z3672⟩,⟨⟨Z489,Z5773,Z489,Z489⟩,(R Z1490 u30 30),(R u113 Z2616 113),Z4072⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7023 u54 54),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u16 Z1633 16),(R u113 Z2921 113),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5102 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,(R Z7627 u54 54),Z1151,Z1151⟩,Z2082,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨Z329,Z5340,Z329,Z329⟩,⟨Z1311,(R Z7837 u54 54),Z1311,Z1311⟩,(R u109 Z2325 109),Z3722⟩,⟨⟨(R u107 Z545 107),(R Z6674 u54 54),(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R u94 (R Z1571 u78 78) 94) u126 126),(R Z2677 u120 120),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z970,(R (R Z7133 u54 54) u92 92),Z970,Z970⟩,(R u38 Z1748 38),(R Z2994 u126 126),Z4869⟩⟩,⟨⟨⟨Z161,(R (R Z5126 u14 14) u78 78),Z161,Z161⟩,⟨Z1196,Z7666,Z1196,Z1196⟩,Z2203,Z3325⟩,⟨⟨Z348,Z5436,Z348,Z348⟩,Z1360,(R u113 Z2507 113),Z3858⟩,⟨⟨Z593,Z6821,Z593,Z593⟩,Z1587,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z998,Z7271,Z998,Z998⟩,Z1863,(R u107 Z3045 107),Z4946⟩⟩,⟨⟨⟨Z190,(R (R Z5151 u14 14) u78 78),Z190,Z190⟩,⟨(R u56 Z1219 56),(R Z7714 u54 54),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u107 Z2238 107),Z3579⟩,⟨⟨Z389,Z5608,Z389,Z389⟩,Z1418,(R u113 Z2550 113),Z3882⟩,⟨⟨Z724,Z6935,Z724,Z724⟩,Z1610,(R Z2836 u120 120),Z4556⟩,⟨⟨Z1034,(R Z7434 u92 92),Z1034,Z1034⟩,Z1890,(R Z3104 u92 92),(R (R Z5058 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5085 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z7529 u92 92),Z1107,Z1107⟩,(R Z2048 u111 111),Z3236⟩,⟨⟨(R Z296 u102 102),Z5274,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1281,Z7806,Z1281,Z1281⟩,(R u107 Z2278 107),Z3682⟩,⟨⟨Z501,Z5806,Z501,Z501⟩,(R u94 Z1500 94),(R u56 Z2645 56),Z4100⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7078 u54 54),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u94 Z1653 94),(R u113 Z2937 113),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5106 u14 14) u78 78),Z87,Z87⟩,⟨Z1177,Z7636,Z1177,Z1177⟩,(R u45 (R u43 Z2103 43) 45),(R u56 Z3273 56)⟩,⟨⟨Z333,Z5349,Z333,Z333⟩,⟨Z1321,(R Z7845 u54 54),Z1321,Z1321⟩,(R u112 (R u109 Z2356 109) 112),Z3739⟩,⟨⟨(R u107 Z554 107),Z6723,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1575,(R u113 Z2708 113),(R (R Z4149 u14 14) u78 78)⟩,⟨⟨Z983,(R Z7167 u54 54),Z983,Z983⟩,(R Z1780 u102 102),Z2999,(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z5131 u14 14) u78 78),Z176,Z176⟩,⟨Z1201,(R Z7674 u54 54),Z1201,Z1201⟩,(R u43 Z2210 43),Z3460⟩,⟨⟨Z352,Z5478,Z352,Z352⟩,Z1385,(R u113 Z2511 113),Z3862⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6840 u92 92),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1592,(R u56 Z2790 56),Z4360⟩,⟨⟨Z1002,Z7291,Z1002,Z1002⟩,Z1873,Z3074,Z4996⟩⟩,⟨⟨⟨Z194,(R (R Z5159 u14 14) u78 78),Z194,Z194⟩,⟨Z1229,(R Z7746 u92 92),Z1229,Z1229⟩,Z2242,Z3614⟩,⟨⟨(R Z401 u80 80),Z5624,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1423,(R u113 Z2554 113),Z3886⟩,⟨⟨Z767,(R Z6961 u92 92),Z767,Z767⟩,Z1614,(R u56 Z2845 56),Z4586⟩,⟨⟨(R Z1040 u92 92),(R Z7450 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R (R (R u38 Z1964 38) u46 46) u54 54),(R u62 (R u45 Z3113 45) 62),(R (R Z5062 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5090 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1132 94),(R Z7563 u54 54),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u38 Z2053 38),Z3255⟩,⟨⟨Z300,Z5324,Z300,Z300⟩,⟨Z1301,(R Z7823 u54 54),Z1301,Z1301⟩,(R u45 Z2311 45),Z3707⟩,⟨⟨(R Z508 u78 78),Z6006,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1518,Z2663,(R (R Z4126 u14 14) u78 78)⟩,⟨⟨Z930,(R Z7108 u92 92),Z930,Z930⟩,(R (R Z1676 u80 80) u92 92),Z2962,(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5114 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,(R (R Z7648 u54 54) u92 92),Z1182,Z1182⟩,(R u109 (R u107 Z2139 107) 109),(R u56 Z3282 56)⟩,⟨⟨Z340,Z5362,Z340,Z340⟩,(R Z1330 u30 30),(R u112 Z2475 112),Z3771⟩,⟨⟨Z559,Z6779,Z559,Z559⟩,Z1579,(R u113 Z2718 113),(R (R Z4153 u14 14) u78 78)⟩,⟨⟨Z988,(R Z7192 u92 92),Z988,Z988⟩,(R u107 Z1815 107),(R u107 Z3028 107),(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z5138 u14 14) u78 78),Z181,Z181⟩,⟨Z1207,(R Z7682 u54 54),Z1207,Z1207⟩,(R u43 Z2217 43),Z3473⟩,⟨⟨(R u16 Z358 16),Z5529,(R u16 Z358 16),(R u16 Z358 16)⟩,(R Z1409 u92 92),(R u113 Z2515 113),Z3874⟩,⟨⟨Z618,(R Z6859 u54 54),Z618,Z618⟩,Z1602,(R u56 Z2797 56),Z4476⟩,⟨⟨Z1006,Z7406,Z1006,Z1006⟩,Z1880,Z3080,Z5014⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5175 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z7755 u54 54) u92 92),Z1235,Z1235⟩,(R u43 Z2250 43),Z3619⟩,⟨⟨(R u1 Z414 1),Z5651,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1427,(R u49 Z2588 49),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6974,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1618,(R u56 Z2858 56),Z4620⟩,⟨⟨Z1065,Z7465,Z1065,Z1065⟩,Z2018,(R u109 Z3145 109),(R (R Z5067 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5075 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z7488,Z1091,Z1091⟩,Z2032,(R u62 (R (R (R Z3182 u30 30) u46 46) u54 54) 62)⟩,⟨⟨(R u65 Z239 65),Z5194,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1251 u120 120),(R (R Z7764 u54 54) u92 92),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u107 Z2271 107),Z3656⟩,⟨⟨Z459,Z5708,Z459,Z459⟩,Z1433,(R u113 Z2605 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨(R u16 Z794 16),(R (R Z6997 u54 54) u92 92),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1623,(R u56 (R Z2864 u54 54) 56),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5096 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1144,(R (R Z7593 u54 54) u92 92),Z1144,Z1144⟩,(R u56 (R u38 Z2065 38) 56),(R Z3263 u111 111)⟩,⟨⟨Z318,Z5333,Z318,Z318⟩,⟨Z1307,Z7831,Z1307,Z1307⟩,(R u109 Z2317 109),Z3716⟩,⟨⟨(R u43 Z522 43),Z6609,(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R u94 (R Z1568 u78 78) 94) u126 126),Z2674,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z941,Z7125,Z941,Z941⟩,Z1731,Z2988,Z4812⟩⟩,⟨⟨⟨Z141,(R (R Z5120 u14 14) u78 78),Z141,Z141⟩,⟨Z1192,(R Z7663 u54 54),Z1192,Z1192⟩,(R Z2177 u46 46),(R (R Z3312 u120 120) u126 126)⟩,⟨⟨Z345,Z5389,Z345,Z345⟩,(R u94 Z1351 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),Z3829⟩,⟨⟨(R u16 Z582 16),Z6801,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1584,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z993,(R (R Z7253 u54 54) u92 92),Z993,Z993⟩,Z1858,(R u107 Z3041 107),(R (R Z4918 u14 14) u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z5147 u14 14) u78 78),Z186,Z186⟩,⟨(R u56 Z1216 56),(R Z7695 u92 92),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2230 107),Z3569⟩,⟨⟨Z380,Z5585,Z380,Z380⟩,Z1415,(R u113 Z2521 113),Z3879⟩,⟨⟨(R u109 Z663 109),Z6889,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1607,Z2833,Z4516⟩,⟨⟨Z1025,(R Z7424 u92 92),Z1025,Z1025⟩,Z1887,(R Z3101 u92 92),Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5079 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,Z7511,Z1096,Z1096⟩,(R Z2044 u111 111),Z3232⟩,⟨⟨Z276,Z5210,Z276,Z276⟩,⟨Z1255,Z7797,Z1255,Z1255⟩,(R u112 (R u107 Z2275 107) 112),Z3675⟩,⟨⟨Z495,Z5776,Z495,Z495⟩,(R u94 Z1493 94),(R u113 Z2617 113),Z4076⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7032 u54 54),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u16 Z1642 16),(R u113 Z2924 113),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5103 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R Z7628 u54 54),Z1160,Z1160⟩,(R u112 Z2084 112),(R u62 Z3268 62)⟩,⟨⟨Z330,Z5341,Z330,Z330⟩,⟨Z1315,(R Z7839 u54 54),Z1315,Z1315⟩,(R u109 Z2326 109),Z3733⟩,⟨⟨(R u107 Z547 107),(R Z6690 u54 54),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1572,(R Z2679 u120 120),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨Z971,(R Z7134 u92 92),Z971,Z971⟩,Z1772,(R Z2995 u126 126),Z4902⟩⟩,⟨⟨⟨Z172,(R (R Z5127 u14 14) u78 78),Z172,Z172⟩,⟨Z1197,(R Z7669 u54 54),Z1197,Z1197⟩,Z2204,Z3337⟩,⟨⟨Z349,Z5442,Z349,Z349⟩,Z1361,(R u113 Z2508 113),Z3859⟩,⟨⟨Z606,Z6824,Z606,Z606⟩,Z1588,(R (R Z2785 u102 102) u126 126),(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z999,Z7281,Z999,Z999⟩,Z1867,Z3047,Z4978⟩⟩,⟨⟨⟨Z191,(R (R Z5154 u14 14) u78 78),Z191,Z191⟩,⟨(R u56 Z1220 56),(R Z7729 u54 54),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u107 Z2239 107),Z3589⟩,⟨⟨Z392,Z5610,Z392,Z392⟩,Z1419,(R u113 Z2551 113),Z3883⟩,⟨⟨(R u16 Z727 16),(R Z6936 u92 92),(R u16 Z727 16),(R u16 Z727 16)⟩,Z1611,(R Z2837 u120 120),Z4562⟩,⟨⟨(R Z1036 u92 92),Z7442,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u45 (R u38 Z1892 38) 45),Z3105,(R (R Z5059 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5087 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1123 94),Z7545,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z2049,Z3237⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5276,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1283,(R Z7808 u54 54),Z1283,Z1283⟩,(R u45 Z2307 45),Z3683⟩,⟨⟨Z505,Z5815,Z505,Z505⟩,(R u94 Z1501 94),(R u56 Z2646 56),Z4120⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7085 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u94 Z1655 94),Z2946,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5108 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1178,Z7642,Z1178,Z1178⟩,(R u45 (R u43 Z2114 43) 45),(R u62 (R u56 Z3275 56) 62)⟩,⟨⟨Z334,Z5351,Z334,Z334⟩,⟨Z1322,(R Z7850 u54 54),Z1322,Z1322⟩,(R u45 (R u43 Z2393 43) 45),Z3756⟩,⟨⟨(R u107 Z556 107),(R Z6727 u54 54),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1576,(R u113 Z2712 113),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨Z984,Z7170,Z984,Z984⟩,(R Z1782 u102 102),(R u43 Z3005 43),(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5132 u14 14) u78 78),Z178,Z178⟩,⟨Z1203,Z7676,Z1203,Z1203⟩,(R u43 Z2212 43),Z3462⟩,⟨⟨Z353,Z5498,Z353,Z353⟩,Z1403,(R u113 Z2512 113),Z3863⟩,⟨⟨(R Z615 u92 92),(R Z6843 u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1599,(R u56 Z2793 56),Z4384⟩,⟨⟨Z1003,Z7292,Z1003,Z1003⟩,Z1875,Z3075,Z4999⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5162 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1230,(R Z7747 u92 92),Z1230,Z1230⟩,(R u43 Z2244 43),Z3615⟩,⟨⟨(R Z403 u80 80),Z5635,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1424,(R u113 Z2556 113),Z3976⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6967 u54 54),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1615,(R u56 Z2846 56),Z4588⟩,⟨⟨(R Z1041 u92 92),(R Z7451 u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R (R (R u38 Z1967 38) u46 46) u54 54),(R u62 (R u45 Z3115 45) 62),(R (R Z5063 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5091 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1135 94),Z7567,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u56 Z2055 56),(R Z3258 u111 111)⟩,⟨⟨Z308,Z5327,Z308,Z308⟩,⟨Z1302,Z7825,Z1302,Z1302⟩,(R (R u45 Z2312 45) u46 46),Z3708⟩,⟨⟨(R Z510 u78 78),Z6470,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u94 Z1546 94),Z2664,(R (R Z4128 u14 14) u78 78)⟩,⟨⟨Z932,(R Z7114 u54 54),Z932,Z932⟩,(R u49 (R u1 Z1688 1) 49),(R u62 Z2965 62),(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5115 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,(R Z7650 u92 92),Z1184,Z1184⟩,(R u109 (R u107 Z2141 107) 109),(R u112 Z3296 112)⟩,⟨⟨Z341,Z5372,Z341,Z341⟩,(R u94 Z1339 94),(R u112 (R Z2482 u111 111) 112),Z3773⟩,⟨⟨Z565,Z6781,Z565,Z565⟩,Z1580,(R u113 Z2719 113),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z989,Z7200,Z989,Z989⟩,(R u107 Z1819 107),(R u107 Z3031 107),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z5139 u14 14) u78 78),Z182,Z182⟩,⟨Z1209,(R Z7683 u54 54),Z1209,Z1209⟩,(R u43 Z2222 43),Z3521⟩,⟨⟨(R u16 Z361 16),Z5544,(R u16 Z361 16),(R u16 Z361 16)⟩,(R Z1410 u92 92),(R u113 Z2516 113),Z3875⟩,⟨⟨(R u45 Z634 45),(R Z6865 u54 54),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1603,Z2807,Z4480⟩,⟨⟨Z1007,Z7412,Z1007,Z1007⟩,Z1882,Z3083,Z5018⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5177 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1238,(R (R Z7759 u54 54) u92 92),Z1238,Z1238⟩,(R u43 Z2251 43),Z3620⟩,⟨⟨(R u65 Z434 65),Z5669,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1428,(R u49 Z2591 49),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R Z776 u111 111),(R Z6978 u54 54),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1619,(R u56 Z2859 56),Z4684⟩,⟨⟨Z1070,Z7467,Z1070,Z1070⟩,Z2020,(R u109 Z3147 109),(R (R Z5070 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5076 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z7502 u92 92),Z1093,Z1093⟩,Z2038,(R u62 (R (R (R Z3183 u30 30) u46 46) u54 54) 62)⟩,⟨⟨Z244,Z5195,Z244,Z244⟩,⟨(R Z1252 u120 120),(R (R Z7765 u54 54) u92 92),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u107 Z2272 107),Z3658⟩,⟨⟨Z475,Z5751,Z475,Z475⟩,Z1466,(R u113 Z2613 113),(R (R Z4051 u14 14) u78 78)⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u48 48),(R Z7012 u54 54),(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,Z1625,(R u56 Z2865 56),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5099 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z7595 u92 92),Z1148,Z1148⟩,(R u56 Z2068 56),Z3264⟩,⟨⟨Z320,Z5337,Z320,Z320⟩,⟨Z1309,(R Z7833 u54 54),Z1309,Z1309⟩,(R u109 Z2323 109),Z3718⟩,⟨⟨(R u43 Z531 43),(R Z6613 u54 54),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R u94 (R Z1569 u78 78) 94) u126 126),(R Z2675 u120 120),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z967,(R Z7129 u92 92),Z967,Z967⟩,(R u38 Z1742 38),Z2992,Z4846⟩⟩,⟨⟨⟨Z158,(R (R Z5121 u14 14) u78 78),Z158,Z158⟩,⟨Z1193,Z7664,Z1193,Z1193⟩,(R Z2178 u46 46),Z3322⟩,⟨⟨Z346,Z5402,Z346,Z346⟩,(R u94 Z1352 94),(R u49 Z2505 49),Z3830⟩,⟨⟨(R u16 Z584 16),Z6803,(R u16 Z584 16),(R u16 Z584 16)⟩,Z1585,(R (R Z2782 u120 120) u126 126),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z994,(R Z7255 u92 92),Z994,Z994⟩,Z1859,(R u107 Z3042 107),(R (R Z4920 u14 14) u78 78)⟩⟩,⟨⟨⟨Z187,(R (R Z5148 u14 14) u78 78),Z187,Z187⟩,⟨(R u56 Z1217 56),Z7709,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u107 Z2233 107),Z3572⟩,⟨⟨Z385,Z5591,Z385,Z385⟩,Z1416,(R u49 Z2525 49),Z3880⟩,⟨⟨(R u109 Z664 109),(R Z6897 u54 54),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1608,(R Z2834 u120 120),Z4552⟩,⟨⟨Z1027,Z7429,Z1027,Z1027⟩,Z1888,(R Z3102 u92 92),Z5055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5081 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z7512 u92 92),Z1098,Z1098⟩,(R Z2046 u111 111),Z3234⟩,⟨⟨Z285,Z5268,Z285,Z285⟩,⟨Z1267,(R Z7799 u54 54),Z1267,Z1267⟩,(R u107 Z2276 107),Z3677⟩,⟨⟨Z499,Z5778,Z499,Z499⟩,(R u94 Z1494 94),Z2628,Z4084⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7033 u54 54),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u16 Z1644 16),(R u113 Z2928 113),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5104 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R Z7629 u54 54),Z1161,Z1161⟩,(R u112 Z2093 112),(R u56 Z3269 56)⟩,⟨⟨Z331,Z5343,Z331,Z331⟩,⟨Z1316,(R Z7843 u54 54),Z1316,Z1316⟩,(R u109 Z2327 109),Z3735⟩,⟨⟨(R u107 Z548 107),Z6713,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1573,(R Z2680 u120 120),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z979,Z7149,Z979,Z979⟩,(R Z1778 u102 102),(R Z2997 u126 126),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z5128 u14 14) u78 78),Z173,Z173⟩,⟨Z1198,Z7670,Z1198,Z1198⟩,Z2205,Z3432⟩,⟨⟨Z350,Z5451,Z350,Z350⟩,Z1362,(R u113 Z2509 113),Z3860⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6825 u54 54),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1590,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4262⟩,⟨⟨Z1000,(R Z7289 u54 54),Z1000,Z1000⟩,Z1869,Z3052,Z4979⟩⟩,⟨⟨⟨Z192,(R (R Z5156 u14 14) u78 78),Z192,Z192⟩,⟨(R u56 Z1221 56),(R (R Z7744 u54 54) u92 92),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u107 Z2240 107),Z3591⟩,⟨⟨Z398,Z5611,Z398,Z398⟩,Z1420,(R u113 Z2552 113),Z3884⟩,⟨⟨(R u16 Z732 16),(R Z6942 u54 54),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1612,(R Z2838 u120 120),Z4566⟩,⟨⟨(R Z1037 u92 92),(R Z7448 u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 Z1931 109),(R u62 (R u45 Z3108 45) 62),(R (R Z5060 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5088 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1126 94),Z7558,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u38 Z2050 38),Z3241⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5311,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1286,(R Z7812 u54 54),Z1286,Z1286⟩,(R u45 Z2309 45),Z3684⟩,⟨⟨(R Z506 u78 78),Z5842,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1506,(R u56 Z2647 56),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z920,Z7087,Z920,Z920⟩,Z1660,(R u62 Z2958 62),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5109 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,(R Z7644 u92 92),Z1180,Z1180⟩,(R u45 (R u43 Z2115 43) 45),(R u62 Z3277 62)⟩,⟨⟨Z335,Z5352,Z335,Z335⟩,⟨Z1323,(R Z7851 u54 54),Z1323,Z1323⟩,(R u45 (R u43 Z2394 43) 45),Z3763⟩,⟨⟨(R u107 Z557 107),Z6736,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1577,(R u113 Z2713 113),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z985,Z7172,Z985,Z985⟩,Z1784,(R u43 Z3009 43),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z5135 u14 14) u78 78),Z179,Z179⟩,⟨(R u56 Z1205 56),(R Z7678 u54 54),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u43 Z2213 43),Z3464⟩,⟨⟨(R u16 Z355 16),Z5507,(R u16 Z355 16),(R u16 Z355 16)⟩,(R Z1407 u92 92),(R u113 Z2513 113),Z3864⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6844 u54 54) u92 92),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1600,(R u56 Z2795 56),Z4420⟩,⟨⟨Z1004,Z7399,Z1004,Z1004⟩,Z1876,Z3077,Z5001⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5164 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1232,(R (R Z7750 u54 54) u92 92),Z1232,Z1232⟩,(R u43 Z2245 43),Z3616⟩,⟨⟨(R Z404 u80 80),Z5637,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1425,(R u113 Z2557 113),(R (R Z3977 u14 14) u78 78)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6971,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1616,(R u56 Z2847 56),Z4600⟩,⟨⟨Z1042,(R Z7452 u92 92),Z1042,Z1042⟩,(R (R (R u38 Z1969 38) u46 46) u54 54),(R u45 Z3121 45),(R (R Z5064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5092 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1136 94),(R Z7568 u92 92),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u56 Z2059 56),(R Z3260 u111 111)⟩,⟨⟨Z309,Z5328,Z309,Z309⟩,⟨Z1304,(R Z7827 u54 54),Z1304,Z1304⟩,(R u109 Z2314 109),Z3710⟩,⟨⟨(R Z511 u78 78),(R Z6478 u54 54),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u94 Z1547 94),Z2668,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z933,Z7117,Z933,Z933⟩,(R u113 (R u65 Z1714 65) 113),Z2975,Z4786⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5116 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R Z7651 u92 92),Z1186,Z1186⟩,Z2155,Z3297⟩,⟨⟨Z342,Z5381,Z342,Z342⟩,(R u94 Z1340 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3826⟩,⟨⟨(R u16 Z576 16),Z6788,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1581,(R u113 Z2720 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z990,Z7201,Z990,Z990⟩,(R u107 Z1828 107),(R u107 Z3033 107),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨Z183,(R (R Z5141 u14 14) u78 78),Z183,Z183⟩,⟨(R u56 Z1210 56),(R Z7684 u54 54),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u43 Z2225 43),Z3540⟩,⟨⟨(R u16 Z364 16),Z5550,(R u16 Z364 16),(R u16 Z364 16)⟩,(R Z1411 u92 92),(R u113 Z2517 113),Z3876⟩,⟨⟨(R u109 Z657 109),Z6875,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1604,Z2827,Z4492⟩,⟨⟨Z1008,(R Z7413 u92 92),Z1008,Z1008⟩,Z1884,Z3089,Z5020⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5180 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,(R Z7761 u92 92),Z1239,Z1239⟩,(R u43 Z2252 43),Z3652⟩,⟨⟨(R u65 Z437 65),Z5671,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1429,(R u113 Z2602 113),Z4016⟩,⟨⟨(R u16 Z782 16),Z6981,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1620,(R u56 (R Z2861 u54 54) 56),Z4692⟩,⟨⟨Z1071,(R Z7479 u54 54),Z1071,Z1071⟩,Z2021,(R Z3153 u126 126),(R (R Z5072 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23279 ok23279)
