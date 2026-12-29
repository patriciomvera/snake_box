import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33624 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33484548789) (lf 12943168139314) (lf 3589)) (node (lf 15692244011652) (lf 26210220048) (lf 15692244011652) (lf 15692244011652)) (node (lf 17062194719) (lf 23126917150) (lf 17062194719) (lf 17062194719)) (node (lf 108235) (lf 14312731057160) (lf 108235) (lf 108235))) (node (node (lf 40705675) (lf 66448109) (lf 8390129521055848) (lf 40705675)) (node (lf 45438603) (lf 33874049120) (lf 45438603) (lf 45438603)) (node (lf 5912387943877871624) (lf 17066620928052) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342725) (lf 6907838048785420) (lf 64342725) (lf 64342725))) (node (node (lf 10876099081) (lf 216361) (lf 10876099081) (lf 10876099081)) (node (lf 29647377) (lf 6344752262828056) (lf 29647377) (lf 29647377)) (node (lf 28105873039) (lf 16246153730062) (lf 28105873039) (lf 28105873039)) (node (lf 62248619) (lf 6697969839011860) (lf 62248619) (lf 62248619))) (node (node (lf 14955017) (lf 210263) (lf 14955017) (lf 14955017)) (node (lf 5588619561984085014) (lf 33331146780) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 29718055573) (lf 14525357653042) (lf 29718055573) (lf 29718055573)) (node (lf 8953355324476590) (lf 12254361707558) (lf 8953355324476590) (lf 8953355324476590)))) (node (node (node (lf 99987) (lf 65400551) (lf 8389847395389490) (lf 99987)) (node (lf 24607805063) (lf 21223980060) (lf 24607805063) (lf 24607805063)) (node (lf 32313) (lf 17338547093534) (lf 32313) (lf 32313)) (node (lf 32815645) (lf 12941557517320) (lf 32815645) (lf 32815645))) (node (node (lf 27552717445) (lf 66973375) (lf 27552717445) (lf 27552717445)) (node (lf 31859235469) (lf 14175560022032) (lf 31859235469) (lf 31859235469)) (node (lf 54368971) (lf 14595934693452) (lf 54368971) (lf 54368971)) (node (lf 62770887) (lf 11289065703438) (lf 62770887) (lf 62770887))) (node (node (lf 13380115) (lf 197939) (lf 13380115) (lf 13380115)) (node (lf 63792787) (lf 7471614250740760) (lf 63792787) (lf 63792787)) (node (lf 10892384785) (lf 15346766466084) (lf 10892384785) (lf 10892384785)) (node (lf 34020383467) (lf 8385310030842916) (lf 34020383467) (lf 34020383467))) (node (node (lf 16005645) (lf 204131) (lf 16005645) (lf 16005645)) (node (lf 16255315497) (lf 14180391872540) (lf 16255315497) (lf 16255315497)) (node (lf 114393) (lf 31730751544) (lf 114393) (lf 114393)) (node (lf 12955629021876304) (lf 12254898578474) (lf 12955629021876304) (lf 12955629021876304)))) (node (node (node (lf 51726981) (lf 13237654558650424) (lf 14319978842168) (lf 51726981)) (node (lf 14105727527) (lf 33337176092) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336935760900) (lf 8740315387177000) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 58983) (lf 16791473513480) (lf 58983) (lf 58983))) (node (node (lf 27821153931) (lf 203659) (lf 27821153931) (lf 27821153931)) (node (lf 14914708015) (lf 12388858357776) (lf 14914708015) (lf 14914708015)) (node (lf 28105348805) (lf 28358748168) (lf 28105348805) (lf 28105348805)) (node (lf 6489131342348980264) (lf 11289871009812) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 4974933053049678340) (lf 211265) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 7664323093) (lf 12390725860380) (lf 7664323093) (lf 7664323093)) (node (lf 15192072721) (lf 16385209064484) (lf 15192072721) (lf 15192072721)) (node (lf 8882986311862476) (lf 16377276031012) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 25443869) (lf 209263) (lf 25443869) (lf 25443869)) (node (lf 50161307) (lf 14595394670620) (lf 50161307) (lf 50161307)) (node (lf 23374409) (lf 16383605267518) (lf 23374409) (lf 23374409)) (node (lf 30729779) (lf 25248690224) (lf 30729779) (lf 30729779)))) (node (node (node (lf 9808650761) (lf 129787) (lf 7331843665856572) (lf 9808650761)) (node (lf 31317118629) (lf 14044993460278) (lf 31317118629) (lf 31317118629)) (node (lf 20745735) (lf 33331146848) (lf 20745735) (lf 20745735)) (node (lf 30724709) (lf 5850795049756684) (lf 30724709) (lf 30724709))) (node (node (lf 7259957204161670) (lf 216337) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123997839) (lf 23125309464) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976836) (lf 32804497416) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 33483510441) (lf 15962810114068) (lf 33483510441) (lf 33483510441))) (node (node (lf 14433815) (lf 216393) (lf 14433815) (lf 14433815)) (node (lf 32932981397) (lf 14178781253660) (lf 32932981397) (lf 32932981397)) (node (lf 43603) (lf 28366627888) (lf 43603) (lf 43603)) (node (lf 32409245391) (lf 8597928093448228) (lf 32409245391) (lf 32409245391))) (node (node (lf 22051) (lf 221561) (lf 22051) (lf 22051)) (node (lf 16793233949) (lf 17482429013020) (lf 16793233949) (lf 16793233949)) (node (lf 47691) (lf 16799283079276) (lf 47691) (lf 47691)) (node (lf 16271059509) (lf 15968447265840) (lf 16271059509) (lf 16271059509))))) (node (node (node (node (lf 9735) (lf 8883537143515348) (lf 16241715605554) (lf 9735)) (node (lf 7394315783) (lf 26210254864) (lf 7394315783) (lf 7394315783)) (node (lf 50159263) (lf 12390737405982) (lf 50159263) (lf 50159263)) (node (lf 104091) (lf 19878914056) (lf 104091) (lf 104091))) (node (node (lf 53302923) (lf 34021431997) (lf 53302923) (lf 53302923)) (node (lf 61693611) (lf 5569595485728784) (lf 61693611) (lf 61693611)) (node (lf 29180138181) (lf 17066889363510) (lf 29180138181) (lf 29180138181)) (node (lf 118375) (lf 13487825772556) (lf 118375) (lf 118375))) (node (node (lf 12853769) (lf 204075) (lf 12853769) (lf 12853769)) (node (lf 15449483827) (lf 8737289582694424) (lf 15449483827) (lf 15449483827)) (node (lf 27836386959) (lf 28358762516) (lf 27836386959) (lf 27836386959)) (node (lf 65918635) (lf 8599300335509524) (lf 65918635) (lf 65918635))) (node (node (lf 29031214228) (lf 215387) (lf 29031214228) (lf 29031214228)) (node (lf 33201942183) (lf 12530312829980) (lf 33201942183) (lf 33201942183)) (node (lf 7755433910044820) (lf 16246163167282) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8953285932850350) (lf 13491315437606) (lf 8953285932850350) (lf 8953285932850350)))) (node (node (node (lf 9703941) (lf 66973415) (lf 8601365946358834) (lf 9703941)) (node (lf 12530342776454) (lf 26218093596) (lf 12530342776454) (lf 12530342776454)) (node (lf 31281) (lf 11979762719784) (lf 31281) (lf 31281)) (node (lf 33880910028) (lf 12942094390280) (lf 33880910028) (lf 33880910028))) (node (node (lf 14038137640068) (lf 66976505) (lf 14038137640068) (lf 14038137640068)) (node (lf 16243074880652) (lf 17336668010512) (lf 16243074880652) (lf 16243074880652)) (node (lf 54367883) (lf 17482160586828) (lf 54367883) (lf 54367883)) (node (lf 8671741968485542) (lf 13075775774734) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40708755) (lf 207155) (lf 40708755) (lf 40708755)) (node (lf 7664330277) (lf 7473126079240216) (lf 7664330277) (lf 7664330277)) (node (lf 15192072783) (lf 15348377084964) (lf 15192072783) (lf 15192072783)) (node (lf 34019333805) (lf 6907841270010916) (lf 34019333805) (lf 34019333805))) (node (node (lf 16530959) (lf 201065) (lf 16530959) (lf 16530959)) (node (lf 31748661) (lf 17066620905500) (lf 31748661) (lf 31748661)) (node (lf 108231) (lf 14525360274492) (lf 108231) (lf 108231)) (node (lf 12955628752379952) (lf 14316489175082) (lf 12955628752379952) (lf 12955628752379952)))) (node (node (node (lf 10228231) (lf 65399513) (lf 15970863194168) (lf 10228231)) (node (lf 7663276581) (lf 21231601182) (lf 7663276581) (lf 7663276581)) (node (lf 28641168005) (lf 23399022638) (lf 28641168005) (lf 28641168005)) (node (lf 118501) (lf 31972683784) (lf 118501) (lf 118501))) (node (node (lf 23529857679) (lf 220075) (lf 23529857679) (lf 23529857679)) (node (lf 14910510607) (lf 14038125811728) (lf 14910510607) (lf 14910510607)) (node (lf 27567950477) (lf 29974088712) (lf 27567950477) (lf 27567950477)) (node (lf 32407670473) (lf 7329639273875476) (lf 32407670473) (lf 32407670473))) (node (node (lf 24333593221) (lf 219457) (lf 24333593221) (lf 24333593221)) (node (lf 15719492133) (lf 14177439071260) (lf 15719492133) (lf 15719492133)) (node (lf 32401366729) (lf 29974093862) (lf 32401366729) (lf 32401366729)) (node (lf 8882779749193900) (lf 7330603494040612) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 15889) (lf 216433) (lf 15889) (lf 15889)) (node (lf 47011483) (lf 17344184225820) (lf 47011483) (lf 47011483)) (node (lf 31769177) (lf 15971289976900) (lf 31769177) (lf 31769177)) (node (lf 65923827) (lf 31165804592) (lf 65923827) (lf 65923827)))) (node (node (node (lf 4758337232222555140) (lf 128755) (lf 8388199470112828) (lf 4758337232222555140)) (node (lf 31182900388) (lf 14183106911304) (lf 31182900388) (lf 31182900388)) (node (lf 52792967) (lf 12530323844142) (lf 52792967) (lf 52792967)) (node (lf 28625477) (lf 5992632050796556) (lf 28625477) (lf 28625477))) (node (node (lf 74257) (lf 198949) (lf 74257) (lf 74257)) (node (lf 16378768215182) (lf 13764315330584) (lf 16378768215182) (lf 16378768215182)) (node (lf 8318657665534092) (lf 28356669452) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8742248285587624) (lf 12251945788436) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 40185479) (lf 216397) (lf 40185479) (lf 40185479)) (node (lf 16792832795796) (lf 17065010286620) (lf 16792832795796) (lf 16792832795796)) (node (lf 108179) (lf 29979867184) (lf 108179) (lf 108179)) (node (lf 32409243311) (lf 8388196248887332) (lf 32409243311) (lf 32409243311))) (node (node (lf 10280715587439138) (lf 212349) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 66419373) (lf 17483234322460) (lf 66419373) (lf 66419373)) (node (lf 42523) (lf 18803070984) (lf 42523) (lf 42523)) (node (lf 6705586425683814452) (lf 15969252575280) (lf 6705586425683814452) (lf 6705586425683814452))))) (node (node (node (node (lf 71301) (lf 8883330578753716) (lf 8386823738390578) (lf 71301)) (node (lf 5299825134215644166) (lf 13424765463576) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275684015) (lf 13765126950942) (lf 34275684015) (lf 34275684015)) (node (lf 25475669) (lf 22024308744) (lf 25475669) (lf 25475669))) (node (node (lf 9434636550935556) (lf 13449173917023294) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 23264578189) (lf 10877012555792) (lf 23264578189) (lf 23264578189)) (node (lf 8177645701663940) (lf 8458294947518536) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29150791) (lf 12250872046604) (lf 29150791) (lf 29150791))) (node (node (lf 4902734445166467080) (lf 215343) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 10774258872239122) (lf 14591654406168) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 7825252091006094) (lf 14525349788692) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16806894187) (lf 8390118246766612) (lf 16806894187) (lf 16806894187))) (node (node (lf 8140299) (lf 215393) (lf 8140299) (lf 8140299)) (node (lf 16929599868054) (lf 23379074076) (lf 16929599868054) (lf 16929599868054)) (node (lf 45639) (lf 28369254456) (lf 45639) (lf 45639)) (node (lf 15195757105) (lf 16789862903846) (lf 15195757105) (lf 15195757105)))) (node (node (node (lf 18094597) (lf 127609) (lf 15968178829368) (lf 18094597)) (node (lf 15829952974470) (lf 27669317148) (lf 15829952974470) (lf 15829952974470)) (node (lf 36419) (lf 8738253802859560) (lf 36419) (lf 36419)) (node (lf 48671) (lf 25517645832) (lf 48671) (lf 48671))) (node (node (lf 6316368399) (lf 34157490416) (lf 6316368399) (lf 6316368399)) (node (lf 6589011495) (lf 7189176125509648) (lf 6589011495) (lf 6589011495)) (node (lf 10354461197) (lf 16521157984340) (lf 10354461197) (lf 10354461197)) (node (lf 16267922985) (lf 13075775778830) (lf 16267922985) (lf 16267922985))) (node (node (lf 47003283) (lf 214327) (lf 47003283) (lf 47003283)) (node (lf 8201201173) (lf 8740313239693336) (lf 8201201173) (lf 8201201173)) (node (lf 15187876425) (lf 14525353983012) (lf 15187876425) (lf 15187876425)) (node (lf 32408717997) (lf 8596691142857764) (lf 32408717997) (lf 32408717997))) (node (node (lf 15277104901262) (lf 199021) (lf 15277104901262) (lf 15277104901262)) (node (lf 31748633) (lf 14043220831260) (lf 31748633) (lf 31748633)) (node (lf 126687) (lf 16246165788732) (lf 126687) (lf 126687)) (node (lf 63299305) (lf 8386822664648746) (lf 63299305) (lf 63299305)))) (node (node (node (lf 43851399) (lf 33356411) (lf 16248963387448) (lf 43851399)) (node (lf 14107824677) (lf 33331146819) (lf 14107824677) (lf 14107824677)) (node (lf 8036632798268098) (lf 17479219870774) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120551) (lf 14318905096200) (lf 120551) (lf 120551))) (node (node (lf 27824823947) (lf 198925) (lf 27824823947) (lf 27824823947)) (node (lf 25681548967) (lf 14587881629712) (lf 25681548967) (lf 25681548967)) (node (lf 28105345677) (lf 55341064) (lf 28105345677) (lf 28105345677)) (node (lf 31333388969) (lf 8314939138657300) (lf 31333388969) (lf 31333388969))) (node (node (lf 12389946041476) (lf 200005) (lf 12389946041476) (lf 12389946041476)) (node (lf 5552520258781464596) (lf 17063668104220) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 28105347729) (lf 14526159816742) (lf 28105347729) (lf 28105347729)) (node (lf 17075330607) (lf 13491047002148) (lf 17075330607) (lf 17075330607))) (node (node (lf 14865) (lf 205173) (lf 14865) (lf 14865)) (node (lf 17205419926682) (lf 27405621276) (lf 17205419926682) (lf 17205419926682)) (node (lf 56994505) (lf 15971293122640) (lf 56994505) (lf 56994505)) (node (lf 65922739) (lf 13081949796400) (lf 65922739) (lf 65922739)))) (node (node (node (lf 71179) (lf 16807942717) (lf 8319480261300286) (lf 71179)) (node (lf 20484589372426) (lf 14183643782220) (lf 20484589372426) (lf 20484589372426)) (node (lf 8106588688450694) (lf 17065815621678) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 26511909) (lf 6907425731921932) (lf 26511909) (lf 26511909))) (node (node (lf 10876100109) (lf 207141) (lf 10876100109) (lf 10876100109)) (node (lf 6589010449) (lf 20426274840) (lf 6589010449) (lf 6589010449)) (node (lf 14919441935) (lf 14519711049742) (lf 14919441935) (lf 14919441935)) (node (lf 8742248285049000) (lf 8597238751192084) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 41758343) (lf 218447) (lf 41758343) (lf 41758343)) (node (lf 93751) (lf 24204306460) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 31193878576) (lf 15725791765) (lf 15725791765)) (node (lf 34288293583) (lf 8601364067310628) (lf 34288293583) (lf 34288293583))) (node (node (lf 24338846373) (lf 210303) (lf 24338846373) (lf 24338846373)) (node (lf 16543279) (lf 34124382236) (lf 16543279) (lf 16543279)) (node (lf 114397) (lf 13487825754120) (lf 114397) (lf 114397)) (node (lf 34021435093) (lf 16245742149680) (lf 34021435093) (lf 34021435093))))) (node (node (node (node (lf 75399) (lf 31780407) (lf 8177091893829682) (lf 75399)) (node (lf 31050257063) (lf 16518886776856) (lf 31050257063) (lf 31050257063)) (node (lf 16546361) (lf 8740314044999710) (lf 16546361) (lf 16546361)) (node (lf 24422989) (lf 15964957591560) (lf 24422989) (lf 24422989))) (node (node (lf 23257750155) (lf 66975479) (lf 23257750155) (lf 23257750155)) (node (lf 31855040141) (lf 12388846811152) (lf 31855040141) (lf 31855040141)) (node (lf 15971964261062) (lf 16519547371592) (lf 15971964261062) (lf 15971964261062)) (node (lf 64869095) (lf 16786373242892) (lf 64869095) (lf 64869095))) (node (node (lf 27955371148) (lf 198961) (lf 27955371148) (lf 27955371148)) (node (lf 47539859) (lf 11977615236120) (lf 47539859) (lf 47539859)) (node (lf 107089) (lf 16246155302932) (lf 107089) (lf 107089)) (node (lf 16806894157) (lf 11429459545124) (lf 16806894157) (lf 16806894157))) (node (node (lf 79507) (lf 221537) (lf 79507) (lf 79507)) (node (lf 14970409) (lf 17478134029340) (lf 14970409) (lf 14970409)) (node (lf 36375) (lf 28371355704) (lf 36375) (lf 36375)) (node (lf 15195230801) (lf 8386822127777830) (lf 15195230801) (lf 15195230801)))) (node (node (node (lf 43326085) (lf 13237654830239832) (lf 15968447265848) (lf 43326085)) (node (lf 5513169417) (lf 25183772) (lf 5513169417) (lf 5513169417)) (node (lf 100933) (lf 8458290652551208) (lf 100933) (lf 100933)) (node (lf 12391577405141072) (lf 31703719944) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4865508142411944966) (lf 66187504) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468586023) (lf 23123247120) (lf 8468586023) (lf 8468586023)) (node (lf 14649952781) (lf 17074673999968) (lf 14649952781) (lf 14649952781)) (node (lf 15194165801) (lf 7331287736023054) (lf 15194165801) (lf 15194165801))) (node (node (lf 11422413333) (lf 203069) (lf 11422413333) (lf 11422413333)) (node (lf 15717393941) (lf 17475181264920) (lf 15717393941) (lf 15717393941)) (node (lf 15187876369) (lf 15971281588260) (lf 15187876369) (lf 15187876369)) (node (lf 34019330765) (lf 13491046998052) (lf 34019330765) (lf 34019330765))) (node (node (lf 7824008685366414) (lf 207213) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 49637035) (lf 17066889341980) (lf 49637035) (lf 49637035)) (node (lf 126615) (lf 15350799829054) (lf 126615) (lf 126615)) (node (lf 32408720081) (lf 15966836646960) (lf 32408720081) (lf 32408720081)))) (node (node (node (lf 13628775931015) (lf 33355371) (lf 16799258171448) (lf 13628775931015)) (node (lf 14105727497) (lf 26218119214) (lf 14105727497) (lf 14105727497)) (node (lf 8036632797480068) (lf 27693989966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120515) (lf 16381571008520) (lf 120515) (lf 120515))) (node (node (lf 27829018247) (lf 208141) (lf 27829018247) (lf 27829018247)) (node (lf 32128196267) (lf 17474107523088) (lf 32128196267) (lf 32128196267)) (node (lf 31867640517) (lf 28371355656) (lf 31867640517) (lf 31867640517)) (node (lf 33481411273) (lf 12251944214548) (lf 33481411273) (lf 33481411273))) (node (node (lf 14592727393412) (lf 209221) (lf 14592727393412) (lf 14592727393412)) (node (lf 32930883237) (lf 11979749609500) (lf 32930883237) (lf 32930883237)) (node (lf 14390073069712) (lf 16383598976038) (lf 14390073069712) (lf 14390073069712)) (node (lf 17074789935) (lf 16789594468388) (lf 17074789935) (lf 17074789935))) (node (node (lf 49689) (lf 214393) (lf 49689) (lf 49689)) (node (lf 96829) (lf 27674057756) (lf 96829) (lf 96829)) (node (lf 56988313) (lf 16248990390376) (lf 56988313) (lf 56988313)) (node (lf 16271074869) (lf 16243057784880) (lf 16271074869) (lf 16271074869)))) (node (node (node (lf 37558923) (lf 13378667731269692) (lf 8319482677219408) (lf 37558923)) (node (lf 10492233332311050) (lf 17482178690124) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 14112033289) (lf 14042957649972) (lf 14112033289) (lf 14112033289)) (node (lf 61196965) (lf 11426238319628) (lf 61196965) (lf 61196965))) (node (node (lf 12853775) (lf 202023) (lf 12853775) (lf 12853775)) (node (lf 15179472401) (lf 17475181230104) (lf 15179472401) (lf 15179472401)) (node (lf 6020685853485732878) (lf 14525079779342) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29152811) (lf 14313536385044) (lf 29152811) (lf 29152811))) (node (node (lf 78361) (lf 214357) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 27693980700) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214008076308) (lf 32804497456) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 34288291503) (lf 13491315433510) (lf 34288291503) (lf 34288291503))) (node (node (lf 30783394469) (lf 217471) (lf 30783394469) (lf 30783394469)) (node (lf 33324591) (lf 17488603052060) (lf 33324591) (lf 33324591)) (node (lf 113307) (lf 11289062546440) (lf 113307) (lf 113307)) (node (lf 34022484693) (lf 16386402865200) (lf 34022484693) (lf 34022484693)))))) (node (node (node (node (node (lf 5637) (lf 34021427925) (lf 13492926050354) (lf 5637)) (node (lf 15692245060228) (lf 13421542128656) (lf 15692245060228) (lf 15692245060228)) (node (lf 50163375) (lf 17065557159966) (lf 50163375) (lf 50163375)) (node (lf 128723) (lf 16786641656840) (lf 128723) (lf 128723))) (node (node (lf 44899979) (lf 66448061) (lf 44899979) (lf 44899979)) (node (lf 61692587) (lf 34142485600) (lf 61692587) (lf 61692587)) (node (lf 28104298181) (lf 17341499883572) (lf 28104298181) (lf 28104298181)) (node (lf 64342693) (lf 18805186572) (lf 64342693) (lf 64342693))) (node (node (lf 12853773) (lf 197931) (lf 12853773) (lf 12853773)) (node (lf 10703752285147152) (lf 6415121007530008) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 32132931271) (lf 16383592684558) (lf 32132931271) (lf 32132931271)) (node (lf 65920747) (lf 8175713477752852) (lf 65920747) (lf 65920747))) (node (node (lf 40184980) (lf 214359) (lf 40184980) (lf 40184980)) (node (lf 25683650215) (lf 33868019740) (lf 25683650215) (lf 25683650215)) (node (lf 32941386389) (lf 14526162962482) (lf 32941386389) (lf 32941386389)) (node (lf 8460704723606702) (lf 8597241167111206) (lf 8460704723606702) (lf 8460704723606702)))) (node (node (node (lf 13351210519684) (lf 65400503) (lf 8600953629495346) (lf 13351210519684)) (node (lf 31052357287) (lf 26213891100) (lf 31052357287) (lf 31052357287)) (node (lf 32305) (lf 17475986571294) (lf 32305) (lf 32305)) (node (lf 58043085) (lf 15965226028040) (lf 58043085) (lf 58043085))) (node (node (lf 27560059533) (lf 66969279) (lf 27560059533) (lf 27560059533)) (node (lf 12942525941900) (lf 14587878455312) (lf 12942525941900) (lf 12942525941900)) (node (lf 61709003) (lf 8881057708419148) (lf 61709003) (lf 61709003)) (node (lf 62770855) (lf 11426506755086) (lf 62770855) (lf 62770855))) (node (node (lf 13381139) (lf 199987) (lf 13381139) (lf 13381139)) (node (lf 16654588274322) (lf 12527371054104) (lf 16654588274322) (lf 16654588274322)) (node (lf 13040393801) (lf 15347303339044) (lf 13040393801) (lf 13040393801)) (node (lf 32408721101) (lf 8596416264948772) (lf 32408721101) (lf 32408721101))) (node (node (lf 24410653) (lf 207203) (lf 24410653) (lf 24410653)) (node (lf 16255315481) (lf 14592710305820) (lf 16255315481) (lf 16255315481)) (node (lf 111303) (lf 31999188024) (lf 111303) (lf 111303)) (node (lf 12955629021876272) (lf 8175029235770410) (lf 12955629021876272) (lf 12955629021876272)))) (node (node (node (lf 13491068016773) (lf 65400565) (lf 15969252575288) (lf 13491068016773)) (node (lf 7661178377) (lf 33874049052) (lf 7661178377) (lf 7661178377)) (node (lf 28642218693) (lf 16515252404264) (lf 28642218693) (lf 28642218693)) (node (lf 58987) (lf 25248690184) (lf 58987) (lf 58987))) (node (node (lf 21378702983) (lf 205711) (lf 21378702983) (lf 21378702983)) (node (lf 14911036943) (lf 12526297312272) (lf 14911036943) (lf 14911036943)) (node (lf 31864494795) (lf 28362950664) (lf 31864494795) (lf 31864494795)) (node (lf 6489413298765205544) (lf 6274108103346196) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 24333593235) (lf 213313) (lf 24333593235) (lf 24333593235)) (node (lf 15718443557) (lf 12528165338140) (lf 15718443557) (lf 15718443557)) (node (lf 28105874121) (lf 16795915315236) (lf 28105874121) (lf 28105874121)) (node (lf 8882986311862444) (lf 16789594464292) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 8139281) (lf 211313) (lf 8139281) (lf 8139281)) (node (lf 65896115) (lf 26868748316) (lf 65896115) (lf 65896115)) (node (lf 31765077) (lf 16385215880254) (lf 31765077) (lf 31765077)) (node (lf 31254067) (lf 25517649968) (lf 31254067) (lf 31254067)))) (node (node (node (lf 9808654857) (lf 66975475) (lf 8176268602279996) (lf 9808654857)) (node (lf 44387492) (lf 26220216374) (lf 44387492) (lf 44387492)) (node (lf 5876288089845695494) (lf 33868019808) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27576901) (lf 6273007517968396) (lf 27576901) (lf 27576901))) (node (node (lf 7259959083474570) (lf 198933) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196239) (lf 11977602119704) (lf 32128196239) (lf 32128196239)) (node (lf 7754883078391948) (lf 14519710525452) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32407655081) (lf 16237689069588) (lf 32407655081) (lf 32407655081))) (node (node (lf 14429703) (lf 218441) (lf 14429703) (lf 14429703)) (node (lf 32930876053) (lf 14591099686940) (lf 32930876053) (lf 32930876053)) (node (lf 109267) (lf 55341104) (lf 109267) (lf 109267)) (node (lf 32409245359) (lf 7331840444631076) (lf 32409245359) (lf 32409245359))) (node (node (lf 26147) (lf 199555) (lf 26147) (lf 26147)) (node (lf 21732013664284) (lf 28479367196) (lf 21732013664284) (lf 21732013664284)) (node (lf 63069) (lf 16799551514734) (lf 63069) (lf 63069)) (node (lf 16807938613) (lf 16243326221360) (lf 16807938613) (lf 16807938613))))) (node (node (node (node (lf 34323) (lf 8883537143515316) (lf 16379155083314) (lf 34323)) (node (lf 13838868007) (lf 26212317208) (lf 13838868007) (lf 13838868007)) (node (lf 66944687) (lf 12528176360478) (lf 66944687) (lf 66944687)) (node (lf 128667) (lf 12939141589000) (lf 128667) (lf 128667))) (node (node (lf 7118946179815563) (lf 8918858818762940) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 61691531) (lf 11840188854288) (lf 61691531) (lf 61691531)) (node (lf 31327621829) (lf 17479207796790) (lf 31327621829) (lf 31327621829)) (node (lf 29151847) (lf 14312462639116) (lf 29151847) (lf 29151847))) (node (node (lf 21242377) (lf 207147) (lf 21242377) (lf 21242377)) (node (lf 10770135703634962) (lf 11980314270744) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 32132404879) (lf 14523739169812) (lf 32132404879) (lf 32132404879)) (node (lf 61707947) (lf 8319474624155668) (lf 61707947) (lf 61707947))) (node (node (lf 56701590) (lf 207763) (lf 56701590) (lf 56701590)) (node (lf 13081309170838) (lf 13767268129820) (lf 13081309170838) (lf 13081309170838)) (node (lf 8600134121530516) (lf 16383602121778) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 123505) (lf 14315952304166) (lf 123505) (lf 123505)))) (node (node (node (lf 18092549) (lf 66973367) (lf 13081949796408) (lf 18092549)) (node (lf 15829952975015) (lf 26220194844) (lf 15829952975015) (lf 15829952975015)) (node (lf 29233) (lf 12392079583272) (lf 29233) (lf 29233)) (node (lf 49759) (lf 13491852301320) (lf 49759) (lf 49759))) (node (node (lf 7189451020506244) (lf 66976497) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8316454338906252) (lf 17474107488272) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 61707915) (lf 14596203128910) (lf 61707915) (lf 61707915)) (node (lf 119401) (lf 14312731074574) (lf 119401) (lf 119401))) (node (node (lf 47000211) (lf 212277) (lf 47000211) (lf 47000211)) (node (lf 7664330261) (lf 14039199553560) (lf 7664330261) (lf 7664330261)) (node (lf 13040393745) (lf 28362960932) (lf 13040393745) (lf 13040393745)) (node (lf 31871310509) (lf 7330053738222628) (lf 31871310509) (lf 31871310509))) (node (node (lf 5155429569463331854) (lf 202089) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255314473) (lf 17341499861020) (lf 16255314473) (lf 16255314473)) (node (lf 126675) (lf 14526165583932) (lf 126675) (lf 126675)) (node (lf 32409246441) (lf 15965762908202) (lf 32409246441) (lf 32409246441)))) (node (node (node (lf 10231303) (lf 65393369) (lf 16245742149688) (lf 10231303)) (node (lf 6587435529) (lf 26213924894) (lf 6587435529) (lf 6587435529)) (node (lf 30791801541) (lf 17065829265454) (lf 30791801541) (lf 30791801541)) (node (lf 120549) (lf 32779563016) (lf 120549) (lf 120549))) (node (node (lf 27824824975) (lf 201993) (lf 27824824975) (lf 27824824975)) (node (lf 14910508559) (lf 8458287431325712) (lf 14910508559) (lf 14910508559)) (node (lf 31863445133) (lf 55336968) (lf 31863445133) (lf 31863445133)) (node (lf 32407670441) (lf 8174064210298900) (lf 32407670441) (lf 32407670441))) (node (node (lf 28628560517) (lf 220481) (lf 28628560517) (lf 28628560517)) (node (lf 15719492117) (lf 14589757504540) (lf 15719492117) (lf 15719492117)) (node (lf 28105872017) (lf 28363485222) (lf 28105872017) (lf 28105872017)) (node (lf 8882986310277292) (lf 8386134664569892) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 49695) (lf 218023) (lf 49695) (lf 49695)) (node (lf 65889963) (lf 17481623703580) (lf 65889963) (lf 65889963)) (node (lf 25473561) (lf 16246167885892) (lf 25473561) (lf 25473561)) (node (lf 64349875) (lf 31703724080) (lf 64349875) (lf 64349875)))) (node (node (node (lf 4758337233296296964) (lf 128747) (lf 8599305704218684) (lf 4758337233296296964)) (node (lf 60904102) (lf 14595423774792) (lf 60904102) (lf 60904102)) (node (lf 60661447) (lf 14179591298094) (lf 60661447) (lf 60661447)) (node (lf 28625445) (lf 11288797267980) (lf 28625445) (lf 28625445))) (node (node (lf 2285640201) (lf 199973) (lf 2285640201) (lf 2285640201)) (node (lf 16380782793870) (lf 14039194286104) (lf 16380782793870) (lf 16380782793870)) (node (lf 8318658068973708) (lf 14525079255052) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 8460291869348008) (lf 6626913899537428) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 48050839) (lf 210255) (lf 48050839) (lf 48050839)) (node (lf 16791892478100) (lf 17339889242140) (lf 16791892478100) (lf 16791892478100)) (node (lf 109141) (lf 28371355696) (lf 109141) (lf 109141)) (node (lf 34288819919) (lf 8599302482993188) (lf 34288819919) (lf 34288819919))) (node (node (lf 10280713976038404) (lf 213919) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 34006723245) (lf 32241664028) (lf 34006723245) (lf 34006723245)) (node (lf 63051) (lf 18805168136) (lf 63051) (lf 63051)) (node (lf 34022484723) (lf 16244131530800) (lf 34022484723) (lf 34022484723))))) (node (node (node (node (lf 75397) (lf 8883537139837108) (lf 8597929972496434) (lf 75397)) (node (lf 5299825683971458054) (lf 13770107686936) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275683999) (lf 14040004859934) (lf 34275683999) (lf 34275683999)) (node (lf 25475661) (lf 12254091692040) (lf 25475661) (lf 25475661))) (node (node (lf 9434638162336266) (lf 13449173914926142) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 31855040165) (lf 11564209944592) (lf 31855040165) (lf 31855040165)) (node (lf 14871377054916) (lf 14183080959048) (lf 14871377054916) (lf 14871377054916)) (node (lf 29150759) (lf 8175025209238540) (lf 29150759) (lf 29150759))) (node (node (lf 28089589389) (lf 216367) (lf 28089589389) (lf 28089589389)) (node (lf 48065203) (lf 23125344280) (lf 48065203) (lf 48065203)) (node (lf 8389164252632206) (lf 14526155098132) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195231821) (lf 8601224480872468) (lf 15195231821) (lf 15195231821))) (node (node (lf 41760403) (lf 217441) (lf 41760403) (lf 41760403)) (node (lf 16930540702870) (lf 16516057685020) (lf 16930540702870) (lf 16930540702870)) (node (lf 61017) (lf 29979867192) (lf 61017) (lf 61017)) (node (lf 15195755089) (lf 6909078489036838) (lf 15195755089) (lf 15195755089)))) (node (node (node (lf 18098693) (lf 16271594041) (lf 16243057784888) (lf 18098693)) (node (lf 86569) (lf 27669333532) (lf 86569) (lf 86569)) (node (lf 101059) (lf 7191378370007080) (lf 101059) (lf 101059)) (node (lf 114383) (lf 26324525064) (lf 114383) (lf 114383))) (node (node (lf 10611335695) (lf 66713848) (lf 10611335695) (lf 10611335695)) (node (lf 8468586027) (lf 11564224630800) (lf 8468586027) (lf 8468586027)) (node (lf 14651005509) (lf 17070915895380) (lf 14651005509) (lf 14651005509)) (node (lf 16270021221) (lf 13488094212110) (lf 16270021221) (lf 16270021221))) (node (node (lf 7400970914441363) (lf 217399) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492147) (lf 16513104920600) (lf 15719492147) (lf 15719492147)) (node (lf 10891858449) (lf 14526159292452) (lf 10891858449) (lf 10891858449)) (node (lf 34020383437) (lf 12254091698212) (lf 34020383437) (lf 34020383437))) (node (node (lf 15281266963606) (lf 200045) (lf 15281266963606) (lf 15281266963606)) (node (lf 50166451) (lf 14180660309020) (lf 50166451) (lf 50166451)) (node (lf 114327) (lf 16383604743228) (lf 114327) (lf 114327)) (node (lf 32409244369) (lf 23905461296) (lf 32409244369) (lf 32409244369)))) (node (node (node (lf 52240007) (lf 32831091) (lf 16386402865208) (lf 52240007)) (node (lf 14103628297) (lf 13424771230766) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 14595954616396) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124647) (lf 15968178829320) (lf 124647) (lf 124647))) (node (node (lf 27829018251) (lf 199949) (lf 27829018251) (lf 27829018251)) (node (lf 23533014671) (lf 16512031178768) (lf 23533014671) (lf 23533014671)) (node (lf 31867642573) (lf 58486792) (lf 31867642573) (lf 31867642573)) (node (lf 33483510501) (lf 6274520420209684) (lf 33483510501) (lf 33483510501))) (node (node (lf 14588969297028) (lf 202053) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414690469) (lf 17338547059740) (lf 25414690469) (lf 25414690469)) (node (lf 32401365649) (lf 14527770435622) (lf 32401365649) (lf 32401365649)) (node (lf 15195741743) (lf 14315683868708) (lf 15195741743) (lf 15195741743))) (node (node (lf 25442833) (lf 203659) (lf 25442833) (lf 25442833)) (node (lf 17205419922586) (lf 17344721098780) (lf 17205419922586) (lf 17205419922586)) (node (lf 65385173) (lf 16246171031632) (lf 65385173) (lf 65385173)) (node (lf 8813030826419378) (lf 13494268229680) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 3938827) (lf 16807934525) (lf 8389849006002238) (lf 3938827)) (node (lf 20492643227170) (lf 27431583820) (lf 20492643227170) (lf 20492643227170)) (node (lf 102985) (lf 12531129150516) (lf 102985) (lf 102985)) (node (lf 62247653) (lf 8174063136557068) (lf 62247653) (lf 62247653))) (node (node (lf 4464137) (lf 208165) (lf 4464137) (lf 4464137)) (node (lf 15179472425) (lf 16513104885784) (lf 15179472425) (lf 15179472425)) (node (lf 14918913551) (lf 14521858541582) (lf 14918913551) (lf 14918913551)) (node (lf 120427) (lf 12939141607444) (lf 120427) (lf 120427))) (node (node (lf 48053911) (lf 221519) (lf 48053911) (lf 48053911)) (node (lf 8470687283) (lf 24472742940) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214411523140) (lf 31197024304) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34288293551) (lf 22294847526) (lf 34288293551) (lf 34288293551))) (node (node (lf 23264053893) (lf 211867) (lf 23264053893) (lf 23264053893)) (node (lf 16543263) (lf 17349552955420) (lf 16543263) (lf 16543263)) (node (lf 113363) (lf 14312462620680) (lf 113363) (lf 113363)) (node (lf 34021435061) (lf 16383181627440) (lf 34021435061) (lf 34021435061))))) (node (node (node (node (lf 99975) (lf 33353271) (lf 8388198127935538) (lf 99975)) (node (lf 24606232199) (lf 17343520503832) (lf 24606232199) (lf 24606232199)) (node (lf 16546353) (lf 8881051534403614) (lf 16546353) (lf 16546353)) (node (lf 32815701) (lf 16377276024840) (lf 32815701) (lf 32815701))) (node (node (lf 27552717451) (lf 66975471) (lf 27552717451) (lf 27552717451)) (node (lf 25412586125) (lf 12526286288912) (lf 25412586125) (lf 25412586125)) (node (lf 15971964261060) (lf 17069305282632) (lf 15971964261060) (lf 15971964261060)) (node (lf 61198023) (lf 7331287467587596) (lf 61198023) (lf 61198023))) (node (node (lf 27955371148) (lf 201009) (lf 27955371148) (lf 27955371148)) (node (lf 63793843) (lf 6415945641256984) (lf 63793843) (lf 63793843)) (node (lf 10892384841) (lf 16383594257428) (lf 10892384841) (lf 10892384841)) (node (lf 12815647716463716) (lf 6626091413294116) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 79499) (lf 197987) (lf 79499) (lf 79499)) (node (lf 14970393) (lf 12531118139420) (lf 14970393) (lf 14970393)) (node (lf 60951) (lf 28374507576) (lf 60951) (lf 60951)) (node (lf 15195230769) (lf 8387371883595814) (lf 15195230769) (lf 15195230769)))) (node (node (node (lf 51714693) (lf 13237654830239800) (lf 16243326221368) (lf 51714693)) (node (lf 14103629349) (lf 25200156) (lf 14103629349) (lf 14103629349)) (node (lf 11428729413) (lf 8880503120762920) (lf 11428729413) (lf 11428729413)) (node (lf 52837) (lf 31972679688) (lf 52837) (lf 52837))) (node (node (lf 4866635141830415366) (lf 197891) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589009423) (lf 16515797671952) (lf 6589009423) (lf 6589009423)) (node (lf 5984586550283113540) (lf 17350626701408) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16267907625) (lf 8386818906552334) (lf 16267907625) (lf 16267907625))) (node (node (lf 11422415381) (lf 205117) (lf 11422415381) (lf 11422415381)) (node (lf 8202250789) (lf 11566088993820) (lf 8202250789) (lf 8202250789)) (node (lf 15192072777) (lf 15972892200996) (lf 15192072777) (lf 15192072777)) (node (lf 34019330733) (lf 14315683864612) (lf 34019330733) (lf 34019330733))) (node (node (lf 8141337) (lf 209261) (lf 8141337) (lf 8141337)) (node (lf 49637019) (lf 17479207775260) (lf 49637019) (lf 49637019)) (node (lf 8670640303869078) (lf 14527776727102) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 63298257) (lf 16241715602480) (lf 63298257) (lf 63298257)))) (node (node (node (lf 5509485063) (lf 66976507) (lf 16799526607928) (lf 5509485063)) (node (lf 14107824649) (lf 16518892544046) (lf 14107824649) (lf 14107824649)) (node (lf 101959) (lf 28499296340) (lf 101959) (lf 101959)) (node (lf 124611) (lf 9776968768524) (lf 124611) (lf 124611))) (node (node (lf 27829026447) (lf 197903) (lf 27829026447) (lf 27829026447)) (node (lf 32123999887) (lf 8882973800718352) (lf 32123999887) (lf 32123999887)) (node (lf 29715958413) (lf 28374507528) (lf 29715958413) (lf 29715958413)) (node (lf 33481411241) (lf 19878928404) (lf 33481411241) (lf 33481411241))) (node (node (lf 14592728181380) (lf 209223) (lf 14592728181380) (lf 14592728181380)) (node (lf 32930883221) (lf 12529507520540) (lf 32930883221) (lf 32930883221)) (node (lf 16520780028048) (lf 16795915839526) (lf 16520780028048) (lf 16520780028048)) (node (lf 6597710796861000750) (lf 7331290688813092) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 49681) (lf 215971) (lf 49681) (lf 49681)) (node (lf 16017949) (lf 16520352668700) (lf 16017949) (lf 16017949)) (node (lf 65385113) (lf 16386429344872) (lf 65385113) (lf 65385113)) (node (lf 16808995413) (lf 16380497262640) (lf 16808995413) (lf 16808995413)))) (node (node (node (lf 40704651) (lf 13378666925963324) (lf 8389851421921360) (lf 40704651)) (node (lf 45963947) (lf 27700019278) (lf 45963947) (lf 45963947)) (node (lf 14114132489) (lf 14180396604468) (lf 14114132489) (lf 14114132489)) (node (lf 64346853) (lf 6907563170876428) (lf 64346853) (lf 64346853))) (node (node (lf 10884489743) (lf 207143) (lf 10884489743) (lf 10884489743)) (node (lf 12866065) (lf 11840996260888) (lf 12866065) (lf 12866065)) (node (lf 6020685853485730830) (lf 14525348215822) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62773995) (lf 15962810118164) (lf 62773995) (lf 62773995))) (node (node (lf 6564361) (lf 217429) (lf 6564361) (lf 6564361)) (node (lf 5586648824694721558) (lf 28499290140) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32940337861) (lf 28366630962) (lf 32940337861) (lf 32940337861)) (node (lf 32138698415) (lf 14315952300070) (lf 32138698415) (lf 32138698415))) (node (node (lf 24338844293) (lf 219519) (lf 24338844293) (lf 24338844293)) (node (lf 33324575) (lf 11566103679006) (lf 33324575) (lf 33324575)) (node (lf 114379) (lf 19071507464) (lf 114379) (lf 114379)) (node (lf 34022484661) (lf 16798721298480) (lf 34022484661) (lf 34022484661)))))) (node (node (node (node (node (lf 9733) (lf 34021427893) (lf 14317562916914) (lf 9733)) (node (lf 85543) (lf 19352536592) (lf 85543) (lf 85543)) (node (lf 50163359) (lf 17477874023454) (lf 50163359) (lf 50163359)) (node (lf 108187) (lf 11702186289160) (lf 108187) (lf 108187))) (node (node (lf 53288587) (lf 66443965) (lf 53288587) (lf 53288587)) (node (lf 31586604683) (lf 17488621141116) (lf 31586604683) (lf 31586604683)) (node (lf 31325523653) (lf 17478939361332) (lf 31325523653) (lf 31325523653)) (node (lf 60132005) (lf 12938067861516) (lf 60132005) (lf 60132005))) (node (node (lf 21242381) (lf 199979) (lf 21242381) (lf 21242381)) (node (lf 91699) (lf 7470652178059288) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 14521860114452) (lf 32132931215) (lf 32132931215)) (node (lf 62772939) (lf 8597925945964564) (lf 62772939) (lf 62772939))) (node (node (lf 29031214228) (lf 217431) (lf 29031214228) (lf 29031214228)) (node (lf 25683650199) (lf 34136456220) (lf 25683650199) (lf 25683650199)) (node (lf 32939281045) (lf 14527773581362) (lf 32939281045) (lf 32939281045)) (node (lf 8953355324464302) (lf 12941557526566) (lf 8953355324464302) (lf 8953355324464302)))) (node (node (node (lf 68101) (lf 66973427) (lf 8390122273298482) (lf 68101)) (node (lf 31050256007) (lf 22566162460) (lf 31050256007) (lf 31050256007)) (node (lf 16020017) (lf 8883525435584542) (lf 16020017) (lf 16020017)) (node (lf 66435797) (lf 16377544461320) (lf 66435797) (lf 66435797))) (node (node (lf 27560057477) (lf 34290392767) (lf 27560057477) (lf 27560057477)) (node (lf 16243074880676) (lf 19352533008) (lf 16243074880676) (lf 16243074880676)) (node (lf 53843595) (lf 16520084242508) (lf 53843595) (lf 53843595)) (node (lf 64868007) (lf 6626363338413070) (lf 64868007) (lf 64868007))) (node (node (lf 13383187) (lf 202035) (lf 13383187) (lf 13383187)) (node (lf 92725) (lf 8738251655375896) (lf 92725) (lf 92725)) (node (lf 15187877449) (lf 29973569572) (lf 15187877449) (lf 15187877449)) (node (lf 32408721069) (lf 6274522567693348) (lf 32408721069) (lf 32408721069))) (node (node (lf 8194894349) (lf 209251) (lf 8194894349) (lf 8194894349)) (node (lf 14969385) (lf 24184383516) (lf 14969385) (lf 14969385)) (node (lf 126681) (lf 32804497464) (lf 126681) (lf 126681)) (node (lf 12955629021863984) (lf 8597241703982122) (lf 12955629021863984) (lf 12955629021863984)))) (node (node (node (lf 69127) (lf 65400553) (lf 16244131530808) (lf 69127)) (node (lf 14107824679) (lf 34142485532) (lf 14107824679) (lf 14107824679)) (node (lf 27567426181) (lf 17065010315304) (lf 27567426181) (lf 27567426181)) (node (lf 58947) (lf 27938287624) (lf 58947) (lf 58947))) (node (node (lf 23526186631) (lf 206083) (lf 23526186631) (lf 23526186631)) (node (lf 6319525391) (lf 13763247902736) (lf 6319525391) (lf 6319525391)) (node (lf 28105348749) (lf 29973563400) (lf 28105348749) (lf 28105348749)) (node (lf 6489413298764681256) (lf 11289873106964) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 28628560531) (lf 215361) (lf 28628560531) (lf 28628560531)) (node (lf 15718443541) (lf 13765120637980) (lf 15718443541) (lf 15718443541)) (node (lf 32401366733) (lf 16797525927972) (lf 32401366733) (lf 32401366733)) (node (lf 8460567284127916) (lf 12254093272100) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 15897) (lf 213361) (lf 15897) (lf 15897)) (node (lf 50157211) (lf 16519547359260) (lf 50157211) (lf 50157211)) (node (lf 23374361) (lf 16795922131006) (lf 23374361) (lf 23374361)) (node (lf 32302643) (lf 26324529200) (lf 32302643) (lf 32302643)))) (node (node (node (lf 4757210232804084740) (lf 66975467) (lf 8387374836385852) (lf 4757210232804084740)) (node (lf 31182900388) (lf 17343528368182) (lf 31182900388) (lf 31182900388)) (node (lf 54366919) (lf 34136456288) (lf 54366919) (lf 54366919)) (node (lf 27576869) (lf 10189287729164) (lf 27576869) (lf 27576869))) (node (node (lf 7259959083474566) (lf 205077) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 13080233331854) (lf 12389920552984) (lf 13080233331854) (lf 13080233331854)) (node (lf 8317833031813260) (lf 15346491738124) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 33481396905) (lf 16375128547348) (lf 33481396905) (lf 33481396905))) (node (node (lf 40185491) (lf 211277) (lf 40185491) (lf 40185491)) (node (lf 12943601780884) (lf 22573764636) (lf 12943601780884) (lf 12943601780884)) (node (lf 108227) (lf 58486832) (lf 108227) (lf 108227)) (node (lf 34288819943) (lf 8387371615160356) (lf 34288819943) (lf 34288819943))) (node (node (lf 84517) (lf 201607) (lf 84517) (lf 84517)) (node (lf 49638061) (lf 16521157978140) (lf 49638061) (lf 49638061)) (node (lf 42571) (lf 9776959854600) (lf 42571) (lf 42571)) (node (lf 16807930421) (lf 16380765699120) (lf 16807930421) (lf 16807930421))))) (node (node (node (node (lf 4650039322884967428) (lf 8883537143507124) (lf 16791473516594) (lf 4650039322884967428)) (node (lf 5298136284355380230) (lf 13422886408216) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 66944671) (lf 8738252460682270) (lf 66944671) (lf 66944671)) (node (lf 8811378329097370) (lf 16787446966280) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 72205) (lf 130687) (lf 72205) (lf 72205)) (node (lf 16103756617354) (lf 10464712994832) (lf 16103756617354) (lf 16103756617354)) (node (lf 31329718981) (lf 7262026287585352) (lf 31329718981) (lf 31329718981)) (node (lf 27577895) (lf 15961736372236) (lf 27577895) (lf 27577895))) (node (node (lf 10884489737) (lf 208171) (lf 10884489737) (lf 10884489737)) (node (lf 10774259140945442) (lf 12530070088728) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 32132402831) (lf 28358766612) (lf 32132402831) (lf 32132402831)) (node (lf 8812479994762410) (lf 8389843368857620) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 56701588) (lf 211297) (lf 56701588) (lf 56701588)) (node (lf 16930540709030) (lf 14042147085340) (lf 16930540709030) (lf 16930540709030)) (node (lf 8599858840176788) (lf 16795918985266) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 15195757161) (lf 15965226037286) (lf 15195757161) (lf 15195757161)))) (node (node (node (lf 5511685) (lf 64868023) (lf 13494268229688) (lf 5511685)) (node (lf 15828877659782) (lf 26894700572) (lf 15828877659782) (lf 15828877659782)) (node (lf 21998569812016) (lf 8738116363905064) (lf 21998569812016) (lf 21998569812016)) (node (lf 48719) (lf 14704648) (lf 48719) (lf 48719))) (node (node (lf 14041895736452) (lf 66974449) (lf 14041895736452) (lf 14041895736452)) (node (lf 16243074877580) (lf 10877029858320) (lf 16243074877580) (lf 16243074877580)) (node (lf 8247326714725514) (lf 16520352677966) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16270021223) (lf 16786641674254) (lf 16270021223) (lf 16270021223))) (node (node (lf 40709779) (lf 219445) (lf 40709779) (lf 40709779)) (node (lf 15718443571) (lf 14176638508056) (lf 15718443571) (lf 15718443571)) (node (lf 15187877393) (lf 29973573668) (lf 15187877393) (lf 15187877393)) (node (lf 34020383461) (lf 8174478674646052) (lf 34020383461) (lf 34020383461))) (node (node (lf 25677346447) (lf 207209) (lf 25677346447) (lf 25677346447)) (node (lf 14963225) (lf 17478939338780) (lf 14963225) (lf 14963225)) (node (lf 108183) (lf 14527776202812) (lf 108183) (lf 108183)) (node (lf 63299309) (lf 16790399774762) (lf 63299309) (lf 63299309)))) (node (node (node (lf 18632199) (lf 17144231350488) (lf 16383181627448) (lf 18632199)) (node (lf 14105727525) (lf 24472749622) (lf 14105727525) (lf 14105727525)) (node (lf 28642216581) (lf 24204329012) (lf 28642216581) (lf 28642216581)) (node (lf 124645) (lf 13081949796360) (lf 124645) (lf 124645))) (node (node (lf 27829019279) (lf 206089) (lf 27829019279) (lf 27829019279)) (node (lf 5444222897855681550) (lf 14175564766224) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29717011141) (lf 58482696) (lf 29717011141) (lf 29717011141)) (node (lf 33481412297) (lf 8596276678510612) (lf 33481412297) (lf 33481412297))) (node (node (lf 28635902613) (lf 222127) (lf 28635902613) (lf 28635902613)) (node (lf 15717386773) (lf 21231582236) (lf 15717386773) (lf 15717386773)) (node (lf 32401366673) (lf 14525086070822) (lf 32401366673) (lf 32401366673)) (node (lf 122479) (lf 8597240898675748) (lf 122479) (lf 122479))) (node (node (lf 14873) (lf 219505) (lf 14873) (lf 14873)) (node (lf 13081980261530) (lf 14183613110300) (lf 13081980261530) (lf 13081980261530)) (node (lf 31765065) (lf 16383606840388) (lf 31765065) (lf 31765065)) (node (lf 65924851) (lf 31972683824) (lf 65924851) (lf 65924851)))) (node (node (node (lf 4758337233298133510) (lf 129661) (lf 8389848737566780) (lf 4758337233298133510)) (node (lf 60904100) (lf 26894712904) (lf 60904100) (lf 60904100)) (node (lf 54365831) (lf 14591908161582) (lf 54365831) (lf 54365831)) (node (lf 30722629) (lf 6274107029604364) (lf 30722629) (lf 30722629))) (node (node (lf 4464141) (lf 202021) (lf 4464141) (lf 4464141)) (node (lf 16380782791822) (lf 14176633763864) (lf 16380782791822) (lf 16380782791822)) (node (lf 106063) (lf 14526153000972) (lf 106063) (lf 106063)) (node (lf 8741766846058664) (lf 7330601346556948) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 41758355) (lf 213327) (lf 41758355) (lf 41758355)) (node (lf 8597930391455892) (lf 17477328719900) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 15726848581) (lf 28374507568) (lf 15726848581) (lf 15726848581)) (node (lf 34288819887) (lf 8389845516341284) (lf 34288819887) (lf 34288819887))) (node (node (lf 5263726380768838660) (lf 215421) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33872505004) (lf 33317503004) (lf 33872505004) (lf 33872505004)) (node (lf 63003) (lf 12938067843080) (lf 63003) (lf 63003)) (node (lf 33484564181) (lf 16381571008560) (lf 33484564181) (lf 33484564181))))) (node (node (node (node (lf 99973) (lf 126583) (lf 8176267260102706) (lf 99973)) (node (lf 24607806119) (lf 14044985595928) (lf 24607806119) (lf 24607806119)) (node (lf 34275679903) (lf 14177443814430) (lf 34275679903) (lf 34275679903)) (node (lf 32817757) (lf 22026405896) (lf 32817757) (lf 32817757))) (node (node (lf 9434638161548292) (lf 13449173378055230) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 25412589197) (lf 23123212304) (lf 25412589197) (lf 25412589197)) (node (lf 15970888682692) (lf 8458432386473032) (lf 15970888682692) (lf 15970888682692)) (node (lf 27037223) (lf 8597237677450252) (lf 27037223) (lf 27037223))) (node (node (lf 38083724) (lf 219439) (lf 38083724) (lf 38083724)) (node (lf 24609384083) (lf 16515799769112) (lf 24609384083) (lf 24609384083)) (node (lf 8389164252630158) (lf 14527765717012) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16806894181) (lf 11429457447972) (lf 16806894181) (lf 16806894181))) (node (node (lf 41760395) (lf 218465) (lf 41760395) (lf 41760395)) (node (lf 14970421) (lf 17065815596060) (lf 14970421) (lf 14970421)) (node (lf 45591) (lf 28369779768) (lf 45591) (lf 45591)) (node (lf 15195755057) (lf 7331290957248550) (lf 15195755057) (lf 15195755057)))) (node (node (node (lf 18106885) (lf 16271069753) (lf 16380497262648) (lf 18106885)) (node (lf 6587436581) (lf 27700010012) (lf 6587436581) (lf 6587436581)) (node (lf 102083) (lf 7473128226723880) (lf 102083) (lf 102083)) (node (lf 130783) (lf 27938283528) (lf 130783) (lf 130783))) (node (node (lf 10615529999) (lf 66713840) (lf 10615529999) (lf 10615529999)) (node (lf 6589011471) (lf 8455813530144784) (lf 6589011471) (lf 6589011471)) (node (lf 10891856397) (lf 17345794850900) (lf 10891856397) (lf 10891856397)) (node (lf 16270021193) (lf 14312731078670) (lf 16270021193) (lf 16270021193))) (node (node (lf 76309) (lf 219447) (lf 76309) (lf 76309)) (node (lf 7126927893) (lf 17062862831640) (lf 7126927893) (lf 7126927893)) (node (lf 15192072781) (lf 14527769911332) (lf 15192072781) (lf 15192072781)) (node (lf 34020383405) (lf 22026412068) (lf 34020383405) (lf 34020383405))) (node (node (lf 15281266963598) (lf 203117) (lf 15281266963598) (lf 15281266963598)) (node (lf 50166443) (lf 14592978742300) (lf 50166443) (lf 50166443)) (node (lf 126663) (lf 16795921606716) (lf 126663) (lf 126663)) (node (lf 63299281) (lf 12943168136240) (lf 63299281) (lf 63299281)))) (node (node (node (lf 43855495) (lf 32831083) (lf 16798721298488) (lf 43855495)) (node (lf 7663276553) (lf 13770113454126) (lf 7663276553) (lf 7663276553)) (node (lf 8036082504795268) (lf 16520099979340) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118467) (lf 16380497262600) (lf 118467) (lf 118467))) (node (node (lf 23529856647) (lf 203021) (lf 23529856647) (lf 23529856647)) (node (lf 32123999911) (lf 17061789089808) (lf 32123999911) (lf 32123999911)) (node (lf 29717011085) (lf 28369254408) (lf 29717011085) (lf 29717011085)) (node (lf 32407669449) (lf 11702189970452) (lf 32407669449) (lf 32407669449))) (node (node (lf 14592728181394) (lf 204101) (lf 14592728181394) (lf 14592728181394)) (node (lf 32932981427) (lf 17475986537500) (lf 32932981427) (lf 32932981427)) (node (lf 32401363601) (lf 15971282112550) (lf 32401363601) (lf 32401363601)) (node (lf 17074804271) (lf 15964957601828) (lf 17074804271) (lf 17074804271))) (node (node (lf 49693) (lf 211321) (lf 49693) (lf 49693)) (node (lf 17205148865690) (lf 17482160576540) (lf 17205148865690) (lf 17205148865690)) (node (lf 56994457) (lf 16383609986128) (lf 56994457) (lf 56994457)) (node (lf 125557) (lf 14318905096240) (lf 125557) (lf 125557)))) (node (node (node (lf 11278859) (lf 13378667733375036) (lf 8390123883911230) (lf 11278859)) (node (lf 10492233332311050) (lf 16520106008652) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 14114132549) (lf 8738255413472308) (lf 14114132549) (lf 14114132549)) (node (lf 64344805) (lf 8385169370662924) (lf 64344805) (lf 64344805))) (node (node (lf 6581132809) (lf 197927) (lf 6581132809) (lf 6581132809)) (node (lf 12869137) (lf 17062862796824) (lf 12869137) (lf 12869137)) (node (lf 6020685853485732934) (lf 15346492262414) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29153899) (lf 13076581085204) (lf 29153899) (lf 29153899))) (node (node (lf 48049799) (lf 211285) (lf 48049799) (lf 48049799)) (node (lf 7664854567) (lf 26888671260) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 31730751536) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32139746991) (lf 12941557522470) (lf 32139746991) (lf 32139746991))) (node (node (lf 30781297317) (lf 213375) (lf 30781297317) (lf 30781297317)) (node (lf 33324599) (lf 17486992433180) (lf 33324599) (lf 33324599)) (node (lf 113355) (lf 15961736353800) (lf 113355) (lf 113355)) (node (lf 32947153589) (lf 16795500060720) (lf 32947153589) (lf 32947153589))))) (node (node (node (node (lf 75403) (lf 65400563) (lf 8599304362041394) (lf 75403)) (node (lf 31052354215) (lf 17480959458328) (lf 31052354215) (lf 31052354215)) (node (lf 32317) (lf 16513910226974) (lf 32317) (lf 32317)) (node (lf 24422941) (lf 22292745224) (lf 24422941) (lf 24422941))) (node (node (lf 27560057483) (lf 66975423) (lf 27560057483) (lf 27560057483)) (node (lf 31859235493) (lf 13763241588752) (lf 31859235493) (lf 31859235493)) (node (lf 104011) (lf 14183617829964) (lf 104011) (lf 104011)) (node (lf 61197991) (lf 7331837223405580) (lf 61197991) (lf 61197991))) (node (node (lf 54600334) (lf 203057) (lf 54600334) (lf 54600334)) (node (lf 48064147) (lf 12389932099608) (lf 48064147) (lf 48064147)) (node (lf 13040393805) (lf 16795911120916) (lf 13040393805) (lf 13040393805)) (node (lf 12814822679300172) (lf 7329778860313636) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 7612941) (lf 200035) (lf 7612941) (lf 7612941)) (node (lf 31748663) (lf 13768073439260) (lf 31748663) (lf 31748663)) (node (lf 6165082517612825622) (lf 31193878584) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 15195218481) (lf 8388196517322790) (lf 15195218481) (lf 15195218481)))) (node (node (node (lf 43330181) (lf 13237654830231608) (lf 16380765699128) (lf 43330181)) (node (lf 7663276583) (lf 51167260) (lf 7663276583) (lf 7663276583)) (node (lf 5840188786643076100) (lf 14591102855208) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 58981) (lf 32779558920) (lf 58981) (lf 58981))) (node (node (lf 21378702987) (lf 199555) (lf 21378702987) (lf 21378702987)) (node (lf 14911036967) (lf 6415532250651664) (lf 14911036967) (lf 14911036967)) (node (lf 5984022775292528652) (lf 17488066179168) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6489413298765219912) (lf 7331837491841038) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 4973805503337735172) (lf 208189) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8202250773) (lf 23126883356) (lf 8202250773) (lf 8202250773)) (node (lf 13040390673) (lf 16246159497252) (lf 13040390673) (lf 13040390673)) (node (lf 31869737645) (lf 15964957597732) (lf 31869737645) (lf 31869737645))) (node (node (lf 8141329) (lf 201071) (lf 8141329) (lf 8141329)) (node (lf 65895091) (lf 14045636759580) (lf 65895091) (lf 65895091)) (node (lf 111193) (lf 15971288404030) (lf 111193) (lf 111193)) (node (lf 63296209) (lf 16379155080240) (lf 63296209) (lf 63296209)))) (node (node (node (lf 5509489161) (lf 66451187) (lf 8175856285416508) (lf 5509489161)) (node (lf 5335924988247821348) (lf 17343526271022) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 20746823) (lf 16521173721172) (lf 20746823) (lf 20746823)) (node (lf 16661580728514) (lf 6694807669316620) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 6132957785691270) (lf 200975) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25681546895) (lf 10878086297624) (lf 25681546895) (lf 25681546895)) (node (lf 31863442061) (lf 31193878536) (lf 31863442061) (lf 31863442061)) (node (lf 31332864681) (lf 12939141603348) (lf 31332864681) (lf 31332864681))) (node (node (lf 77335) (lf 213321) (lf 77335) (lf 77335)) (node (lf 25414683285) (lf 13766462820380) (lf 25414683285) (lf 25414683285)) (node (lf 16520780026000) (lf 28364529706) (lf 16520780026000) (lf 16520780026000)) (node (lf 6597218146260130862) (lf 8175715625236516) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 18979) (lf 217465) (lf 18979) (lf 18979)) (node (lf 32799285) (lf 17070110579740) (lf 32799285) (lf 32799285)) (node (lf 17071611154584) (lf 16798746208360) (lf 17071611154584) (lf 17071611154584)) (node (lf 16808995381) (lf 13494536666160) (lf 16808995381) (lf 16808995381)))) (node (node (node (lf 44898955) (lf 66451189) (lf 8390126299830352) (lf 44898955)) (node (lf 23533541003) (lf 28505325652) (lf 23533541003) (lf 23533541003)) (node (lf 5912387943877872708) (lf 14592713467956) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245573) (lf 8385306809617420) (lf 62245573) (lf 62245573))) (node (node (lf 4463113) (lf 208167) (lf 4463113) (lf 4463113)) (node (lf 29647401) (lf 10878103600152) (lf 29647401) (lf 29647401)) (node (lf 6020685853350202382) (lf 14526153525262) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65919723) (lf 16237689073684) (lf 65919723) (lf 65919723))) (node (node (lf 14955029) (lf 218453) (lf 14955029) (lf 14955029)) (node (lf 5588619561984091174) (lf 45137948) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32940337813) (lf 29977243698) (lf 32940337813) (lf 32940337813)) (node (lf 34288279215) (lf 15965226033190) (lf 34288279215) (lf 34288279215))) (node (node (lf 30783396517) (lf 221567) (lf 30783396517) (lf 30783396517)) (node (lf 8470158879) (lf 11980315843614) (lf 8470158879) (lf 8470158879)) (node (lf 128735) (lf 12938336279560) (lf 128735) (lf 128735)) (node (lf 33484557013) (lf 16386939738160) (lf 33484557013) (lf 33484557013)))))) (node (node (node (node (node (lf 5639) (lf 34021419701) (lf 15966836650034) (lf 5639)) (node (lf 7394316839) (lf 19352552976) (lf 7394316839) (lf 7394316839)) (node (lf 66944695) (lf 11978420542494) (lf 66944695) (lf 66944695)) (node (lf 128715) (lf 12251944200200) (lf 128715) (lf 128715))) (node (node (lf 44906123) (lf 66435773) (lf 44906123) (lf 44906123)) (node (lf 45962891) (lf 10464695169040) (lf 45962891) (lf 45962891)) (node (lf 31327621831) (lf 14043226085430) (lf 31327621831) (lf 31327621831)) (node (lf 8601235784829092) (lf 13075507339276) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10884489741) (lf 203051) (lf 10884489741) (lf 10884489741)) (node (lf 7395894803) (lf 11565298372632) (lf 7395894803) (lf 7395894803)) (node (lf 32132404935) (lf 14522128550932) (lf 32132404935) (lf 32132404935)) (node (lf 62772907) (lf 8598475701782548) (lf 62772907) (lf 62772907))) (node (node (lf 29031214228) (lf 218455) (lf 29031214228) (lf 29031214228)) (node (lf 33201942195) (lf 12392873352220) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530564) (lf 15971285258290) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8953355323415726) (lf 13078997004326) (lf 8953355323415726) (lf 8953355323415726)))) (node (node (node (lf 3412485) (lf 64874167) (lf 8601228507404338) (lf 3412485)) (node (lf 31052353159) (lf 26216517660) (lf 31052353159) (lf 31052353159)) (node (lf 31289) (lf 23129538600) (lf 31289) (lf 31289)) (node (lf 66435789) (lf 22831715336) (lf 66435789) (lf 66435789))) (node (node (lf 11839114384516) (lf 8989227831901374) (lf 11839114384516) (lf 11839114384516)) (node (lf 16241060825228) (lf 17061789054992) (lf 16241060825228) (lf 16241060825228)) (node (lf 61710027) (lf 17069842153548) (lf 61710027) (lf 61710027)) (node (lf 60657319) (lf 12938336296974) (lf 60657319) (lf 60657319))) (node (node (lf 39660179) (lf 205107) (lf 39660179) (lf 39660179)) (node (lf 8202250803) (lf 13764321644568) (lf 8202250803) (lf 8202250803)) (node (lf 10892382737) (lf 14523743364132) (lf 10892382737) (lf 10892382737)) (node (lf 34019333837) (lf 11704337454116) (lf 34019333837) (lf 34019333837))) (node (node (lf 81439) (lf 199017) (lf 81439) (lf 81439)) (node (lf 14969369) (lf 16516862994460) (lf 14969369) (lf 14969369)) (node (lf 111255) (lf 32807643192) (lf 111255) (lf 111255)) (node (lf 12955629020815408) (lf 13491852308522) (lf 12955629020815408) (lf 12955629020815408)))) (node (node (node (lf 3936775) (lf 65399529) (lf 16793889441848) (lf 3936775)) (node (lf 14103629321) (lf 21231584798) (lf 14103629321) (lf 14103629321)) (node (lf 30791799493) (lf 8882977021943848) (lf 30791799493) (lf 30791799493)) (node (lf 6381115388755739682) (lf 31165804552) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27821153927) (lf 209815) (lf 27821153927) (lf 27821153927)) (node (lf 14910510631) (lf 7262018771392528) (lf 14910510631) (lf 14910510631)) (node (lf 31863445189) (lf 28363475976) (lf 31863445189) (lf 31863445189)) (node (lf 33483510503) (lf 6625951826855956) (lf 33483510503) (lf 33483510503))) (node (node (lf 28635900563) (lf 217409) (lf 28635900563) (lf 28635900563)) (node (lf 8201194005) (lf 14039999593500) (lf 8201194005) (lf 8201194005)) (node (lf 28105874065) (lf 28363481126) (lf 28105874065) (lf 28105874065)) (node (lf 8882986311850156) (lf 6626916047021092) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 25443865) (lf 215409) (lf 25443865) (lf 25443865)) (node (lf 65896107) (lf 17069305270300) (lf 65896107) (lf 65896107)) (node (lf 25473609) (lf 14527778299972) (lf 25473609) (lf 25473609)) (node (lf 64875251) (lf 27938287664) (lf 64875251) (lf 64875251)))) (node (node (node (lf 4758336132710927364) (lf 130811) (lf 8177093236006972) (lf 4758336132710927364)) (node (lf 31182900388) (lf 14045667956808) (lf 31182900388) (lf 31182900388)) (node (lf 60658375) (lf 12392884889646) (lf 60658375) (lf 60658375)) (node (lf 30726757) (lf 8595176093132812) (lf 30726757) (lf 30726757))) (node (node (lf 7259959083209862) (lf 210207) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16380782793894) (lf 12527360030744) (lf 16380782793894) (lf 16380782793894)) (node (lf 8318658068976780) (lf 28356665356) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 8742248285587656) (lf 16787446980628) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 41759383) (lf 212301) (lf 41759383) (lf 41759383)) (node (lf 16792832795812) (lf 16515252375580) (lf 16792832795812) (lf 16792832795812)) (node (lf 124627) (lf 28369254448) (lf 124627) (lf 124627)) (node (lf 32409243343) (lf 8317827504185380) (lf 32409243343) (lf 32409243343))) (node (node (lf 10277415441155076) (lf 211325) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 66419381) (lf 17345794844700) (lf 66419381) (lf 66419381)) (node (lf 63059) (lf 10189278287880) (lf 63059) (lf 63059)) (node (lf 6705727369736931380) (lf 14319978842160) (lf 6705727369736931380) (lf 6705727369736931380))))) (node (node (node (node (lf 69253) (lf 8742593090398388) (lf 7331292567861298) (lf 69253)) (node (lf 5299825684777029154) (lf 13423691717656) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25683648159) (lf 7191377027829790) (lf 25683648159) (lf 25683648159)) (node (lf 113245) (lf 11429454825480) (lf 113245) (lf 113245))) (node (node (lf 9431338016052228) (lf 13449173917031518) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 25412589221) (lf 8736188997316624) (lf 25412589221) (lf 25412589221)) (node (lf 31329723081) (lf 14045642004552) (lf 31329723081) (lf 31329723081)) (node (lf 31252071) (lf 16786373238796) (lf 31252071) (lf 31252071))) (node (node (lf 21258769) (lf 210223) (lf 21258769) (lf 21258769)) (node (lf 5516420680164066322) (lf 14041898588184) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8389164252632262) (lf 14525081352212) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 121453) (lf 8600949602963476) (lf 121453) (lf 121453))) (node (node (lf 79387) (lf 213345) (lf 79387) (lf 79387)) (node (lf 16930540709014) (lf 14179586563100) (lf 16930540709014) (lf 16930540709014)) (node (lf 8600133718083732) (lf 16797529598002) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 15195757137) (lf 16377544470566) (lf 15195757137) (lf 15195757137)))) (node (node (node (lf 9705989) (lf 8953906156129462) (lf 14318905096248) (lf 9705989)) (node (lf 15829951401606) (lf 27431573532) (lf 15829951401606) (lf 15829951401606)) (node (lf 35395) (lf 12529518537768) (lf 35395) (lf 35395)) (node (lf 65119) (lf 25248686088) (lf 65119) (lf 65119))) (node (node (lf 73231) (lf 66450161) (lf 73231) (lf 73231)) (node (lf 89647) (lf 8736601314180112) (lf 89647) (lf 89647)) (node (lf 105037) (lf 17070110589006) (lf 105037) (lf 105037)) (node (lf 15194181193) (lf 12938336301070) (lf 15194181193) (lf 15194181193))) (node (node (lf 47001235) (lf 210231) (lf 47001235) (lf 47001235)) (node (lf 8201201189) (lf 14588955371544) (lf 8201201189) (lf 8201201189)) (node (lf 13040392777) (lf 14525085546532) (lf 13040392777) (lf 13040392777)) (node (lf 32408718029) (lf 8385584908751908) (lf 32408718029) (lf 32408718029))) (node (node (lf 25677344399) (lf 209257) (lf 25677344399) (lf 25677344399)) (node (lf 31748649) (lf 13768341875740) (lf 31748649) (lf 31748649)) (node (lf 114375) (lf 15971287879740) (lf 114375) (lf 114375)) (node (lf 32409246417) (lf 7331291494119466) (lf 32409246417) (lf 32409246417)))) (node (node (node (lf 39657095) (lf 128635) (lf 16795500060728) (lf 39657095)) (node (lf 7661177353) (lf 51206240) (lf 7661177353) (lf 7661177353)) (node (lf 30789700229) (lf 24472764470) (lf 30789700229) (lf 30789700229)) (node (lf 117443) (lf 13494268229640) (lf 117443) (lf 117443))) (node (node (lf 23529856651) (lf 208137) (lf 23529856651) (lf 23529856651)) (node (lf 5444222897855679502) (lf 8458424870280208) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31864494789) (lf 28366627848) (lf 31864494789) (lf 31864494789)) (node (lf 33481412265) (lf 11427312061460) (lf 33481412265) (lf 33481412265))) (node (node (lf 28635900549) (lf 198981) (lf 28635900549) (lf 28635900549)) (node (lf 5552520258781471764) (lf 16513910193180) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401365705) (lf 14525354507302) (lf 32401365705) (lf 32401365705)) (node (lf 17075330639) (lf 12941289091108) (lf 17075330639) (lf 17075330639))) (node (node (lf 25442841) (lf 202101) (lf 25442841) (lf 25442841)) (node (lf 17205419926698) (lf 14595931543580) (lf 17205419926698) (lf 17205419926698)) (node (lf 31765017) (lf 16795923703876) (lf 31765017) (lf 31765017)) (node (lf 64874163) (lf 32779563056) (lf 64874163) (lf 64874163)))) (node (node (node (lf 4758337233298133508) (lf 16809519677) (lf 8600954971672636) (lf 4758337233298133508)) (node (lf 87595) (lf 17344202864712) (lf 87595) (lf 87595)) (node (lf 60657287) (lf 16516057710638) (lf 60657287) (lf 60657287)) (node (lf 30722597) (lf 11288799365132) (lf 30722597) (lf 30722597))) (node (node (lf 6581132813) (lf 204069) (lf 6581132813) (lf 6581132813)) (node (lf 12869161) (lf 14588952197144) (lf 12869161) (lf 12869161)) (node (lf 10892381711) (lf 16795909023756) (lf 10892381711) (lf 10892381711)) (node (lf 8742248285573288) (lf 8315763772384276) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 48049811) (lf 216399) (lf 48049811) (lf 48049811)) (node (lf 16792832788628) (lf 23398997020) (lf 16792832788628) (lf 16792832788628)) (node (lf 12504566293) (lf 29985120304) (lf 12504566293) (lf 12504566293)) (node (lf 32409231023) (lf 8600951750447140) (lf 32409231023) (lf 32409231023))) (node (node (lf 10280715586651140) (lf 219517) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 97855) (lf 33855422492) (lf 97855) (lf 97855)) (node (lf 6237280849675981850) (lf 13075507320840) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33484564149) (lf 15970863194160) (lf 33484564149) (lf 33484564149))))) (node (node (node (node (lf 71303) (lf 33354359) (lf 8598479728314418) (lf 71303)) (node (lf 23532490375) (lf 26212352024) (lf 23532490375) (lf 23532490375)) (node (lf 17480430476446) (lf 14589760677918) (lf 17480430476446) (lf 17480430476446)) (node (lf 25475613) (lf 12941289080840) (lf 25475613) (lf 25475613))) (node (node (lf 9434638162336260) (lf 6885977045520137278) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 31859235499) (lf 11976528377872) (lf 31859235499) (lf 31859235499)) (node (lf 15971962424516) (lf 14595397822536) (lf 15971962424516) (lf 15971962424516)) (node (lf 62771943) (lf 15961736376332) (lf 62771943) (lf 62771943))) (node (node (lf 27955371148) (lf 220463) (lf 27955371148) (lf 27955371148)) (node (lf 32662973107) (lf 6415533324393496) (lf 32662973107) (lf 32662973107)) (node (lf 8389164117101710) (lf 15971277393940) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195228749) (lf 6274247689784356) (lf 15195228749) (lf 15195228749))) (node (node (lf 81563) (lf 220075) (lf 81563) (lf 81563)) (node (lf 16255315509) (lf 17340694551580) (lf 16255315509) (lf 16255315509)) (node (lf 60999) (lf 29980392504) (lf 60999) (lf 60999)) (node (lf 15195742769) (lf 8175715893671974) (lf 15195742769) (lf 15195742769)))) (node (node (node (lf 39131781) (lf 16267915833) (lf 16792815695928) (lf 39131781)) (node (lf 7661178405) (lf 28505319452) (lf 7661178405) (lf 7661178405)) (node (lf 104131) (lf 14041347037224) (lf 104131) (lf 104131)) (node (lf 114335) (lf 31165800456) (lf 114335) (lf 114335))) (node (node (lf 10615537167) (lf 66711792) (lf 10615537167) (lf 10615537167)) (node (lf 14911036971) (lf 8878025998356496) (lf 14911036971) (lf 14911036971)) (node (lf 14651005453) (lf 17483234328660) (lf 14651005453) (lf 14651005453)) (node (lf 16270021161) (lf 16374323245070) (lf 16270021161) (lf 16270021161))) (node (node (lf 11416121877) (lf 220471) (lf 11416121877) (lf 11416121877)) (node (lf 15717393957) (lf 17337741787160) (lf 15717393957) (lf 15717393957)) (node (lf 13040392721) (lf 15352403632164) (lf 13040392721) (lf 13040392721)) (node (lf 32408705709) (lf 12941289087012) (lf 32408705709) (lf 32408705709))) (node (node (lf 15281266961550) (lf 204141) (lf 15281266961550) (lf 15281266961550)) (node (lf 50166427) (lf 24452819996) (lf 50166427) (lf 50166427)) (node (lf 102039) (lf 14526166108222) (lf 102039) (lf 102039)) (node (lf 63298281) (lf 14317562913840) (lf 63298281) (lf 63298281)))) (node (node (node (lf 52252295) (lf 33355379) (lf 16386939738168) (lf 52252295)) (node (lf 14107828777) (lf 14044991363118) (lf 14107828777) (lf 14107828777)) (node (lf 8036632260609156) (lf 17069855797324) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124651) (lf 16793084132360) (lf 124651) (lf 124651))) (node (node (lf 27824823943) (lf 206093) (lf 27824823943) (lf 27824823943)) (node (lf 25681548943) (lf 17336668045328) (lf 25681548943) (lf 25681548943)) (node (lf 31864494733) (lf 28369779720) (lf 31864494733) (lf 31864494733)) (node (lf 32407669417) (lf 8596688995374100) (lf 32407669417) (lf 32407669417))) (node (node (lf 7471476828873860) (lf 206149) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 24340417173) (lf 23129509916) (lf 24340417173) (lf 24340417173)) (node (lf 16520780028104) (lf 16246160021542) (lf 16520780028104) (lf 16520780028104)) (node (lf 17074802223) (lf 16377276035108) (lf 17074802223) (lf 17074802223))) (node (node (lf 12817) (lf 213369) (lf 12817) (lf 12817)) (node (lf 17205417301146) (lf 14596199980060) (lf 17205417301146) (lf 17205417301146)) (node (lf 65385161) (lf 16795926849616) (lf 65385161) (lf 65385161)) (node (lf 16271074901) (lf 15968178829360) (lf 16271074901) (lf 16271074901)))) (node (node (node (lf 11279883) (lf 13378667733366844) (lf 8317831799152708) (lf 11279883)) (node (lf 20492642436106) (lf 17344739735628) (lf 20492642436106) (lf 20492642436106)) (node (lf 10890807817) (lf 13768079740980) (lf 10890807817) (lf 10890807817)) (node (lf 61196997) (lf 8596275604768780) (lf 61196997) (lf 61196997))) (node (node (lf 10876100105) (lf 200999) (lf 10876100105) (lf 10876100105)) (node (lf 29647407) (lf 17337741752344) (lf 29647407) (lf 29647407)) (node (lf 6020121941324106766) (lf 28357193742) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 28628523) (lf 13488899518484) (lf 28628523) (lf 28628523))) (node (node (lf 6414433838244998) (lf 212309) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470687271) (lf 27425544220) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 31999188016) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34288291535) (lf 13078997000230) (lf 34288291535) (lf 34288291535))) (node (node (lf 24337795717) (lf 215423) (lf 24337795717) (lf 24337795717)) (node (lf 16539167) (lf 17488066179100) (lf 16539167) (lf 16539167)) (node (lf 128733) (lf 16786373220360) (lf 128733) (lf 128733)) (node (lf 34022484709) (lf 16248963387440) (lf 34022484709) (lf 34022484709))))) (node (node (node (node (lf 99979) (lf 66974455) (lf 8319478650687538) (lf 99979)) (node (lf 31048683143) (lf 21215591452) (lf 31048683143) (lf 31048683143)) (node (lf 16544305) (lf 17063668138014) (lf 16544305) (lf 16544305)) (node (lf 32815693) (lf 22294842376) (lf 32815693) (lf 32815693))) (node (node (lf 23257750149) (lf 66973423) (lf 23257750149) (lf 23257750149)) (node (lf 31855037069) (lf 14038120544272) (lf 31855037069) (lf 31855037069)) (node (lf 20748875) (lf 8458432923343948) (lf 20748875) (lf 20748875)) (node (lf 64872167) (lf 8177086793555980) (lf 64872167) (lf 64872167))) (node (node (lf 54600332) (lf 208177) (lf 54600332) (lf 54600332)) (node (lf 63794867) (lf 8738114216421400) (lf 63794867) (lf 63794867)) (node (lf 15187877453) (lf 14522132745252) (lf 15187877453) (lf 15187877453)) (node (lf 12815647313021004) (lf 8174203796737060) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 16005653) (lf 202083) (lf 16005653) (lf 16005653)) (node (lf 7664849433) (lf 14042952394780) (lf 7664849433) (lf 7664849433)) (node (lf 111315) (lf 31197024312) (lf 111315) (lf 111315)) (node (lf 15194169905) (lf 12942094393386) (lf 15194169905) (lf 15194169905)))) (node (node (node (lf 51718789) (lf 13237654827085880) (lf 16793084132408) (lf 51718789)) (node (lf 6587436553) (lf 32263430172) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336398889988) (lf 8458840408369192) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 54887) (lf 23905461256) (lf 54887) (lf 54887))) (node (node (lf 23526186635) (lf 201987) (lf 23526186635) (lf 23526186635)) (node (lf 8468585999) (lf 11976541494288) (lf 8468585999) (lf 8468585999)) (node (lf 5984586550283113484) (lf 55361072) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6489413298765219880) (lf 8177087061991438) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 4974933052512019460) (lf 209815) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15719494197) (lf 11978407427100) (lf 15719494197) (lf 15719494197)) (node (lf 15187874321) (lf 16383598451748) (lf 15187874321) (lf 15187874321)) (node (lf 34019318445) (lf 16239836553252) (lf 34019318445) (lf 34019318445))) (node (node (lf 15901) (lf 205711) (lf 15901) (lf 15901)) (node (lf 50161323) (lf 14183076237340) (lf 50161323) (lf 50161323)) (node (lf 25473621) (lf 16246166313022) (lf 25473621) (lf 25473621)) (node (lf 16593399697616) (lf 16791473513520) (lf 16593399697616) (lf 16593399697616)))) (node (node (node (lf 9804456457) (lf 66451179) (lf 8316593774820412) (lf 9804456457)) (node (lf 5335924988247821320) (lf 26219692084) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 27041351) (lf 17070929539156) (lf 27041351) (lf 27041351)) (node (lf 28627557) (lf 7328126371634188) (lf 28627557) (lf 28627557))) (node (node (lf 7258857692533894) (lf 206095) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196263) (lf 11565283686424) (lf 32128196263) (lf 32128196263)) (node (lf 31867640461) (lf 31730751496) (lf 31867640461) (lf 31867640461)) (node (lf 33483510473) (lf 14313536380948) (lf 33483510473) (lf 33483510473))) (node (node (lf 14430743) (lf 214345) (lf 14430743) (lf 14430743)) (node (lf 32932981413) (lf 14041341775900) (lf 32932981413) (lf 32932981413)) (node (lf 108115) (lf 28364533802) (lf 108115) (lf 108115)) (node (lf 34288819947) (lf 8386821859342372) (lf 34288819947) (lf 34288819947))) (node (node (lf 20003) (lf 219513) (lf 20003) (lf 20003)) (node (lf 32799261) (lf 17344989535260) (lf 32799261) (lf 32799261)) (node (lf 47699) (lf 16386966215788) (lf 47699) (lf 47699)) (node (lf 16271067733) (lf 14319173532720) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 53287563) (lf 66451181) (lf 8601369972890704) (lf 53287563)) (node (lf 31587130027) (lf 33337176160) (lf 31587130027) (lf 31587130027)) (node (lf 5912387943877872648) (lf 16516863017012) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62245541) (lf 8596413043723276) (lf 62245541) (lf 62245541))) (node (node (lf 6581131785) (lf 214313) (lf 6581131785) (lf 6581131785)) (node (lf 15179469329) (lf 8877339877325848) (lf 15179469329) (lf 15179469329)) (node (lf 32132931275) (lf 15352397864974) (lf 32132931275) (lf 32132931275)) (node (lf 62248651) (lf 16787446984724) (lf 62248651) (lf 62248651))) (node (node (lf 7656974857) (lf 221525) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984091158) (lf 32257400860) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32941386437) (lf 14525089216562) (lf 32941386437) (lf 32941386437)) (node (lf 8953355324476622) (lf 16377544466470) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 15691170269828) (lf 13420736819216) (lf 15691170269828) (lf 15691170269828)) (node (lf 17062194735) (lf 12530071661598) (lf 17062194735) (lf 17062194735)) (node (lf 114331) (lf 13075775757320) (lf 114331) (lf 114331)) (node (lf 33484556981) (lf 16799258171440) (lf 33484556981) (lf 33484556981)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f593ad1c5c7162dc87198f9c2d68f8cbaa0c363df2fb8bf21e863db2b08fb62bb63d72eaa3558f4c80e8c363cf36193ad8f2c7528f1cfc241e62f331ba2f18f0d02e8bb63bf2b088762b96307428a305497d3e649763bb8c693a98edc8ba4c0d3e64c08b398ecd04a4148cb92c5cbaa2c552974a692958ebd3f24b7d3964b763ab3ee90798e9c6fa1c0824618863a331b881a844639f0a68b158e6cb9a8e5cd6a41f639318986d18e3cb8e29d8c718e2c19684f63872b38c198e0c0fe011637f2a68a298decc4a2c563774ed92618dcd04240e8cb98dbd3d64f490f18b4e2d24f8539f4e9939d431d0ca4318cb98dacace4318fa58d9cce637561c32b1a1c18d8c5927ed635f31a90ce206914d8d6c19628863572b18c462c563532b18b158d3c8862c3634b2a38942271634724e89d18d0cac62c3532b4cb93298cfc2e28cec8d22dd63373b98ef232e63333f78ffe32e632f18987998cac6261e863272eda2e18bac32a05e836149bd29a49b52ef8ba92ed8c8ce02146631f4c6a31b4f993e18c5c7be8b2631341182e68c3c6261c7630b31790361fa9121613c32e31ba1121e882da0b986455abd6ae6136307317903620091218c0c51232e62ff40d87ea8bb62fb23289318bdd3d64f453db4f6a2f62bb52f34bc90ee4ed93d94aed2ee4f592b98bdd3b64bc62f320282e684462ef31790a28b291224f4a2eb4f593e95abc3aa5ab62e70b3830d8b8c2d60c362df2b18ffa3828cb98b6cfd63fb8cb98b5d32a4cb93bd8b4d3e64a062cf0b590561c762cb42890ed8b1c2ce84443d701a83d58b0cc462218b11353cd4e3528b758afce0e3c0624f353a24d8aed24247462b73408b0a40962b33398dd18abccea37462ab33ba17e376629f34ea29d8a9c2ce8a8cbb60c449d73518e0e27584618a7c0a2118629b2dc83118a5cbb68a4d03e426628f34c8f9e1c39142422905d8a2cd0240562870278b7549dd37e49d458b34b8f0113ac0ee16284e98a0cbae372909989fc85e25c888189ec95e04852af48191d126fd3164ab499726589be3066277233893189cc25689bc06e0a8626b34c8cb9898cf1a89853373c69335899c8d2011487f2178ae221f626337a8e35897c0e6077811d896cf163a062572e88b75894c07e2c282b1893c0ae117615f01fa15d4d5d3a64d5624b0cd8332011624718d8cb9469d3ca4695c8b722885671a44e30f084e1890ccae3c0517745d801988fc5a6028851a328846188ec3be1ba861988dccfe3a16233345a22f3ca8d7d22cc86626e88b188ac85e3368ae2220622701e86ba101622326c898e30652434f19241887cc0e273533737a8d1638d8c8e4d893c64cd621b081811d885c0a62dd621321988b1883c0ae2dd53a334b8dd5461cd2e374517b0908f820f1929e4aa917a461924247293a21878fd21d1827d882c0a2116620746993ca48d537732391ee4f29339463d18e4dd51eb4f191e9880c082342840187fccce217806225c88823f28e3d47ccd2e4238dd1460d18247c534b323918e4d24a1b21a80a62868d4223861fb3a0a1f737e8dfe30661f347a93c648c61ef32e80461138cba011905a87ac2ea1c961e748c8605878cd063e584060098645877cf9640561db441908e40561d703a84e1874d1ee482d3ca48246170908615493d18649361cf48191a1872c8660208d0a22a61c7219808234288ad870cba62c652074f19205491d1ee4f2924524dc3c612286ea24d801218749d700b8519272c9d62fa89c986fc94a27361bb4dc91af4c591ad86dd1aa4a9d3a64a961b30208d0a0ff414f01c814d86bcae258861ab4da91db4e991d9869d1a24a7812a09d88814cfd1824cf8c8d3a5c10638385193a3ce8e3258e95868c3c2025858a10851cf4f991cd072ccee37341c7071802e072619f3e586b24075e071d7873a1d89605765de0676586967ae5e071a4869a781619b0248d1a10861970448c19864cf9633a9011863c10a306618b3518df63c461874ec93b64a252c34ee8de34e592c1377cde23248ddd84dcc6684d618316aa17985fc91a2428b7585ece0e3c14e13384851985de1763cf8f3a82861777e48f327e561733828efd3e6cb763068f9a32e90ca417616f1eaa16b43590d232e61670ca8045858c8ce234846124dcd1a109492b24d8b4624a615f2198b0a34088b1856d14245b4e0b3828e0630661572ec8311854cbb20c54d8b4c78d874f592ed31dcd8a31d8d85853c32a045614b24f8979851c95228b513331a8b7644c8c19464d1924b861430a6831184fcc6623289422a18a2184ed0c213d87d21e961372328a2984cd0c2445612f25089c13c3cc6a41590ce45385b61e94f0b70e9c5a1229c6d1e7cf0e3288f090c6cbb60c543070c68b4e0c1479b1e78c161e6612b37b8e35849c2da0c98371848cee23b981c1847c5c2118611b3938e7232e61173948e7632e61130cb836563ad8ea592872a58f58eb1d3873663a40ff03d80fe306610f0958645842c3ba0f5610701b8151) (ReplayFast.packedGroup 6 0x11864ff3828f0593ed18a4c264f733b88a993ccba28d464ef10a872587ac43687a64e7939907193ac0823428405939cb2e23e64e32cb907d925c93e27a63e71ab84c21c8637f18987158d1d2d627a633f8d0a31701f88a98b7c19689fc94228862633a887fe44a61d72618c19869ce9e27a619b00691a94f9d04642653d7225a3414f2c8ca24953c70b780454b2ca3e38c897627a92d64b253b7316a3454eccfda8b753a7217a1a54e5cbaa0c5517b19691794e0cbb28f949032e08901498d036498537f1a5a4954d9cc668df43d733883d54d7cc428c5534731ba33d4d0ccbe89844eb0ef84e94ceccd289f46170f186154cbc48e8664c730f0a1d5106c3be106461f0f1861d186c3c618646230f18621108c3be108441f0ef841d13bc3c213b44e70f084e513cc3c213c487b2178879220c85e22043d30ee83d10f7c3ba0f749ef31689ed2bbcac22bb4ae72b08ae52bccac22bc4c573158c71448cc5e44843573188355449cc5e449511f317911d44bcc5e44b49fb31689f927dcc5a27d49eb31689e927ccc5a27c43db0ee83d90f3c3ba0f3517f4cb917d4b1d32e4b1401b4e98019465d3a646553074f293054a8d3ca4a851d74f291d54c5d3ca4d952d34e592d1470d39647052034e592014add3b64ad51ff4ed91fd4b3d3b64ec527f4f592cd495d3d6495521f4f9921d231d27e231531349f93814c3d27e4d752b349f92b146fd31646f519b4c59199472d37e47251774f1917546dd3c646d4c8f4d08c8d4c2d34632353074ce8c8d2f7d3122f74b3b4c28b394add3062ce517f4c38b39231d2b6231401b45f8019109c3be109638f315a38d876ccea876634f2e88c468d364df0b3836544acc5e44a488f312888d936cbb28b9622b019a229867cd0686761e31aca1e1860cd468606147319a145228c86622848af21988ad3e9cace3e942672b482652c7cac62c74b132b18b112c6cac62c6495b21b8959229c86622948ab21988a9288cc6628848e321a88e1289cc662894a1f3198a1d28acc6628a4a2f3198a2d453cc6a45364d70b583190dbcc6e0db436331b83610d9cc6e0d96407202a4058dad04a8da612731ba125934c2ca0c249032998901933cbae36f9099932cea67e6437331b8371931c8ce2dd64c32328a9624c64bf24f897592ec0320ab64b725089cd92ce2ea01164af064a4ab0cb88120dacc6e0da64a78ee9079928cca6374488f2b19006223649f34c8dd9926cc662328b75925c68a1a69e9d8bacc6e8ba649321c8925923c80a0b9871d922cae26bc47c33f287c14f6c2ce85447c32b08c421f093d9921d2fa4f7648333c8dd54f6d0ee09d93d94aed2ba23e647f05e818601163e72aa830a2db893162ec29a8f9562b58a826e62e647b861885991dca763d364731039ee991bc26a0c3646b8b48859919d0be42e8cb9918cbf230591154afd3b64af4e433968e4232e642f0dfa42d917c40e7b9645b41f93aa4f8d3e631793e2448524b4e99249915c19208e63473d089ea387a3458d6cc6e2328a968d664531d0a44f40c907d240cd760308876240639f2eaa39d25fc11a25f643b05080452bacac22ba64373d493b24ed938d8decba68de641b21d88f962cc6ce62c86d12c3c37e2c3518b00693164624e972038e958fbc626201929a0cc83368fb639f403a39d8cacce632e4b172b18c4a2c562c72aa8239632cac209a8aed62cc07a0ff589f2ec823e08e80f2056807601b8926624cb6e0c2562741f8e9e90693b94bed32e4be52d74f992d54b8cd2e3bf529b43087ce8ca522f317902e48b52631ffa41d48bcea23d3912a8c693852c3e42e2c387ce90d83aa5898c6e8b182ce0ea96ae1d2880a6278812624840e177881a632903631787de0cb8c6e0e8836255c815e06598b23ac859e48a922248b932e4ed929a4b892624fea43a44b8b322f589f98decac68de644b2ca8b261c064472b08b8609d8fc230e8aed8d3cac68d362c32b1a2c1910cd762e680c222e8a4e23f643f0ea962590ec7de2048702103989190dc3aa626641b3d393934e593912c3e41a2c3a42d3a5c6268b34b0f31a90c2206832e1e98e960ea8b0e8448b728d785b60da643311c9c592c3d6ae627873290c9891223c88e2c3643317787e27e14e974158e968d764232068c6a8b1641b908a41a90bc3aa600637b3fca379906e41a0ea962690acc6e8b1611331ba111906c80a0eaa419589c39a589641b5ab989e40da4198e7cac6312a39d7bec2ce0c54f0b7be84b63c264274a6922d908c3aa632641f1038701906cc5e0e883aa0e6980255c962631b832e8bc82ce8b1836262787de204815e065989262c85de1038eb244a859e4fc92274e59225905ce663139115904c4de1ea640f2b1a39d4f4d07a1c6c71a4f44f0f8bd92853a5d0ce203832e90187a63c38e95902e3ce41e428f0a7828e011640731b82e60cb8371900cc4a44563ff2508c198fecc1227463f70a280458fcceda45c63ef0b587161c78b4a11083128fac292011471b)) (q (ReplayFast.packedGroup 6 0x3e5864564addda77c9ea619aa009648d92a6488a4664f68431a086567995ddba109dda1a09e91a10c6521959d91646ca6a646591f28f8a4a647591b2948a76646592b28e8a5e64a683f37d8e81a0ecba63128ff28d068373b388d6287489731189422a28e5e22589c1068c1a2853659b313a5994e0d3820c28daa2dba21224968332e38a46315682f0948102011682b2e38c2a315533732f9335a09ca9a3df6823028a7a9a07d3f24fd92de4ca89ea2c88c55a06ce9e869903696e68172ea82960c2681336d909988ecf8288e680f8259f8e3cda091a02ce0233f85263a268071488072056680310387fe7c367ff9ff9eaa78f848670c67ff9ff846e1279c459ffdc8e11c9f199fed3924c967f73128c4e8845e2b2398dcd70edc3a126848212c9c1d70ede2a129847670e5e2b78a9c219fcc01e00c82a59fbcb9229aa6d19fac4761209e6d9f9c3f240286cd9f8ccfe0ff67df16a84559f6cae27d362d78b5907d78ac48e78a67d700e82b1778e7d67789e9a1a29d85778c6861a09de19f5e01a774869a7a267d301b82b1847cd4684767cf34c905d9f2c07e01167c73098c559f0cc2629a8c559efcc262978c559eec1ae06880459edc07603c8151953e54e36067b301e80822c467af32a8cb23c167ab1189052351914d9e9cbd627a4e1338487a19e7e3429e7a3519e8e3528d082569e7c07e0a8679b2fb8bf21e9679713d85499e4caaa9e3cdc624c6637919a6359e2cd4e118526f49b92e59e1cb6e0b88a229e0c952011677f28a8a262db8c120dc62c32e8a2c19decdfe256677701b80762c4653f3ac88ba24fa53e44b647f0d9a47e859c3660db836a0b8a1659dcc17e06280459dbc0f2070676b4c391e59d9cc0e27067630cb83699d7cb4e2db892d9d6caa224a6757236818e288675332b901d0d9c3260b683659d3d0361bf674b2aa823d941c326941674741e871a43d674313d85519cfcd82034919a4d6673b0c98c199cdca0a2ad673324f89f19cbc4f61e6672b43087a19c9c33219167233e8864594bc2e294b61a7298893e22ea1a5990e64241f63b7316a3b59c7d0ca453525b2bb925a1a7671b47691a99c5cdc62aa89299c4cfba3ed98f99c3cca640764bb007a4b99c2cd06101522f35a922d9bccb929bc670739a85499c0c15e0d566ff06682399bed12a8ee907d9bdd12a8c78c559bccb862e7965d9bbc91e2438b7534dcd3634c8b759bacc222bb56635988b9665953e34f88c559b9cc2296d66e32e1a6df3f08c3296d66db21d8ae9921e4868b266d7428a4a644866d341ea2d78b58c55557d02e40c9915547d51e557838e56a66cf03b856a138632314ca3219b2c50632e66c749b93f99b0cb863ed8c3696d525b4be92599afd20a48d66bb0b5a1519add18e38e66b3399a12d4f8d3e24c642b73138e6627042ab0ad80260aa47471d197fd9abcfb641e66ab2eb8dbe24866a734e84619a8caa608c669f3a891299a6c106011623f041a23d384c10638447c342887c188dce0288d669710284d59a4c86e306668f3b58a1d9a2c942274668721da0c19a0cd2e33a8cb94a6c32e4a6667f40b907999ec42a1324dbb3688dba32e667710b84c599cccf699bcdf632e530b4c289be21e666b43387a1999c5c23c1666386d8879997c3de996d2b24794ee33bb8ee232e665733e88a9994c32a0688361993c8e22dd664b8f39071991c2ba0c5664345f93bd98fcca6405663b25289d198dcf9240566333998e5a22a662f1cb907998ad0ce45366272328a1d988c2d60c5661f0b48309986c5b685e66172dba151984c2d28a8660f40e8fa58a6cb4a8a6660b01d88a5981cc12273660301d8d0222b65ff22ea49594ecc222df8a5e21da53997ec18e01141ab0dc819f06781aa011611f028a11d97dcd7691465f396a911597bd0c21f3911584bca8a84b65eb18f8fa5624cb46624652740da525979cdb632e65e32508a2d977cd0a88461931b2a1921b765db2dc8315975d2de4c965d328ea495973c5aa14384c60fb8045972c8723eaa341971c8260d965c3303911596fc87225e65bb4b793f244a65b79028aed96cc07622a656f95b93f196bcb720d965ab30389d1969c43a4168d51968d056209914d967cdca36d88a98cec09e8ce659b9198c19632cfaa63265973a89125964e11a963c946270658b413862e3e965872f5911d960c50e1e9657f2538ec2287657b37a8cbe360a57738ea5734c5935195bd2de27c656b1e58c19959c03a0a865633299011947c2de94764939248ae5285ce0a2858959913c746913655f2328a21956c94a271655722e89ed954cd7e953d3064d4654b33d8e85951c94630653c70ba93c5362cd8a2b965430da8b72305914d94fe3ae27a653b2ba8d864c78c554aecc3221d92ba2ba653727a8f4294cd1924e6652f0b6804594ad02e949d0a244865230cb8361947c62a099651b34088a9945e3ce2b965132508a1d943c8ba27d50273a989f5406d0263269019942c93e27b65070b68265940cd46) (ReplayFast.packedGroup 6 0x8df6a132e7876241f6a0f6ba9bb23ca9bbda82c3e21316a0721a8aca2dd69f7a7d8a3a5df6a0331a8ac631290b603f69ff511839651e69fb04c813e01164d32ea828a93469f728d8a5e5ec65172e1a515a37e8daa3769f30628442a5f69ef18c82670b28265a7adfd2214a0c50c3cb3e2d6830da79c2d202c694306288d2a5069e32a6a6fda63c2d6a638315210e9e221388422159fa1a78e9e27e1885281569e3211883a7e0697f23480b1a5ee97aa5f69df24c8926a76ccee88463c7205a3f298a63472e1a3c529cca7229a8a3e566546f51b8045515d45601156273a796263d38b228d193859b7e73294c8f4d589d02e58964930a68305037cb863f0a6de41e826a4eb830a3618b6e92440db0368002037507741d8b2642069d740b8c3e3ee87ba8bb69d344aa3ae9cc6517945908193bc82241582d693b640b2e68c3221d8fc290269cf204a111a71d02e1fda2ed929cfb62e1902e1fda9c694a884e929655f2a5a55da72d0564128645a71d02e30c8fb68bb69a730f8876a6969c30b9881e0db69bf0668efa28a69bb28f8f49359c93e3a7912a4fb93f24b3a3764b7939227a8f4e3d28b322c888be2308d6e3598e261bf870241e8f824dd8421317cc5e8c69302a6dcbce448685330ca6d957ec3ae0ec95490e9c3a60e4839654643a70e995f9a03c482a14617785da80d8e5cb8e8e552bb2e092b9648d91a648591f294991d47cccea47c6873128a87188ec65a88e626340da261913c2da0d84b371a28b35598e6f259848c72e7a44d218c862231699731aa995a55cc22a5565e7340a5e5a01d0a28c267df351a7dd068c95206865c703ea8054a6c2e697143d720292990eec3ba0f5533b0189339275c5aa27569b33e78cae3298f063e8914d223cba222369af18da3699e9ce9e9e99125448d02e448678328a8a26236a781a6ae38e29d93264e48f51895cac689569a73eda40b9028ae5a68ca4622e89e9285cc1a0428a158f4d0568f453d340b93d28b252cb24f8c3e4b2699f1b786ca3e59011a66c32e31b90c23138c19a11c93ea1169972b2886a2eda99340f8b75a63cb4a1c8698b3de823da5eccaa3278ddaa608dd14bccfca4bc8aed83dcaa2a5e60f383c9fde3c8a0f5a61dde277f865276667ef309a7eda60caaaa5e697f219886a2ec892d9d7e75e854696b0e094011e2c78a30654e3415a9690adca8a0ad54d35388a3a29794d1538d4e229194cd0adc86621b82b5a5ec86621a8bb224969772a6a9759a1ca369a153832ec9381a5dc86e21aa68d9aac86621aa6a9a5ccba62c4696f2ed8aca21a9046a5ac2d62dd69670b98725a51d42e0e69479808e94651e5ebf8089ebe7ab865e81a5ebf194864e7af60237a5a01619da021a58c7caa57c3e21b3695b060895228869572df8c559ffde7a7e486767eb5c3b70ea7fda54c42a2018725979cb0a22b50f7367a5e543ad0ea2f190f5a16c106383a8598c7cc568c7912522cc07633e88b1a53ced23b18cb9544c01e00881cd52ed4ba32e43a754483a656e632303ea321a52ce1a32e69470df949587cc09687c532f0ef932da50c42e02c693f189882da4ee76a35f67e301ca7e1a4dcc960ff69330df9845a4bc39a0ea95f96c9db2631ba42ea4ad67a0e596f9a49cd3a11569233e08621a47cc6a4598dc245a691b25b96eda45d19a47869130e29679a43c34a2b896f5a42c23a054690734ea2b1a40cd4611762b33dba2b1a3fd2724928619a32cbfa2fd8ec6386671b9c683dda26cd3a1175b271f29ad36b48852a265ad36b488566c9651f37b84f16a4cd461155a4b0a1a51d690c0a2114599318d8fa5662d98a6a4999a11c9a49662d99211a847e662599366484966905acb34ea8c9669e902669a8fe6b269036929a5a12a9989669c49212599a5a3fc49e66668fb34e8459a3dc6ae1ea68f3075808e03268ef4239011a3ac8e62ab68e713d8545a38c3aa0e89559a37d69a0ed9521a36c3920df839655268d7a3096759c6e71a04768d331a910245a68cf2ff8bfa31a8c6e20b84f61ea68cb116803632e68c7113872159dd6760ea97f5a30c37e0e596c9a2fd6ca0e59675a2ec092a2346e71b98619a2dc6ee10768b30e883b65a668af0248425a2acdf213c68a70748151a28c0a216e81cda27c096165a88d005c6220059349a26c84e6b2689734b8c6631a8df63d58efda24d182108688f3498421a22c7ca15268873c5a83da20ce5632e687f4c391f9a1ec2fa56f6877351a2096cfc2069af5ae701783cd69dc0a207346fb1be9b3e6b2849a6964b3719e86827b046fb1be9ae61289a491bec49212b9a751bdc6fa2cd86f5a1cc49a1299c59a1bc1061698519a1ac052842686702b80a22886863335a85e86a8e399afc0ea9af666737d8d463d78a0a999685f017a1099afcdf215b86069af84f1a14c096a14685b16d8519a15c6068818121a14cd1a87cc576181a1f2108684f03a856213c5dd3a139dd21a39e89a13c6621979d89a12ceb2449684722e8a4627b5ddb))) (q (q (ReplayFast.packedGroup 6 0xb087fa9076c1f33e8cf68d06c1b3eea62db05ca4aa71c8ba05b8ea6a716c1301b82a5b03c3e2a22c4f6a22678f2da8b4a9e3627f2a3a27db01e9fa15165bf24fa5bdb00d3ee4b39071aeec756aee63db94a92ee8f66beb3a98599409c8ba4096b7f22689c58a1c0a68a16b2fadf8ae9a85ca62a8569a7037a9a59abcb869ab40dfb00ab2e4fa8d860e283960df80de57883060a6abe9ab0cb9aab06c03ae8ac020e5837e5db90321ceac065f1a6c2b02c26a0c16c0792480dd97dcb9a97d6c03ae883960df97e23a580dda7bc332a7b6bff05f8229afec316afdc4da13182d29a96bf30a48305a4dc07203e8522a4d8519afbca8ea566beb09aa3da5f161bb86e8e399e6c8169e663f341588228fc679b1f2a799af9c9422a389cdaf8ccca0f76bdf5f285fa5b16bdb2db8315af2c816af26bd757083e256f6bd333883ddaf3c0fe2566bcb1f2a72daf1e7760544087224a7769ec8085af0c5de5b365ff28da5fdaefe336ac963db30da3d9aeecd7641d675b221a759ae0c396ae06bb72928f4daeccb5230640dfa3680de0df83965e8abaa5beabaf2a9ab99aead06245c6ba791e9075ae8c38a0e5837e5786b9f1fb85ee2166b9b051823d4edc8ba4ed6b97880854dae4e24a3066b8f25185123866b8b03c823dae1cc2a9b4cb929b46b53ad49171a89cedaac969c73d3a53227d4a072818b758a2cefaac958d72c4a28a8d440df037837e0e597494f3cc3e43c8bd625d40dfa698c3e3ee87baa7180de0df83965f840df0e5a9a60378ac60d3837e0e2a8dea7f95e22eaab865db90321f993ce5f598d65e1a4d2a898b728546a2731a96fa8b1a74a8cea9f984dcaaa3b5a136232818206389262248045635c2c21f990321ee8fba1d48c3e3188b9aac893aa4eb93c2473925e8bd92961c090ee216840a2f68bce0d59302057857622e9722635881617653cf1ee8fba1d48c3e38caa1ea898d6a3c3a7464f3978617b8f2a3cf8b224b59722925a6fe5ec6b870df838a578ab7b2eaa621adac4f61536b435ac85f654b69a70e5ab69929ca1a2dd508335a8b9a4b390822cba399037c396ade80de418901a0df97de5d287529298fb60df8b865f89786a699032ad0976d037c0de0dfab830e295e1adfc87224a40df037ab7b0df97c5037eb6a0df974a0df834e9ae87ba1d48fb630c8b862eca8de5db9032037a7462aaab7738c97d5adce9fa08f6b6fa7ea749adac37e5f7679b13da79958dc73a1d4876258d650b28ea509ad9cf5a98a6b633b5ab4dad7c756acc6ab721da711a87c7baa8767132e18c322b965cf433881698aa5ce1e958df0b4aab5635d8de3b58eda63558df6568efa637596b65aa7126416b5b416a4c5ad5c75e1ce985d055c5220556b534598f6aad3d056203a629ad2ccfa22864e72e6a4e5ad1c2d66396b43203a07e2119f9dacfc8ca2a5a9dd65ac64a9c48fc265a6b3b4028fe632e52d34b48975acdca62906497f1528546387897dacae1caaca88a9939cae64bd8d8637893ae9396b3335b9075385ce162566b2f1fda529231cd6a231626721aa265acaccfa152486321891f9a85cc3235aa6da4ae8d862cb93ae8e665cb10aaa15420d2ce4af908297288f9623ea2a6236b2741588224536b2340c873a41e6b1f1fd87e6645588762198de17e9851621c5de17b9885a67c6de33da99dabfeafe0116b1b10b84cda4fc7aaa4f87a5ac5d0524536b134028fe68cd63f38fc914dac3d0568f14e5b4018e5a4456b0b2a5a135ac1cd6a2988f4dac0ca3e05baa21abfd3c610d818eabec8da02c6af701caa5598fcc9298f6af381b868e7ac5dd37749e9e800866a7796aef35184d5abacd4e1176a93324aa91ab9ddce7898f367876ae332a8cb6417aa05ab7cb8696d65df020a5ddab6c8a28728cee1364bdf4ad8bddab5cea235ba6f9ab4cc963288dd1ab3c07a10066ff2a5a6fdab2c3e21b76ac7416904e8456ac3298a435aafc45211580aa3536abb3c8a099aadc8d289561ef18ea1edaace31a4486aaf0f88545aaadf821989f65aa6ea9a33e8c1a4358e8193dc91693d6aa7342a2258f6cb868f66aa37e5a0ae3cba095aa7ca023066a9b33e8dfe3a06a973808e81aa4cca23a06a8f2d28b4e1c76a4f2d38b4aa93872127bc16627b6a8b14f8e8daa1c4421c960a37e5a0a23caa0ad1c3c076884470b1c3870a2dd6a832d08c19a9fc42a1726a7b3e5aa31a9dcb862e6992da9cc93e28e8eb2a9be81e44a6a6b2348931a99ca3a9f1415703e8155a98c18297e440713d8405a97c5021e96a5b10e84d5a95cd061006a532368a2d173c4f6173651735d8c3221da515a93c4360116a4b06c8045a91cb923098fc23626a430fd8559a8fce4a32e6a3b42893e1a8dc8caa56662f40ca62d362ca5e21d8d8a3156a333419015a8bccf69c7e83e9c78e819d4cc969d46a2b17e860255b6a271ee8fbaa87871a41d50ef1ee8fba43b4f0f2168f0e43a6a233a9a73190de43641f6a1f3eeaa1b38c90e94c1ce2e3899305a85c806) (ReplayFast.packedGroup 6 0xd5831e2f483221e8a64293e914222d804a49b8b75916c8168d1c7d29cb613f5d2875293b97221fb85ee2039f8575bcd6a51e8b9a318a39e0c1abf20a197c609a8ac275b976e0b090321cea642a8588b622e97a25ec8a8e250a95a97e8a2175bcd6a51e8b9a988a4ee2d1972275b85eea7197b2abfa13e06097a28518c329b68e9a4bd9392ac1613fafbaafd75bd47a28c8a4a5eca95aabf5d63a7e8229580c07e979538310d80b145fcc26a6a4d67a7e8551317c73a1d895cd2f6c44ea69834e2f6873a1d4ab820e5974aa7f976e45590c21f396012f6c44ea69809a2e68c620d3ab820e591565f8902e1fd9d62359a9fe5d2976e0b08c5e5f1a34690293aa5e891ce8c68aa6448823a2f6a701317d0c22e688e62b18c4a2eaa4d231788ba5ec8c662a6823e08ea7760639381317cc4a40b90c231793aa41f907a3558faa8d0a35201fa63244587d245f8702102aaa6133517f40b926a8dd917e4fba9b5359d02e98883062ea826a5d28d665f15d63a698396026844eae091565f887f640b90c22e68c620d3a39e5f187ce2b08842a7f96025db882e0b0a9e25ec88ba45fa64249a8d5672be6961c05603277abf29888626972aa4e0cda93e04180fa08a4d2b2d2a5d9279c5b63df49534c491f9218cd6a91d444fa30837e2549c9a254875e0268d762e68c6211388620e597e255789e641f8bda2f393aa473a31a44a8e9a5db82c2990835622d88ba05793665ec48630e5ab1d113e9a6254875e0268d76ae88b9a0d383965f8902e1fd89e641f90ae4f09296a7f8d2a21687b243696fa39a960211397a22a98146272a202156444f39a90c25d2886244582d6239895e90297c62b18baaa058e5a3f8aa56946855a1528b1204c85060a28cba011905a237844e6628b75580c6e219286261f1a8fe7d94d2b17797225be88061f48841279d02e91649530dfa9a60e5809a1d79156b0e8d7623990623779f9122fcc4e0518e7eaf948633128c4e5f197a23f0a5151fec7521d78762580409b0dfaba2b1383961fe88bead189529ae955eac78466a698c625f8974a5db82c272b97c62b08b868d193aa473925e8c693021c0912244a809a34a8bda0d589e6218a89d72bd062312a4d2021916e2eca2c69d2a79203ca26522fc37e85482d2277abf2a6987ce8e7a6baac78bb243090620d3947a5db8046892873a84f97b222f972220ba93e05b810675848bf22f916d254c37e2545383011a24a03f8c1a042822d254d3820c1826aad1a9a60d397e25d2902e1fd89525f18b86359cfc28d1a5b64ea8bc6aac49535f896caad19062a5e8bb22b1888e312808610089525c89c9a359976e20ba8026cbaabd726d06245b4d672aa8bb20b5830a31280869348ac6430a74a8b180f2011a266028892624c998a2218b0a85f989eab187d2445495331280869348ac65f8902e51d9472ad19062a5e90c21579c9a5dba1522d982d2011a24a05f80fe306a2c6b14822e254894a5f58a325ec8d665e85c9ba7c8806892a13a5be53832eca9a68e7a622ad593820df8bb2988955e31897e25b297c65db97222b08b860b0926249a925e8dd917e4ea93ee22da4528988d56b0d53832eca622ac7a9a68e7837e2778bb2988955e418a97a5f896ca5f1976e2e182c222f97d635ba4524ea91ce8c6912244a8bda3a68e9e0d597b2057ab0922fcaaa8b188be08f817e062a43a62749df0a1a9ed22fe2c60628aaa08fab9aadc813e0a193811fec37e0e5aba2b13a9a6318a6ba5db82c240c87e61ce89de5d287fa22f972272697c6455a3465f593aa4f0925e4a586feae796fa198ab9a9b897a1726d47a312a4d2021a15249bc2d23128ac631a90c28928046306aa02042822922fc4661ce903251e82f2074855e205a6fe5eca94249b97c62b08b863f0a3464ea925e4c0870222f88c210891f646680da72b9c624418852726526f312a4d2021abfe01147fb5d2a9a69ae976e1ce87e640c96ca49b972210387fa1779266497915648092824ea97d6216ab5e35b869212e526f4558816b0e9f85277e6ba5db873a1f9903251e8c6a2eca39e1f397c62b08b86277a8c20c1abf2455828685497d62d68b720b4a24a011a5ce5c8a13e5ec816e3a9926e758914675b526f0b090c2042810630687aa313860a5e886fe49bab0184feb3e060a13d277c73a40c82c231889de5c887fa49a925e45f93aa22da4523558d6eb0dc9322aa97d5277c73a1f990320b090c2318915620597d635ba45299093aa4ee91ce49793921bf860a1e8831e3048356057a55e5ec89de279ac35b16c4f61726c571ce87525cd6bffa80abfd021cbb20a58085a50c2d2a506c539d2ac39ad1c73a1d4ab468546c4f0dfac4b0e59785b11e7fa3d36c433f8a5e9b0fc47ea2e6ba717e8d6eae96c3b5f585fa5b26c3735b85fa3d369bf232a9bda7cc2eaa7c6b9b2a8ab9993ccc4a93c6403403a401b0cce6e1566c2f3198942225a83685a8c1a9d5a249b0ac18ea7e6c27175ac23028845d907e4d201147fb)) (q (ReplayFast.packedGroup 6 0x8f040df43680ddb49ea728438fa23066d231798ea616764430b282868a85fc721da08d4b0d2c29104bcb0b3836127bcc5a40c82c298b93aa4b593022f289ed612c696216583704281c160cd8366128fca60c58373ee8fc260d5d1f74781fa71e5fc37f09fca3c69fc5467d2b246780cd076c1e60769bd1746dd1a07e9c6d538cc6a5386bcfaf38c199c6ccd69c66d1f6fd81fa72d689f2dd8e0aa2763830b2a381aa7c35aaa76d1b29f8d6a7f76313202a311b45cd3234da17e22b8ba63776bbf0ca8361abcc49e1219e35997c06a99788794dfebbe4dfaaf1b44c6927a26d0f1999e99800e00219686867a360037a7866e8006a5f011a0ef892aa5d7b3cec29894fdf32e8dd285a8fde18da60d7b1e0ee7b38cd27b160ef3388cd683b6d0b15e8eb9b41d2d68c6a4962cb911db40d0461c76cff0b5871db3ed0224266cf7046ace1965d0a29656cf33ac893ea07a849b3ac32eb3a6cef0f890f613265479518cb9b3ac81284e6ce7285914d48bc5ee48b6ce315486ba153630f411a30d568c0ae116554756883aa5516cdfb0d9319b36c7ba1ca8859b35c2d28546cd34629215397ce5e32e4d6704e814a011462b18a87d63596ccf43390561e9a1ea892530b2179309b32c5a634ea209a52caca2b38c02301a949b31c96623b88791c3ccee1c36cc303aacbf37b84edb2ecd3ab246cb739b89c9b24e24e11780aa2dd68e3948882da37e8daa38a8dd09fc24209f461f3e0861d46fc056b2480d105dc17646f9215a2bc6eaa2b51fb47e921a108800e13c6cb39ed8925b2bcbb28998925b2ac39a5b4681b200a819622ecaa6226a370658a9a08e43538c692d63a7ac360d4aa35b2ac3aa5b4655b0b481860d862c32ec8c46221a2c22a88086249828a8998136956551b0ea83a2546592f0ea992d09ec24209e6ca71ada10db28c94e28b5c9b28f9c99b27ce9eb0d6c9b3088c2630b979db25e24e1178d3a24b6c93a4583b98b5cb928b56c8faaf845634e86f9ae1cfbaae168af47a9242a2b8c821876c8b33c8401ab3c40e61568b72b48ac60ac68231b1aacd9eaccbe34688f63cc8d81903c32e433a35ea1687a5809e7aaa0882e20dc601b2eaa40d7b0c47aa2d5e9b7b09e9a80986768065ec3b229ec2194a06db22c64e1979eb1b21c1929016c374b5a31ab0d6c832e7876241e5017408a9724056c7f016834a0476c7b126a85db1dc09615d8421762dd8a19c9eb163acd4e993563758d98e9b1cd0361c06c6f1f4a741b1ad0364f86c6709482a1b18cac62b39021b17c7f29a76c530b3a521b13c1920dc823284982e2a7e6c3b415914db0dc9f627c8b2e9616c0b2db8361affd12a8eb89f9afbc2ce0db53a733489724e96be71c1a11daefdde677f869276252f330d8fca4bcabb32c9a2edae7c2ea1c76b83431abbd4f5cffa2e993d5a88ca3ea8855fb0e695f99bacb7e9ba66e30cca6e19e3caaa9e365eb413a5e9a9dcb92a9d68532e0a851adccbb298751f33d891f1913c32691340170f180154e9c0624e9653f28da53d9e1c2da9e166e72e1a6e5ad7c9463866b474389c79a79c6b297ecf96408659325090c23998a8aa79a5fa4458d029646b3f3699099ac7cf7a3db89c9ac1ce6e2a789cd3bdcef628b6aff205a629ab0cd064086ab335ca9a9aa9ccf640861ef43490d643da16a4109099755c63e87b50f342890f172fdcbe07f9d55a9ccad22b38645a92cefa9b66a3744a8b2e9e96a174289125a80c50e04569f31cf9261a7bcba68d569e74358ec2a71cc662508a8aaeca511a6fca96a6f69b733f83e23a269a72a5aa35a3fcdaaa3f415701c8155a5ed23e18168ff3648cb99a4caca9a468c31d7ab31a27cd423c167033278cb640766ff2b3901d9b8c63a09966db0668a8e2508a259a3ce7e44565c327289ce2c2a5c1992c42ea7963ab1d4a3a9990c9422a289cd8ffcc668ff66332268b1197ecc662508a8aa0da12e3978e468e165e33a688b697865e710c84c9069c1a6a9265db360887a973d2a24d465cb17f80c271b65bb03088fd96dc9422a1a625964cc66a0da38732ea16a8e165832508a8a9a3651b23593658f3cfc2911a3ce41d65179dc822993ee64a2bb64773f0872e40c8b86308ac0a96d52bb35d88ba09a92b98e0cb5a0b4a38184fc8d62dd5d6f35d875641f5c9b3a7a5ba92553c334d8dd149bcc26a9c51cf9758c5538be24a9608045318cd6e9144bdb0b282860c24bd31f5aac9056c0fe0564b1f3eaa67d165cc4e2a8a34e2218fe224a8da29648db9113e3522c78ba2872441333ea2110f4cbaa9878b1222680450d5c25601e82b1026c37e026432333583d10c7c73a1d89645026c44eae08396a69809a2f69c9a2e697d651e947651c8d6a75b974a1d4a13e5db82c240c87e68e693aa4f0925e4a587021bf860a184860e5be87d2916972217bab9e104841619883225e8aa160c797c50c8c14608f8a322a3a9c65ec431f9348baa2b1a39a4ee93924ea91ce35a90b631a8b9a318aac2ac18dea38b8596) (ReplayFast.packedGroup 6 0xb56942d00ad4824ff804200a8bce0ecad5a50e4bcf92b8cb500ad48200a93fe010942a51a8a3a309893e49b942240daa6e40d926e4478a3a3098c5a3a792b62e582be31593e24c68bce4c088ba92b8c9d4add26e44794262e388ba28e8c263168c564f8931a4c88bce4b5a8464ad815e0aeac520db88125075427515980650ca6aa509545750794b6a6094a9508d11e8bca4ae529526f1f7911e28e8c2692ba76290a941e0578b96315931a4b5ac36a118e9e327cc9e52a511f28e8c263ac911e4288b2649ba5861f787fe9d8815eb0dacde4c694d6a998bae2e5aa0690a94212c9ca3a3098b262cb8c56975a49550ad46a516a2f292b94c232d94ae53c8eb21ff9036515912a4fc93f64b7932a3158b222e589f650a815eb14545b51a8a52534a6aa53a54573078bc630a94f653b540712b84a2708511f309893ea07ad06447931a2c98c554ffc3b60ea940100ad4820ed802a4ffa96a50153ff00a803e00dacf24ff54371faa7a5327e6aa52d4c2f311a97100ac02a010c39651b402b51aa4ae32da2f292b8c2e21b8acaa66802a010803e00d8c9e0ea947e522945651487ea40d90a2961ac6a5168b9683d941532dd03e456a7ae8d74c9f30b8cb232d8caa327948653294bab7a9436a65a0f6542ad865376e071ef90f1520d4820ea94fdb80c14639fac6db3cec5260181c153bd50253bacf25426dff1c6a6adb7bc3b25056cb70648bc9517c3aa51769872a98146b2d5de317081c1362cb7e362547f2918a52516a6aa51f5d8ba619de2196866e76253ff4ff839e5006d137a6adeeb44a001b7bde9a19fa00130bcc2e51e8c4230eaded535c866535a83a5374c2f30a8c2db7ecfca8bf6df71cc85fa216546f0ea944530bcc2e308946db7cc3aa52269970b3a9959aacaaa9aa6def2199502a0e94f951bc86600a804200f803651ba83a5216deb0e7950153dd0c29a4546b53d83aa51a6de72ea8b119a4cc6e0cba6919b9cbaa9b96987778a986195866a7ac6a074118c6e0b9aa0586acdea3358e3686aa869a1bce02a1b6de3312a341a8fce62a8f6ddf33d8cb9b76d046415916db75c8ba21d92c9a79cd06a796dd337ba84db73dc5eb72c1f26fe6dc71afaa558f8c29a8f858db4e598d9779c3be3499349705edc677983027056dc70be82f672166a7131a6a61366dc3313a3fd8b7e2de5c269c792b96dd8b7e2de1fa87f25b9ac865b762df8b796fa8bc96e692b96de8988ea24fc92de0ec95c2b14815e06596f229489f627c8b222f58bc2b1a635b2948e9eb3762df8d697065be96fe973adc28b793965bd62df8b796e245797025c28c4e3f08c222a9a4565b7902e2e487521fcad2e41e826a4eaa4da8c696ea44a91229618e9a42796f20cba9c58b7d70a457970240badc22a983b2570a39e91596f65b78c227bea1522d196ea961a2de5bc6dc30b3a5cd8d6d6fa5bba35a5c283b257082ce40da4ae948a1125b781961f7926e5bc635b8bc96e50e1c362304a3590ded3f24b7a5fd0ddc3760de8385628c7e61fd98a1962cfe6962522f1fc922dafbcc12270670b97784cd9b9c29a2c6472f3f090321cba6e5631d036b5257075c183aa631653f20a8192afb653394ca495601c2cea7343870e195c157dd0361ffa53d545e7b29c2437754a83765454747601874657d58eb88398e99cecad29ce6dbf4118b75b6ec94627466b3313a6b17c0df2278c866e7c06da730dada5b29cf96b296db72fb8e19b6cc2d20c55e3b78e9f8e7c5846a7a95e3bb6c9e7611e9e39b6cc46e1249ef5a7cc2bea7c6daf7169c3e11a9c298c0e302175610703ca1059f2e152b3583060b2a7c9b6acebe3866da72e08aedb68eaf27106cc716f9a91973c3b25704d7b01f88a5278ccc623a8f2621ea5ce35e4593268a4f505dc0ee16489e205d84f1467c08e0158cd223bacc607b919d033c2f2033487f2eaa341019c06621f68af090a8ad109c092346848e1096923090a921b67cc6a45b5d7f3469d7db66d03a191502332b9021594c9722b89651b65d35648359531afa7095ead7aa0ea9951a54c2d6a54665b99683b94bad2eaa146d934a68c169686d8f94b8b75b62c8ba29389f5b37ecdea556d8740da585b60e4264b966d73ed902e9b55a8f6b19ac21ba9a8db5fcf223cd9bb5b5edace4389af1962d0ba9626587a0c8eb24c692d68c6a586a6852eb4ba92d697f6d778eba495b5cc19291fa77608a656b1e4a569b5bd002a7b6d6b00b8151b59d03e8a06d630a3a351b57cc4a3066d5b2ed9ef9b55d0028066d5334d8dd5b53cfda3fea335b52c7f249b6d4721d9fcdb50c7de2166d3f2eba499b3ccc2628eacf1b4ec2ca8a865f33138e7e97c687f268a7b5a08ca0a1e753c333c93c1868cd06a084c7f0cb90ce20687a513ad1ea481a1a231f84e975fc422a1f8d7d700dc0275f5d7b40b9129700dc0223c9d799bec7f23ac902e9be6b171159a92ac56d373398e81b4cc82a06d914e3038c1628b8b6e0dc6d2f1d4902eb4acfc2ab763c330d8fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf81fe1068552b3886a60c4873e12a8bde68c8ae20bf96092f7c06203a897237b812246891b2481918e94785ee38e473f0468be621c8c02274806203a9b426869af625c86bb2b89179106c11a2f9887230089d22b183fe5ab807a12a9a1a93e9b41033c0b66ae806203a8cf213083e203381fe1069b426a58972b74a1ce048441b6ae8cf202d84c20f880ce2b18b5a2cf841a09a8ae20bfa669106daba33c84c20f880ce1198cda3ea80622178c062b38aca2f986ba34b8cba379841a6ab9a0e889911689a9a99106c1fe0248562a13920e4609196106873603240cf0468be621c8c022748cda2b199be663897237badd2629921a2b8918e6608e3e88990e266a40b76ae8cda21780ea2b18b5a2cf9abe02d846613083e203386ba09a8ae20c482fa58846bb13084666ae80ea1cf86ba68d99821e39a0d1cfc4c21199aba03a990e37c986a486873e660998e1ab9de63e0999d1cfc0ea1e382a72129a99033d9a26d1878e6a540b76af9aba336806221780ea1928cf20f08ace2b28ac62b480b61cf99a26869b4607f807a1ab8df261a83fe6bd920e3e0924a465933e1888d12004aa3e37588e603382a51cfdaba6af80b61cf8bde1aba6ab2129a1d2f7dabe6ae80b61cfa3ad258c9622f7473f1ae853a686998212a96ad02dcfaa018885e03a8ac62d68b3e09a8ae20c4873e1a9853a58896ae0be83c26689af66d180b6090acd261a473f2cf8b5a09a831203a8ac61b4a6aa0d288365b195de1cf99a26d181fe61aa1ceb1f473f2b184aa66b847a1cf998e1c197699aacb3e2d683122b19b2266aa23612a9609643cc0a301a8f668d586b15ba8a95d8d7620ea990d45eccda2b1986a88a929e45e92066b19b42177a51d586c2fe1ba96199a4cf16aa2666f257a5dd99ac31258866330bfabd597ac2f6af565c33028c06a3d65af2d68b3e0c565972b18b522cf892e24c89a29776593239a1c5961cd1ab1d65733d9a735928c57ab0f5abf34ba4a16aedaba6af64fb2b8897262964a32b38aca339a66d903cdf63c15abb2159ab98efc06ea2d60f7444a0f58ebcc0630287a989ad0e25c159af68882fe66b623768782fe66a621b68482fe66561d32cfaa813aec9523ae615b0fe86cd2b9cb822b95f1b7c6a15983dccf6b18585b1d69859800cc923258f01782c96e6e55d9b2cd8766762537f2e0a3bd284cc662d48a123064b374df9d9a2cd9d8e1a19e097a6e0f68009e9984dc2d61c860f7b43ad11766d37e2cd867619f9d9980ec0520f3a91603560234638e3d1e3cdf2163878d7c6d04640f882d7b3cdf216380ea1e3e8ba87484f11e2c78e1e25de345b916a423911575bd04e89a55fb09582a5546d5fa54695e20ed950d733c32e99a54b33edaab5514d4b20ea945155dca9e2a89575731c0f20898a0a0289de1711ccbe345934295c8d8170fc05e9c642b731382b5706c04ea3c5487171948550ec21650e559f310ae05432d0cab6a4d8b3098d89532cce2532550b149a235540c672a4854fb089a87d53dc94e7b340673368065533d0d25334e1714fa7e1044c11238553d731193d50f4cc460f454f3a5da13553be622afe54eb312a5c10adc2b696454e72e1a4f9537c75eae954db28fa6dd535cb9a75b54d3051ac31533d04eb104e5b3128e59532c06a22054c78ebad89530cf4e9fea95552eceea38654b7845aac652bc4461c954ab434a5e9529cbb645c548b170a87503bc56a03ba51d521d146a0854831dd8e0951fc47e11eadad51bcc4698c4f0b51b947e3c284ae12a9c4551fd46e70f9ee612c9f1951bd46e51f847e1209c8d51fd46e716848e7e4546f11e848a1219c6d408cc96408546b28e959d517e03a7848656827545b0bd9dfd515dc967068656720544f7329cce1969cc5511ccd6a1a543b08481fa74554330cea21950ac4ae35f542723988e1508d82e6108fb660f541bae8a92e56e83b25a653ff326a4a14adc7f296551cf3bead312f3c2b20118b7b0b4939500ac02a0d3837ea7f4037026a8dd00ac036a5191ce4ad82ce00d8c6e00a906251a886e2b2950640ba2f2601a42a531aae252c87de1ce8b7a2ea8bb232c8eb253e94da4fca6d64b7950297f8bcd473e4224ad403700d92b527dcc4a53d403700d802a41889f64594cb33ac87f244a49f721b8acaa6689f600dadf2517802a40b946ab528b4e0eaa9ce51449f700d802a31b90620eaa2f2ab882ceb7b40370cb802a418886632c886a00f803620690ce9a48c1e4ffa2f2908a3a20da8b4e2dc815e8d7a3c645c8e9a3daa11e0708f6224889f6a61851a90387ae1f686a61339c3a513839a50649f700a8b9227d94d2473541f206832e96ba3c54ffc86e2b2a99a517881a9d8946a00a8b92a99931a4b58a3a057a7323a6935f4d7a35d27dd46a534a73227d88ba533535f2dca3a14c0cc223f0a6d14add4460ea949549bc7f28f0511f3ed902eb7f935d32dc7be8bf4c9f3a79129010cc361eeadf900ac02a010a0212f3e99a5394043520802a51e839a) (ReplayFast.packedGroup 6 0x1b9da2a6af9a2e3cf8ac62d48b3e1b985460f8a5de6869a2624884ae23a98651b9cf5a62a44e368a9a1e0468be61378c021549a32273896e0d096ed02dc3c203a84de0468c022f9805a138855227380b60d29b5a6d8820e37b896e3ce812262a91b23d8918e6d78cbe38e40b72f9811a30084e227384de15496ee02d9b5a25b9b6102dc11a2f984de138855230089ce5bb800a1928ac61b98c7a1aca5de3219ba26eb80b66e34c8725a9e0931ec05a03a8c7a083896eb1f9a7a46a91da66f84960f34c7b6e99a6a70f81fe66d46e70468be613784e21548c0227396ee00286e631e8c836d0896e6cd4c7b3558bdf12b84da5ab46e735596ee2b196f62d48b562cf86b2977909a24889625c096ea41a88766e744e300283c203a864a2d58b3e6af84e26d69ba20d286e61ac9b364269bae12b906a5c083e25b446e7016801b69a801aaf844e300283c26af811a1378ac608384e20d29b5e3cf86e61518f5a0c396291b9dabe6d78df62b38aca33f86e632e9b22330906a3448d4612b8d7e6a6930e158a979138c20e6af8df601680ea1928ace2b2811e46a91da4d584e26d78f3eaf89a5e33f86e632e9b22330906a3449429138c11a138878e3cf8f5a5bf478f6af878d138dabe37d84de2b38aca15183e20fe8cba35184e21e3c84a6ce44e33cf84e212084ef12b9a95138cf5a5b34247273a919002c00a68582462149afd091c05a03a84de0919a4e006864a0059af5091cac62d58b3e1af9af66c684e26c182462b8909a6c384ae41a98820f898bd138c05a2b1a5de871895e23984e204891aa465999e12a80db0bf80d9138c1fe66743c300280ea13884ee1a99b160f09a1513bc4ee03a878e6d19a9661a920e460a4a2668478f13b884a03a9a9a6d99b2211e878e66a4abf2129b45258db4a2b89b31138c0ea1389a0a69f83c301683c1138c4ee192805e13891d200589620f344e303a920661a9ab215884e113bc00a03a864a21484ee6879a1668d9a1a1a9986a2f79a0913bc00a2148abe03a864a13b86e632086aa6f19b4a31e9a85320c0ea6d99b226978c7b61a8bdf4ab80151b9c6b21a99b6913bc00a2148abe1378ace2b28ac61b984ee1a99b5e34e84c233c80b6a528cba6d5a5de395a1b113bc00a21486e601680ea19283c203a8ace2b29b4669f9bb60058d3a474920613b8de637b8cba3399bbd1b9c05a2af80ea1928bde1a98c7a6d186e669f4c7b330986a48391da4d583de2b69a552f7ccc26d99b2261aad962b64abf03a84de1929b166bf986a48391da4d59af60059a4e1af9b1a2f79b0e3458cc22af4bdf1af9b1a34e84c233c80b6a529b0614ea1b12b6cd162afc4ae41aa22d002c4de3028c06182800a1ec87a9258c46a6a5473f337801a0f746e7005801b00691e11aecace2b2a671188c47a1ba841f349841d0f6cdf261a8f2a345921a4c48eb50f0c3c261a40d73d691464429161002c00a68680ea01680d6090805a03a864a1888c8613b83c30069215002c0ea192800a0f091a20f6805a50c43db19280ea00283c247480162b38aca6879a0a1af83da4939212b2f84ee1389a32379856233f9a0e186cd4632e43db68e8f8219280ea0f091d20059a0a2d58b3e88e861a1b99a0e1b89a22847acc616f99e213083e215a909a1ce98950f0d20649084ee138a6ce321856218686221b88242678a11e683400b00280ea1929a366d982420f09a7e00591d2481924213b8c8618843c301680ea1af9bc654080d7494801b46b9431005c05e12483cd004da9a6ad86be68f400b03a986a483924a476921a37c84de192801a687800a68b84ae3459ae668286be68e8cc23e08015002d196492860a1928ac60929a3a1b580b63e09a26186862287187321cd800a00488e60359981092cace2b186b9006c0ea61a920e4d5924a476860a0f0864a2b38ac60168242540861618886e21ba87321ce8c7a3228c820f6801a022a22e0929a7269786d61aeccea441a8ed092c24a6d786be6ee424b09284c20f883ee6a699526ad424b5aba89a0fd9a9ab719ab5091ccf23028c0602d824613083e2092a226a3d424b6b18ac62d58b5a2cf83121cf9a1288686a62b89a8e1c89641091c0b66ae8cf21ae82460ff807a2cf8b5a0c48ac66b19a12886a1ad091dabe336806221780ea1928cf20f08ace2b28abe14e9ace65f9aee37c873e1ab9ac23e084ee483924a4a9939e4cf86223448d223478246092aa3e3748dd641888e63f38fd221e90e64378ada258473f6b19ace2b18b5a2cf8312684a21a2b8834a57746bb02d811a2f9887230089d22b18b5a2cf86ba0c49a126b19aea88696511aec0b6b3d8cf22d68b3e0ff807a0c480ce684841b0468be621c8c022748ac62b8962262982fe25c9b41033c11a2f9887230089d22b199be93e998102dc8720468cf23008ac62f980b627480ce10699be25c86ba0ff98a601e8ae266046bb66f89720468be621c8c0227480626ae80ea154ace21a999821ae999d106c11a6ae8cda2b18b5a)) (q (ReplayFast.packedGroup 6 0x23811a186801215d84ee6aa4013023861a6ab841a0f29a0e01680166ac9aa233489720a9936a4dc92a646ba22a004834a081812d186c41a0239a0e11980160029aba2b18b522d5852615ca1b23549aa23db950a1f391026a6a90e6ad441b0239a3e1249a950a9cf2237a897238e40db3348e39035cace2b280d5023c08e036998612a9a55036c49212599a1033d6e65c2880259e408f023800a6ae82a615c846618680da66a99c2147a1b203399b1036c08e186800a6ae82a615c80da1198b5a2cf84aa6c8851e86c9b4a0c4841a6cc461b1af99aa12a9b21023c00a6ae82a6036808e21299a116cdbb24389bb9023c57211984aa12c85b20d2805a04686b26bd9b3a0f18242b32857667b808e6cc45b316c9b49023c0e6023a25e217a19916ccbe630187b2445811a3008ac66ce85762749b326d08962438897265145773008ac62f9a5de871891627345732b38aca3808cfe32e42a734e82a612a84b26ce43c32b89b910a9cd3a66e84ae66840db66084aa68640d7380a329005c0d60059a19035c0160029aba035a85a1f288526c840d70a987b20d280d615c80da046857615683c115ddabe1b786ba3519a3e1269aa915cc0da138801619299ee89791aa4769ae669540d700580da138800a6ae8e0e035846a19283ce47891ae47491b615c99ed035c11a679a25e46a91820359a72120a585035c7b23018be66af80d6156911669ea26a6a1457303981de15d8096897837e05c42a70a980161f29b210a9c0160029aba15c9b226a587720a9457303680160029aba1029b221dc856702d824a1b540d3034a5926d540db0029aba38380da005864a6869b3a1599b2a15c9b2214787721afa85a0a99af66d299ee6a582421bc848296192461874573005856620d9b29159c00a6ae8e0e03680166ce9a1a2b38aca2d68b3e1da9b220d285660fe8cba3519a9612099a20c4a5e9159c76a16c8e0e2b38acaa1696de67b877e15d86d26a58d0618640db2b38aca34b8cf232e4017005800a6ae80da14787721afa85a0a98b562d687220029aba1da883e6a799f66889b8a6c083be0398096016a23a1ba8242494949a46242a72d58b5a15940db005800a6ae8e0e2b38aca0368d4632e83f2341a3929f740db005800a6ae8e0e2b38aca0a98cba0fc83fa33c80da5ab42a70a98d2e0368d12005800a6ae8e0e15ca85a5aba6aa016884a67c86aa03981deb1d8f5a47ba9b6469a27915cc0da0029aba0f884f615c833a9aa45732cf8b5a0c48b565ac95be15c99ae1df87225ad86ea68582fe66746ab67c9b5e1aa9b61036c47a12b9aa9005c00a6ae8e0e04680da1b986de15680d61ae8d1235184ca70e86ca0029aba19286261df873e0059a5e6829a3e698834a1bb96b51cfd1d247a82a61cf884a6d4473f15c9ec11b9c7ca03646ab0778f36a0346a768c897268940db0029aba3838b562d683c21dc86d60368567275876a1c743c30029aba38386ca1b7862627580db02d80d72b38aca9a0400b215800902dc4ca70e96ad006c4ae0c3a879002c01a00283c213780d668680b601680d902dc5660469b22695834a02d8ace2b283e20fe855237d8f5e6af8cba5b39b3a35184826a540db00280d61599a1a00683c2137811a2b38aca3c580da15183fa1548df66af9b2232e9b3a20d834a3519b2a6a5948612099ee89784ea46845671a99a55036cf1600280d6686801a0f08ac66c89a5620d834a1ac9b2a5bd948625899ee977a1c60778aa254a40d700683c203580da6868f1601780ea1929b2220d834a6ca948667b81de8979c3e46a9b42476abe21e340db017800a03a864a03640d7017800a03a864a03580db1aa9a1a1cf9b49035c3ca00683c2137811a1518f6a5bf9b220d29a1902dcf6a5bf401b00283c2137811a1928c022f980b61a9801a273854e13880d61b980da3209b361599b411b9cbe60468c022739a7a69a896e159cf3a3d898a9036c0ea005849247491e248191ae46686e60368f3a94785661d99b75036c0ea68c9ba6083812229880da66f46e75ab8be60468c0227380ea2b18b5ab309a326e9820e3d881220478c8658aa156ab640d70359bb269c9b3a6e88dee25b8f3a124a861035c4de046854e2f780d5138c05e0169a09035cc8285d9b426958dee126a861006c00a02d86aa1a983c203a864a2d58b3e6af909a035805a138801a6e844e36af80ea2b18b522cf820e1389a726ce801647891ae048895e25a8c7a6e444e3138849a12b9a55138cf3e08384e2695abe2475923618185661d99b29138c4e220f86e641a8c8ab1e87666984c8b3cf820e03a8ac647891e647591ae4c392360488c7635f8606257896a2398d1a15aab4a67e9b6eaf99aa11b9c7666e244e33328cc26a140d7686883e0359a2102dc3c203a811a3008ace2b28be602d9a2a08384e237d9abe68b8f3e1b9895e2718cfa32e8d123519a0e1588482181a85648e8002a2446e70f080b61389abe68a84de0468ac62d48b3e1b9896a6898c7b24cab49) (ReplayFast.packedGroup 6 0x4428e0247592360058ace2b280e214685da10c80cd038c0e2143826e09f81de048895e3a38f16181857e1619b8109fcb5a302837268199f6160837e5fe426f89796de681858267d4247006800a6ae88421df86c9036d11295240d315e841d023c08e1f2801a034408f006808e034c852697408f004801a005808e682800a6ae833a03440d71618605034d6ae69f8c062d5876a4539a625c285821fa96de99e96e5023c01a682833a006808e0059a7e69e8f220349a0a13880d669599860c382fe57940d769f8dea3c8824a3de9a8669a8cce083896e86e812d034da7a682811a3008be61569a5e0d296fe3de824669a408f006801669f9a0a004800a6ae8e020358d3a68f857a0349a5e0d2808e03684f65ac40db6829a7e38080d602380d234e8ace2b2acee2b1a99e44086dd023cce62b196ae02396f63658e865bf91023cb9a8669a8ae22679a65034c0d63398e0214b96ae365910a3a140cfb7786d5006c26e0f8801a03680d200480160029aba2d48b562149b6603385723548432a1b827e67c830e88d8586585426f005801203480da006800a6ae96ae1498852033cac66d89b666d7ad7e37a8d1632f8d7e4d493160a98e3a99b9b55006c0ce03680120029aba5ab85260069b62090c84a6d0401b00480ce5ab83fa0029aba149906203680d22b38ac609b90120069a2e68e906a686401b4188ac62b39012090834a5b196d63ed85b20069b4909bc016034ad7e0029aba00480ce5ab85262f980da3018ac643691163ea86b209b9a1a6d19b226ce9af60d283c65b196ce5128f7e4cd8a325b28f86308a6d109bcbe630180da0029aba00480ce5ab852644586b24368016034ad7e0468c022b1826e2129a1e6d79afe4199c464d0906e0f188e64daa1c64a989d26d5933a21789722b788ea4cd98723e2915661b97aa20f93e109bc84a6d940cf03680160338abe6d940cf0dd80da03383e20fb80d200480160029aba3018aca2b48b562d68be60fc970644586b21c8843601181060f2826e3c8aa0d09bc84a09b43f30dd80da0fc90622b38ac643690128e443770f880d20029aba0dda23e135426f0468c022b18be609b99aa977a1c607f9576273437703680ce00480160dd83cb6869b466689b2267b9b42016834a3c881fe161a25e88186050ddcb5a2cf83120f89062302811a2d683621d1822a0dd427f6869b466c899ee0d285865b740cf0f883f241880d2005800a6ae8ace2b18b522d58572354a5a6a1b80ce4409011033cc0a03680d2005800a6ae8c062d58b5a1b4877e4538372090884a6869b2a0d280cd090db5e6c8906a6da40db03480160029aba3028b522d58b5a2cf851e1af80da090827e15c8d52a1b83121da83c909fc27e6ec43cb0dc9419090cb3e03486be2d5909a0048b5a0908312b2a96110f0da326f08ae26e5424303686be0029aba1dc851e0348012005864a0f09bb268c9bbe6c49bc26d082423e08cc22b6934e4d691ea490919a18789361b89aae88f9a0266f82fe70643c30fc8b3e03486be2d5909a0029aba14780160468c0a2d48b5a3808572354a86e0c487ce1da950a3a483729a88206547427f6f0906a6d040db034800a6ae851e005811a3008ac62f98e1e036a5de87189ceb5f820655d40db3878b3e03486be2d5909a0029aba1dc851e00480160468c022f989d2036827e25c86ba6e69b926c19b9e6cc8dea3458cbe0f18f8241a94a2954427f2cf8b564268ac662998ae258827e6f19bba6e78f22345a57a23c99c109fd06a0f040db0468be630089d22cf8b564269a2e1a99a3a686906a62b40d300480160029aba046864a3008b5a2f98b3e034857627483ca14787721af831209f96ae13084ee68d998268986a63c88dea10680d913bcb562d6872213b99b26c19b325869aa113bcac625c98a65878ae225882fe670427f2cf8b5a0c4811a15d8ac668c99be6e59b126f09b420168ae20bf827e58291c6130a8ae6ab43cb04680d215d801200584ee18883ca1a9834a1aa86ba66f830e98c9b411aec9723c89b991aad6ce0f896fd0f2c01600480d20f28623046857609b461b15e86210f2c11a2f980d2300857627480120d083c913bc11a2f980d230085762748012005826e13b998266c99be0d289720f244ef3c5811a034857613b8c861868f7a6e3461b046857632189723de9ba513bc11a2f980d23008576274801200583ca0d29a3668c841a6898cd20a9441b01381fe4d8937246391ea46b923e92881221819a0e039855e1308d3a88299e10f2d6be0f896ed09bdb6266a9a1e6d99b5607f804e33489720a9936a4dc92a646591ae4ce812204b800e09b80c9034c0120029aba15c85260348d965ab40d30029abaa02895e542857234e80120058ac644291020f29a9a66a9a1e6d99b6a07f804e928809247b91f64a8919a88a80d10f2c00a6ae852638080122b38aca2b196ae36e830e87183ca9aa9a190f2cac60d296f6af582fa258408f3398f6e3a24013004847e11e99a1004c41a))) (q (q (ReplayFast.packedGroup 6 0xa6b909a8cd8db2608add66098e5e0c583060b4a3e955bc33a45485fa94f903e2b590ce205aafe3be802a0ea837e006885621197f655b98123f2a07e42398ab13584da10b85aaa7987ae1e6a24a0f987d955bcbb640faafe3be802a3b98e3a8cca9ae426a33643d956e339a88a5ab433b0ce9519627ccae3c1433b0ea8339285c01e0f9a6a50ced41a40f8c6a2b590ce20691528d7a4ae0ce832e844836a2d68a150cec39a627964658c87e259985ee206942e91f814262a833a74358ab0e6881a0cb836a065a1122d3989e59196321f8915259b87be62b98aa90f58af2b582aa58e872a77a58ab40fa35e20687ca1b58c7e780a17ab298d2e42658a7065a27d628cd723d3589f20982e68444a173148a15625cea6a6858831ed87be64158738cc94aaa048cb961bc5ee29a8f4d619ca6a3d2585b38c8f4560fcefaabf4e431f3a58aace8e4284c41af99481ae01158373b58a9a065a77d602ce6e3df57ff0ea99615fec3aa0df982e512a42245b579f103a44a31856c740bac5d5a0c18602c566b1f490ce205a13a0cc8e2d586c4f627787ca586566342d9171594c7d2547564b206a761512d44a0e6965d253c94e386551f547a131590c2ca9f4563fae2823958ac3e253b5623007ad69587cc0e30487a1586c3e299dac05585c15ea8854c73ac816a53156133c99fad582c3b257756072fb8c0e271416f05b9025397c136252833605faa01391ce4639755ff052aa4155dc7d231e556b39b956aa6181461daab9544bd12e2cc8bd627e556f33c8d0642643ff0ff9b26a5b556ba61a202534552b38eac0eaf28e7a395a245547e19e152550b40f914d532c13690e54a32dc8b4e3709099526cb6e0db54872688559512c39e0ea95dd50cd79e0ea99413f7c81a433832e2db8b6a2d4ace60db43ff4118bb60b590c218987ce3fd915e1c886d21b3909a34e829233ca3e63f783fe39485064458bf2a4f542b16ea209284c0a62d48c1a28498354f8e65a5324ecf3b3a5194dcc072b2247fb1fe93714e7c74e1ca96054d9da9289393654dfc56215a9d451fec7fa1d3874a5844a270658a9a2899366304ac094dcc7fa616963d4d6cbf21ea535740ca2d54d0d14a4a8cf8e417525b0248d1a9cf52537d88586752524b43087a9491cbea2fc8115287c86a21b8a1e00a523722e9821484d7225a6816e5ec51f730c937d05dcdf205d4edf3b7802aa5351c739aa79546dcd0610084c29c0a75286793c675b8721469d1b64699db546deaaa469d1a619e86567da51a776e864e76c519b2b1ad5d462caaa627517b1c487063e99ac9458c02e2f3511300c801e0ac50e7067a165437c06e01c9d893f5cbaa3f5506f2a5989d41ad06a0bd82fa713506b702830276a50672e48c55404c942a0d4fd7312a4ea545ade13d5cf5676a9f5a19c9f413d5cf5676b86567d24f571a2865a769458b37d8f561624fd341187253f3cfce3f49db619a9f653f4c6821949db13f3de6aa109d813e2c0229f54f871969a4d3a4ec663064e8f08681ea72f4e8b324a5613a1ccf23744e3b3bc9052abf4dcf8548ddd2b7cade1c54d238dfab4e1898adf3518add347d0560b98726330ed92522836d322cca68904c8755a956238c956d320c79a9c887a531ed0c22f7cc4e9a34b8b2e4a62d2b7c4561169056ae74adb43087ce38b4acb3118ba68d04abf2a88e7e27249d7275849e12a9e79275df921259ea9258cc4698e49372eca4c108bc1422a3819608b487b1faac691b9d0ce1eb43a70e983ae1b9483f0269699200c2aa57e86cd1a9c6a6781880120dd66a0e697d9200c75a1cc96491e3c3aa0ed95291d1ce72274473f1cf87467df86527a147471a1865a799473f7e79e6a19b9f651bcc74a1bbc5de21646eb2d58e0a8dc46e70e983b20e295591b5c81a73346bf1acaa551aeccd201888791aac10607046a71a99e0658446a71cd9e06618462333284a6842461f5788a6a579461757995c63a995d916cd7a20ec95d5160cc6a319879d15fcfd63e9457331389cd159ccee85f8b76373851b2e988ad13bcc468ff44e32e98b75107cc4692d441b598a6f22df8b8a59a43f316982290f3c27649643cb05189cd0f1c02295943770b3a55a92c42a70e396a509fccee33aa34109bc38257f424b0e59681091c3aa0df9811038d6820ea9811036c37e0ea983d034c27257840cf880a341023c07ab22401b0ea837e6104017201a30d004c81206a400b091800a6ae876a00580ce091864a004801a138808e0f391e64c391d2490800a6ae87721f280d22d58c06453864a3028b5a1b58566092a23e0dc80da62897fe1fa9809036db7e6889b826de9b026ca8cd6345a22e1ce8615034cb562d6871d033c246192801200684e202383ce475923647491ea005800a6ae8c062d58b3e380910a14b96ae1da914e1dc80ce041a86e146855e0349162036a8123a140d33c58f76181820e6dd9baa6a99b0a1bc80d1033c00a6ae824614b877200684e2192801202383ce47891ae1da96ae) (ReplayFast.packedGroup 6 0x39c995e65c8eb232c93ea4fc93fa36192de4a586f262298c21f4993621c8af22ba8faa2c88c7a52889f964de716a61993697f994d638c3aa00598e2036801620499bb90a8835668c3e267bab3a36584d9632d8ca1b358b3141850232e8046416a8c553fd00a85654a324f994d3ffce9a28943ff0ea80160e895aa03688360b3a2ea53f89de0cb8247956801bafc8045005c0163ff99ba0ff82460df801945ece6ab1b401b006a4d645e401b457801945ec3aa604922a1f040173ff82460ff99ba0df80151b0c18a9dca9fa0fda8e5005d15e6c98bb630e94a241182d60058626a5b87221b095a245e8faa0ea801a8c9a15260887be09a8b8252d517b0b5904618987228c380162ed8c0618990464268da63638f623db917aa52876a14198b1661ceb260a54a345789de2ed8c3a0ea801aa37922a52598161ef8cb6a018faa4fa93fa8bd929643c8e1e52897f61cc885a177a42e60387ca668a741528d4a20c65873297a4193ffc37e0ce83fe68c46c30b5904618987222778bb6370998610d843a8a8909a892804661c86c23ff851685b5a330ea984568ad04240eaa3d66ec3fe50658d31f299b955ec7f21fd980d48ac7ea1fd9815488c7f21fa98d144bc7f21fa95791a7d8e663d98ce68a90363ac869e48a922248991928dd93f244b870168ad8f66338eb21a7859d689cbe630089d1688d03632c5a0717d85ea61443ffb56824645783fd4bad8ce63d8eb24ba5a03449a84a66dce9a28996590ffc3fe0e683aa62ae2f25914bd30ea96710ffc3fe0ce839a0ea967259b804258e43ff091833a8c48eea0e683aa58c9672591966e1fc87bea0193fa4a58bd221683fe4954bd30ea839a177960e0ffe43e37083e2136434313d87ca0fd8549091c2460ff8341184c196b1443ffb5686a10d0d666091c33a2f483420ff824668083aa0df98121ed861239cc7f217b8e71091c3fe09183aa62a4e73898872a91a43ffb568bd10d0c3aa2f48bb609199b60ce837e0d0ad5a0ff4e4f411acfd0ffd80e6c98bb60ff882e605a2624fa8d8639c830609a8e4d39cd81660387f25fd87326caaabea004e4f5258ff62ed8e4e34a98268a09a05393d9f63fd8c4e97b8e728468e4e8dc8d9e4264bd35068bd2091833a0e683aa8bc967258c963a591962e4c285ee89887b691a4bd309199b60ce839a0ea96720e683aa58c8ea217b87f22b583d6591a2624fb93f28dd9226688884e90f8bd2583840e498859e0ae815e9485a230e683aa58c964689893fa4a587f22b5adf6583a43e2f4cff60f88bd29fca6a567ccd4285c424709199f260186a30ea86a167cc246599c39a0ea96653bae4ae54643437be9845091d9c23ba87b660182466708eea6018bb627783aa0dfa8de21388520d0a42e52599a27414eeb670a4d667098063baa8de0ce8ad60ea837e6049816611827640d87ea1ca99f25fdadf64a092868c68d86327912a60a8e9a066a6daac29826681e85260859f352583060c68f8a0b482ca011a7d201e822a131819a16ea11e60a8e9e81e4eeb6709806a3799b667d8ff667089de1f3833a6019a020ea837e525981668199f20668bb6afc831a34a8b6e0b4909a01190f63baa145681c7ea40d949660a8c9e4fe9296b7d97f6afc831a34aa5169dc82d28a0823a5328aad680c3aaa4c59f7430903a18d857d67cd8165fd85fa1cc9f8167bc7d6a5759e7313a349670d51a92b941966fd046a5459bb0f8a962632d8ca1b240170b58015568cb7635395a106ac13a052a52e06a59b70ce916966be2d21bc59a3b6ca9f91f0c7be30e8fcaaec87c1667e2f2506562f1fc87ea58b54b79218aed227cc4e846889e270462b3f29975110e58a42d82d64158822ac98efa8b3872652da182110862965fce7aa20433b0ce997e036598f3f9a9ad173ec26173597f908997d661c2920c4416f292816d65fc33a20d59634158826a59590720a91ce0d9802a43951cf20a91ce06d9905654d10a45c59474158826598590f643a35d598d6624535943753a3627cf590f20699072dc836d62fc81a0cb87ad20dc3aa20d58af26289aa306589f1529372154588300c82ca993562b152aaf6154556f858a709278cd1627852eb63d98ee4ba98f14c2d63a1ca96450ced15a0ce525758387325914ee79bb98e938acca662744173be802a8cd433b105833a388e422a3744170ea84160cea4221a8c37e60e44170ea8ee60ce915262b956e105469fab398e5105d88230ea4220df801a604980e523827610586139359815105cfca1f8872a2168f0e4a0928638c8e2a388925e4958d861a786a22bbada62bc861201aa44a105930955bd1520cead5a55b833a3b998ae0dfa4223a598162eda42e1f2962a7e087325fd58af3b9833a17bad5a62ac37e603556f1ef80193b9c3aa55b833a935837e94f9816454801a40f8c6a2b590ce205aafe38e8ee660482761ca8fca5258bb66b19f9e76d908e62a97f6b24a1a270e4ee794f903eabf8efa60a8ee63a68e3a5258bb6277a332)) (q (ReplayFast.packedGroup 6 0x58ca76218284de17b87e205786fe1669226499565f4ab8f1608d9171161c58697f52af0ea951a506966650b9672206a47e4d7813e3da823d327c7ea32744f34ab84f1596c75e177a46a94a5657318a186b7d56271ce9625593c7de90a562791eab2157dcd86634559f203a2cd09dcc3a09dad2955acd6e17e962553fc5eeb1787f291a54f79b287a553cd2de92554a3349ad09287ca1e9e050d7435ab8d3f7cc6a3f7534334f9341347c826347474731387452afc1462af511f447801551bcb869b5535b123a7a9188d0ce62f405301486211aec9721ae530b434999115fd03a15f52cb1acaa79495cbaa51b459301d85913b2ca9253d423741882353afceca3af8ed600a8cb948dcc92b455163203accd3fecba253c4867219a7c93b7cb668e04ecf319aa9d161c5861014ec38998931390c0feaf14cb74b38b1d2bcc2d22dd48930b3a3e1223e022479401394b80110deceb20de8cb118cc63294148370a2a6e10b1ca1a0db40db189a48d005c3aa08d80da0b1801608d89f665947c3319905a84f46ef2a494f62238cb91bae7769ec854d101c93e528436b1f3862653f8a9a96298b2a98a93e9e08ece2fc8ec2390429f0a68baa0a742c708d88350a7c3120f8abf508dc29e0df83aa0058236b56982e0ea837e924981245698462ed915e61082c6603836a98898150dac7b62ed8cb60da8faa5fd8dc234a90990b1c3aa0df94964579842a3782c660590463fe93590b1c3aa0dfa492604915a61187ea1ca86e2a3783a24368c42a018cb64fa93ee4fc927e8bda3764b7959e387840690ba9e2934982a525a4923ea86eaa0584f61b898122b18bb69dca2c660886ee10286f6b1c860a19b82c622498ea1f0a299224cbe22fe8bfe8d087ae21ca20255aacc615399ea69198266a0811a05da1491f0e49260a9496a05a7728b198221bb8ac62ed9162aba46ef13d85ca174956a3a6a5fe60946eb2ed8b720b282d2a7eab6a8808b1a1a8c2963fe8401101cede2dc83190dac7e20da42370a783aa0e6801659799c2101839a0ea941a62a83aa0e6941a58c915a59c8c421ef90a21fc951a68093ea8bda2ca3ea959e38793fa4a58ba650b86e240d86a21bb8dc23df8e9a90f823659586ea596893e638964e8b1a79205788b6aff46eb065823908dc32e2e98ac631b93d6311a34e8d58aca0518af21ba807e08da52e92946ef49586ee58346a32a98aaa2a6965659395f65964407457966d0a7c0160a7436b66ba8050a7c37e0ea829e0daa4d60df89f60ea9816101984692498121a887b639c980e525a8de0c683060b282d20a5a772758a42d101c9f61a883aa0df84065fd85fa9248c6a60498161ca8ac62ed87c2603aabe91747c310183aa0df89f6454984240f8c6a525a8de1a88ac62edaafe2058e3ab2487c290bac5a934a7711f0cefa60a9496b538e9a2ed82961f08b1a609887222492364b2440727d83aa0df9496a37831a0b2a4920c182962f382d24549812605872a1a8840660385ee1f89f8690b9d620609146932982927dc2ce4e5436bb56982d0a7c3aa0e6941a597a2f259983aa0e696460a7967227d836a58e49f750683aa0e687b639c8eea58c436b0a7941a27d91690a7c39a0ea96462e98ac65068c6e546829e495960e92b9632aaf840e1f8881a7c3429f0e683aa5918ba650b951a50696660da963217b87e20a7930a2069f850a7c39a0ea941a546942e2e9836a58c85ee40f9002a049152426ad6659b8d56593829e5958e322988f524e1a9ae8d792d63a68ee297f96590a7c3aa0e6942e506951ab5b829e206a47d0dac19220a836a2fcad7168dc2ea10d872167dc7d213d9629545c7d69198bdd4d6c8060b5871e18ea8169dc99f5144c51267b4edf2e98ac637084da1358ffa426842e10c8fda3b79a3685a8cba144935a0f9aa3ea328f7ea098e1a2aa895662080454d6c7da878935a5455a3700a8a9a28759f71c9871e111863e67d5a33386ab5e2faa33e8d44ffb2e98ffaacf59f73b7a301173c4f617354a328da555495d4a2495546f0a5946d67bc79a9c987a565dcc46ad7997e545440740faafe3be802a38e881631a8ba62b1ad4e8a0a8126208406a7b8b1a2aba5b265da11e08c440700a8ac60a5a77267b98ea131840617259ef0b4822a210a9fa1f659bb3a9abb565ecf4294d938a2f5a36d65de28287284c565cc416abf595f16a8f1132dcc4232d594f2e99002b5840130cb801164de36a105591385aa545619e3fe435a16a8dca13d27dc9f61f390020cb8ac631b90c26198c4aa0ea22284c58e33ac837aa1258c33ac8b26b52588b2b1ac1e87e586731b8c4a0cb8ac68dea83a01f8ff22e999f697ba65687dac1e8dc8cba617cd9a42655ab0a2826555bca2200a54a31cd875a6174c7b38c98652bcc14605e894a140a14d1f0c89ab538ac90ffc02a9dc433b9e4a716371956d005c3aa00580da00583fe640833a65e98e21fc87c265d87b609d855e30e83a220d99ba8bc95aa0b3a8e264486120579036) (ReplayFast.packedGroup 6 0x1d790b6a89983a35b85faac98ef2056427f006831e0b5827e8f4981109fc01a603915660e85ee005831e41582d61d4827e60b83ce911860a4bf871e4a5ad4109feb7a0c740870df829e0e8801a0c79846556808609f8292525858758698010a4c01a5fd80160c7829e09f98460e8955a02198161ce949608d881638e91561f58d6e0a445135258e1e8468f526098a6228f9822a6f98290a4c7ce277a0623748dde8ab8cf2b3586de0a48ad909fc29e00698460e8955a021827e6048016605873a40c90b6525831e2058e3a09d982e2ea8c4a144ade28d4807e600ae0213d87d259aa942aca45134018fe2441851232e427f006981200697f60a798460e8955a0218016605873a40c831e08d8e3a4558a121f58d6e09d982e056cbaa312827e7e44087005801a605873a021980e1f3815a7e04087006980e021815b17b869d021c01a60585860c7801a604980e1f880161ce903242d8c6a5258276216982e4a0928a2b18c4a4b592ce455983a8e6982216580866098b0e056906e08a961660a4b0f31280869348ac61f49fa27c698de89280468639d61161c01a605980e5fd87e2005873a21692824a2925e4b3979e1a7429f161829e0df831e0068e96611429f0df829d284ce3a20597f62c385fa3b698390a7c01a611829e16182368f1801600698161ce90322dc80160069842310831e08da29a8f8826a60b9422ab7429f1618a120a78e960c7429f1618bd20df801a0c7801608d9842603981631085de40c98025fd83e20a784da60b942235594e609a87ca8644bd30df8586006831e005984260398161f890321ce885a4a292ce9aba49260b45870e885862844b0f1739801161c37e005823643385868fc90a6006831e604981640c82768f1982e2dc9395161c37e161801a0c7801608d9812556984260387523ee8b0e17b983a600a6220c1a6baaeb8baa35e9822609982e4069fc52c3c23645c801a90b801600698126108fba1d494964158c6a0c78236ad4ab4e2c3901a7e74b0f0b58ac62ea88362dd823a28680a6adb458731a801a0c78016429837e525981255698426039816310903209d982e2c385ee177983a60097f6934abae6098b2a60a8586608a74a9e398dea7e45872e6a3aa4ea92d61614b2b2a6823eb0a82392c3d0321f88fba524948e21696264a092862ca8b9a497a2f660887028b0840e609aa1e2f44a13006a9311f5d8461a7d15660e43472eaaabd006c3aa006433b3138e669aca5b6990a60244542471f48e6a84c401b0c7980600641af42b9335006d07a0c7a2f20ce83a20b3832e277801a514957e8ba8245006c33a277832e0b381ae8ba8612956802a00641af0ce89de0e882ce005957250495861ce8346948abf2854a3e206b958aa9d9546566911e9be95ae35a87d6569434700583a2561873a0ce95721f2940e50289de488864a40b82ce1069566103a5220579a4291c87be0d1833e56ba39e5518b86ab78fae3ef8a12b17869e5694a13103902e4fb93f24b3a376489a4528e9859e358924e3aa8c8d1a7d57256b8e6a3c5940e504940a40b82ce75e8cb23aa8eae566933e06b936a0a48e36768433b8bc801640b82ce429833a6338276636433b00590a60cb83a240b82ce0ce949e626957209da2ea956942e62d433b1a783a24998016429832e40b82ce08d8b0e17b833a09da112948815e284a2ea184a55a00a942e65597fa3ac8cb2aeb93f250c92de0de893e27e992e22d8bb29e44a1305787d2430832e44682ce31b95a65518e6a2b18baa3128c1a284a13224e8b763f8a7ce4d08f7e28c8ece5668eb295b8cb10cec32e0b3958252f98fe8ba8612956abae63d942e63c837a0ce98ed2c3c3a2499832e1a78016429911a0b3823642a87b60cf958252fa2ea184a55a50b98fa45babae4ba833b2ec83391a7c3a24998016429902e0b38b0e948815e1a785de615939609d98791a7d2661f4801642992224ab87b656086121a747d71f583e29c18506668877e90a544b10889523ad542fa05a41d4abeb567e0507b41e831d43ae656156507b0e883aa0b3a422948950656c818605e907a277801941ec3aa90883a256c82ce948a2f2061950641e50ab1f49f810f3cc3a0058b861d483cd09fc27e37450a71d4873a639507b00599161ce955e0b3a2ea642827665b8baaa05a3f68b9441b681841a55f4bd34a292ce4a1a2f64a0925e3ee90eeb0690ea41d90aa4298b9a9128cbe346a54d106c5ea17795650f3cfc20f3431f90f82362f4831e3c5911a45b431f0058bd208d83aa546941a599a2f250ba4ae0cb962e0c796324ab90c21f48e6a59793ee4b3a37641ea402106a67e3ea944a0f8a706156813e91f877ea58544b58c9646583840e17792627b982ba690836141ed646005831e40b963a1ed82767e0944a1778c4a583a1323ea907a41da44a355a695597d02e75e8cb266d52af2f4926744682364594bd34ab80162f4965e1f483aa546941a8bc935e8e8831e591a4ae20686d631f8e9a0ae9032))))) (q (q (ReplayFast.packedGroup 5 0x5d9d790a7c01606b801a0c7829e0e8955a8e7982e2e1965660e875e52598021f389de8e7ae021b08e6a471a5de7219f82757a06681684b2467a0623dea05d0a7c0160069496021831e08d9842310a2fea01a8de3ea94224fb93fa806829a4b39296311a5f6b7d982260ea74a462ab72934a9f90a4c01a605808600597f61d781ae40b911a08d981209d982e0a49842056cc4a600815a45b42931ed80163108fba8bf41af0a4801a0a798420cf98121f381ae0c786269f990c29628086525911a2778626988abf2a63aa4e10e833632e8516a4f433f06b831e021801a005902e1d48276ade982d0a7c1ae0c782d6021801a55e801640b8c421efa3c28bb982e3eea3e26044293006808655e980e5fd829261080161d7831e06b902e0a798128e7982e2e1833eab598390cfd8428e7982e2e1875e0b5902ea37833e4fb92ce41f8d7685498210cfd80261089de43082d6603949640b911a32c982aafc83690a7c01a021957a603829261080161d7831e06b82d6525902e1ed82761bc94fe60b92824a2983a2b18baa533a31a4b38cb2535982a60887c21bb429300587be59641af021911a006882e06b827e1f3884106bc08600698160a4827e005873a40b831e60487b609d982e2ea980231290c2605980e6048e7260e90da1ce911a20b957a525949252387d239a8246396a0be7e88faa3f885ea67b955a1418cba365a0ba06b93ee4b3a67e2e69822233a79106be30a06b9d790a4c01a021831e09f82928e7801655e980e60597f660b8b860cf983a177911a20b83a20a795590cfd02e9a7a3ba318429f60398165fd840e7bb9a9269093666619fc90a4c01a5fd8016605873a021911a20b980e55e902e0c7981209da8026cb9b2a0d1982d09fd266021c37e02187b61ef87b20e8801a0c780165259846556984260498028e78e96663982e6058b8630e90321ce915660e827e58683e29a9aa0a136980e10f8d561f885ee845907e7e1854a4eb877e57d427f00598461ef98421ed9812600915660e982e2e1981666387b208d97f617e8c6235b93ba4e4827e38ea45a13da79a144951d09fd7f60058b8661187be61087b6455983a6058c624ee92024eb8d864ea925e35b85fa1ce903230e948e60387e2103833e1bd84be12e8aee2ba8f820158cde0f7a2ba8e940870df8085056ce6a67d8245021c31e021829e0e8801a0058236525984655690b609faa2693b983a5fd8d6e1d7815a60ba3ce6048442600415b93b97f6) (ReplayFast.packedGroup 3 0x56831e00581ae0069496161a8dd005c086446823645b81ae056801a021981209f831e005875240b827660b949660090c23128baa1f491c639a83e6b1b8ede0c5415b06b801a5258016021831e5fd875e05d815a0a4982e447a3ee6104293056817662e831d056c01600697f61d781ae021902e4468236604827660b815a4994177005801a5fd81ae021911a0c7823648a98160a4829e1ec87be6109802a37916eb80982627794961b0a39e60b84f639a91c6b1b83429778132a7e808a074817628c8a9a2aa982a60892ba0c141771d7acae608a5f621d93aa7d39d66820a31a)) (ReplayFast.packedGroup 0 0x21d0321ce907d006c8061f484f68d1a13a18fa11658aa461005c37e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14524141822477),(4,6837815472624772),(5,25180696),(6,2337663275349493766824),(10,105667),(13,41480735),(16,8744173071925),(20,39219120649),(25,22280832846357),(33,25854790905911),(35,16035841395349),(38,38072863),(45,31183686820),(51,4403268670215770277),(52,5354633049683989),(53,5480325431005552655),(54,33065626271),(55,32829983),(56,24200636446),(59,20493046666767),(63,8811378329066123),(68,27702433451),(83,11841933744778),(85,14041767813261),(91,11759356200902175),(103,6837815472627332),(104,14247790450827),(105,7296520127323780),(106,969877892068318862976141),(113,14179607584911),(114,8742248285573317),(118,18803073551),(139,14252488073861),(144,16246144793137),(145,17418840029357),(146,12390737668124),(153,12252776573075),(155,4545198017208400408),(158,4973807084423358980),(163,7507627165947014),(169,8877336112150553),(170,28501422229),(173,8918235369273498),(177,8422835583794838),(193,78484),(195,55390868),(198,65352342),(200,20080730591269),(206,2338025220769046174396),(212,14539888233848351),(213,14592735267477),(216,21381065870),(217,49888915),(219,25543126158),(220,13078081645710),(221,3500398229374706308),(222,4476534776959535),(225,7296999017226894),(233,41496720),(238,39209685029),(240,4403831274281687125),(241,24199113355),(242,4259152931316128401),(244,3844293030950544522),(245,34005150367),(246,2273726899630396938),(252,12048903512716),(255,7260026192600708),(257,22962928652814),(260,16315023723140),(261,17556010027183),(262,11979775328305),(263,8318177033165452),(264,10351220965264902),(265,20217633197577),(275,8600133716494996),(312,4494255868762229910),(313,40024693803),(314,26737658318351),(315,8810758510844570),(316,20149045843466),(326,8776605868591748),(345,595927024403107901471009924),(348,8917891906114700),(349,8319551822711436),(351,17419647444658),(352,32275021486),(354,17486887375534),(356,31327619725),(364,27420301340),(371,4295532332011313832),(388,27824829073),(389,4330715600545134616),(390,10351840919839271),(391,8454705553618968),(392,34272269471),(394,4548362410733382197),(396,24335165587),(424,1178142552732312070861461),(425,17066901975097),(426,7259960828305030),(430,22279759104525),(431,16860340898436),(437,34274895007),(441,17549014684826),(442,4259153482138080389),(445,10911423485731878),(446,31197055017),(450,4006810751191576243),(451,16040145816205),(453,25549431974),(454,195449),(459,4263986234944020),(463,16791486097968),(465,8917410466334860),(482,7826077127376555),(483,45162593),(486,25550742698),(487,17487022103726),(510,17066633539641),(512,4402985264509692548),(525,28636426899),(527,10877170663452),(528,97468),(536,6633563740602405424),(537,27029484170),(542,2292127782259433527),(543,16797136160921),(544,11406619798702596),(547,10317556894713932),(548,28635905689),(549,16592185695949),(551,1196994927582138702857349),(552,15696548434117),(553,14595962014340),(554,15695473642116),(555,15696547383940),(556,31865277069),(559,17413864512145),(561,13237654147853849),(568,15833181032070),(576,5912985871642284561),(586,31193141956),(589,15970754441873),(595,8812479994764970),(596,188199),(598,16108059989642),(600,8318176627595403),(607,1569562788739218667510346),(613,4511953607518925965),(623,207685),(626,16245767637132),(629,15964957594121),(631,47526547),(632,2165640512876349956),(633,4349789523479975567),(634,11759150178276422),(635,293108655959428646256786961),(636,11759150178276366),(637,55918233),(638,11759150042745870),(641,2273262788112292355734),(645,12530344088197),(646,32130567823),(647,8388202029718660),(648,14321487285390),(649,16593392058001),(650,16383207115918),(651,16383071587470),(668,14175569224269),(687,8915760660437649),(690,17143954774724),(695,4602093766156311720),(697,11970670339854916),(698,11969020535539732),(700,4439367835580969607),(708,15147331848340),(709,17418832654996),(710,16796599290004),(711,13246177254617144),(713,8192407150157),(714,8493684688757905),(717,16792828323893),(718,7642263195390348310),(734,55915143),(738,13237654556798517),(754,21381067406),(755,3501137031932220548),(758,29038555795),(759,8918858810620077),(779,17139791923348),(789,24202299093072),(791,12527377609244),(796,40008963597),(797,12674635349135400),(798,6633704478090762800),(799,34274890911),(800,3429362909902877842),(801,2328620398105813340176),(802,17487425035950),(807,13449173378833975),(812,26267916738095),(813,14829473998614584),(816,4600369248871464598),(839,34273579167),(840,8985096192613544),(842,126617),(845,8213862748890262),(851,8142874722520726),(857,7226151114709638),(865,213845),(866,7984500742729),(878,8530729728574633),(883,8742248269296278),(887,17074703667368),(888,217929),(898,8425243860378778),(900,1755833668720741135503),(901,31853726349),(904,66925200),(906,16731107859630),(907,2309344500498018405508),(910,66965167),(912,1182643180091755008696461),(913,8531211309390530),(915,17136699139225),(918,8918858414271164),(919,27560583819),(929,8742248285556901),(930,17350658477780),(931,7328126363509257),(932,1182643179879888821758596),(942,5318195852086909998),(943,17556010557156),(944,4186954599238276228),(946,32408182473),(947,2309813579994122501775),(951,4511353541383494276),(952,8988677133934274),(953,1163855207281272557227670),(954,45956760),(957,8141842048179854),(962,60902441),(963,2255888630888296496),(981,8597241712372266),(993,3807312189445138980),(994,28501420683),(998,80626663914449012263728689815565462),(1001,17212950832818),(1011,12254117390896),(1012,17136699133078),(1013,8916307591383705),(1015,17553048047263),(1022,4602165718675694737),(1023,16589218718319),(1028,16592452820685),(1029,2328711811237892155540),(1030,17350658468020),(1032,17350253193396),(1033,6020790444393520654),(1049,24205521631312),(1050,22855832601),(1053,25854794059832),(1056,1990149329748908232970808),(1073,17557215627458),(1074,8988608013636778),(1077,16386972555951),(1079,16791480109621),(1081,6838848415671428),(1082,1885177719484096518276),(1083,13378667734677557),(1084,13378805572876348),(1085,8777570231616681),(1092,28501420679),(1096,26267917808190),(1097,26267917802558),(1098,26267916753982),(1099,6415532269796880),(1100,2355930651352679134358),(1107,17557085609150),(1112,4600510331971261060),(1117,7009925527627107332),(1118,17418420050572),(1119,2039434103621980720),(1120,203559),(1121,8742249091680424),(1123,208749),(1124,219983),(1125,203529),(1126,8918855859934362),(1129,12943191206448),(1131,207629),(1133,1173410818727240891962500),(1135,1299467168106156550),(1136,217873),(1138,204565),(1139,34279874207),(1141,201509),(1142,203557),(1146,199463),(1148,32946115240),(1149,23380213668425),(1150,7317582353863036967),(1151,215849),(1152,217897),(1153,199467),(1154,201515),(1156,7259959070832655),(1159,211759),(1161,217903),(1163,4476745499578927),(1165,1135521170724745883233412),(1168,199475),(1169,15209858668683),(1170,17411307295898),(1172,2198555242800705986090),(1173,28642194053),(1174,529875304121149771747844),(1175,211767),(1176,5588935808879710742),(1179,4477021452531759),(1181,204605),(1183,213837),(1189,222017),(1190,34273574554),(1192,8953906156915894),(1193,203589),(1196,208709),(1197,26267918590511),(1199,215881),(1200,13272833956532753),(1201,219977),(1202,17350658451109),(1203,215929),(1204,7659925611664938052),(1205,211791),(1207,217935),(1208,8953355324478158),(1211,196437),(1212,1173624346837129390612),(1214,219989),(1216,2183900652772552757),(1217,3626842835252187268130),(1218,33081648821),(1219,208745),(1220,208751),(1221,201581),(1226,220001),(1227,20217631100425),(1229,2237804076113101858),(1230,22279762250253),(1233,8670227179323015),(1234,7335878509758284834),(1237,2183408072502833207),(1238,12673878489058825),(1239,66968735),(1244,16035841395341),(1245,5318265876696302626),(1247,5850371461504555),(1248,6979104060021895),(1252,217969),(1255,6415121008323112),(1256,8460704588861608),(1257,6993426466999638538),(1260,1178133293932505732580506),(1261,233661715312371593230745868475977),(1264,1173364702221172109036182),(1265,13356179985540),(1266,14871378629316),(1267,3510866559788935055420),(1268,1173624313787094956088),(1269,33480354509),(1270,52772505),(1272,5782654701605),(1273,17143959761079),(1279,17075108172456),(1281,11284102009352),(1286,81048),(1287,17557354536607),(1289,15833180736585),(1290,15831159361167),(1291,7507623408112774),(1292,28507678796),(1293,3529349403372005657655),(1294,27953996297),(1297,20080727443977),(1298,596053197844496596880902),(1299,4401786243832358924),(1301,8597238751193608),(1302,8595172856181257),(1303,4402843837669613621),(1306,2217325329197302061584),(1307,4477021452532792),(1311,11429457711655),(1312,4313724856513952435),(1313,4258765695987309220),(1314,32122162831),(1318,26759216782),(1320,6597218146253824551),(1321,33885893273),(1322,64087735),(1323,8671255282409110),(1324,11971292707461705),(1325,1173624136215429412884),(1326,4511919316096605866),(1328,2039504472368259120),(1329,13484352505929233),(1330,7226147490568838),(1332,8493546444507281),(1334,2039504469950226446),(1335,4265295664937001),(1336,8986886527348377),(1338,2337772031964966103692),(1339,14866805246105),(1340,14960928038361670),(1341,1182827828097381305506458),(1342,28103220877),(1343,4476539335897135),(1344,41101321749),(1346,17557086395582),(1348,14179607584389),(1349,2337916746661758593709),(1350,77968),(1354,4600897772113975977),(1361,28491950096),(1370,1173551972242430652457),(1371,14320815146638),(1373,34021153453),(1383,34273584281),(1384,2272956331814239162006),(1386,14661179749011),(1406,14592593963652),(1407,8317624586164869),(1408,32935873173),(1409,17276559788172),(1410,14588955633692),(1412,4185962896372824112),(1415,27296102578),(1416,27418237575),(1418,4421844090102305960),(1421,17066905120825),(1423,54600331),(1424,7471476963617421),(1426,66928270),(1427,41759295),(1428,2337989014813208828586),(1432,8989090393480382),(1437,22590017566),(1440,6977934486741639),(1451,45174824),(1457,26267917541935),(1473,66148476),(1496,27428165686),(1514,34144844876),(1534,17074698102813),(1535,16521157978141),(1537,45956761),(1538,8495820102015661),(1548,4548368738433657374),(1549,8988604109504145),(1551,34290114223),(1554,5768728362706296853),(1555,8812748686321823),(1558,6633704478092597808),(1559,8777846451187913),(1561,308799390354203517571520083094),(1562,20493315102218),(1563,6633282058661960239),(1564,3027142944476187890246),(1568,1163827537165161588667027),(1569,16516072390705),(1570,1192254240210520422848666),(1571,4548084237922755112),(1572,52245140),(1573,6020791612624900655),(1575,4259608950400701608),(1576,6633282055434428457),(1577,14252498304657),(1579,4511425017169654925),(1580,586198588888659606420137092),(1582,28636441241),(1584,8740413413935),(1585,4475091667938863),(1586,3139339580075857195093),(1589,2328765853883132373140),(1592,2292126543291644975),(1594,2272956331818542517910),(1601,34271477380),(1603,34287992462),(1604,1144938179531868030207130),(1606,7262026296771153),(1607,14045646463567),(1608,8458432946422353),(1610,7330603511881781),(1613,8988814572872879),(1616,4294053208595128367),(1617,8989089587621535),(1619,4493340454054859910),(1620,33349032637),(1623,4584082397619377831),(1624,34273578143),(1626,8881054486424160),(1628,17556547684527),(1629,81285225771184718393723670139851941),(1630,302766098836366164282346556),(1631,8530935485400237),(1634,29974153257),(1639,93848),(1641,58542121),(1646,6633281642983350319),(1647,17135757513369),(1648,89752),(1657,8915898636247692),(1659,4512127327397308586),(1660,1201699009205055925096090),(1672,26267906502191),(1673,16246170290316),(1674,8777914769573037),(1676,605617366651361624988160170),(1677,16929599869575),(1682,12599998100115),(1693,7259960295104138),(1710,55399466),(1711,32140284627),(1714,4367733624648847527),(1716,114364),(1737,114357),(1743,3948284123828237),(1792,4186672291691663886),(1797,25271760921),(1806,31182112809),(1826,54566920),(1830,2291988142534986814),(1835,2863430626155297795606),(1839,3752000702277491721),(1841,16452050296461),(1862,15961736372241),(1863,16786373238801),(1877,2162383178333674083460),(1880,6837676288580742),(1883,8706651596096695),(1886,26267917540414),(1887,1108825958292836601350),(1890,16791486146613),(1893,4185966406041653301),(1894,16793230977077),(1908,6626916070092853),(1910,16860746704530),(1912,4584469838841624764),(1913,7335878853892539431),(1930,8742248285587529),(1934,14315974336553),(1958,16792832002101),(1967,8386823752571957),(1969,8317831813843536),(1971,3908425618299401),(1982,56704665),(1984,4401787484004968998),(2032,4295746325519301680),(2048,17487022115502),(2054,16797136153241),(2057,2356470166586377715354),(2062,1298869033782743558),(2088,8390129521842232),(2107,2309344500497748135044),(2108,4295746327935242320),(2109,16868136811188),(2113,14038809517709),(2114,20079519484420),(2115,16654588274325),(2116,49888918),(2117,8918308121838765),(2119,32125832847),(2120,4602096853289079942),(2121,25543124622),(2122,12815647716460587),(2123,8495681052187332),(2124,17418838718652),(2125,16929599868057),(2126,17411574946458),(2128,14872042877590),(2130,5984022775561750540),(2132,52769430),(2133,27017948308),(2135,32936921749),(2137,13357121608836),(2138,33749059778),(2139,4151347050875278490),(2141,16248989606456),(2142,8460704180427947),(2143,4439755275991616150),(2144,16524806543015),(2146,8953286329195687),(2147,4511425704485265035),(2149,4511425704489727115),(2151,17075369240229),(2152,32927468181),(2153,11760322838567497),(2154,2237733707351869961),(2157,166669),(2159,8318658068945035),(2160,17143954770068),(2161,28506688165),(2162,27432946341),(2164,17209454072986),(2165,2310120247737570400922),(2166,16868813666996),(2167,8883537139820723),(2169,13659239540609040),(2170,16930540704391),(2171,4530391732740785321),(2172,2021204811648344079),(2173,8354875116201114),(2175,3363148210608413108749),(2176,26488164517),(2179,4439367835572841607),(2180,15696548432516),(2181,4439367835568381575),(2183,8847524773337740),(2184,4511953607518947994),(2186,22280833894933),(2188,6489413230045192744),(2189,7436841652351513),(2194,26078940292),(2196,16862759955090),(2197,8670639898856598),(2198,8882779749193841),(2200,26267915415087),(2201,13839362495620),(2203,12389946041485),(2204,12393570708109),(2205,15973979627721),(2209,8670640303840903),(2210,17557075357359),(2211,33212956339),(2212,17556950864088),(2213,17556950864025),(2214,64828052),(2215,16036111404687),(2216,33460399252),(2217,33461973652),(2218,1173420042735280538865814),(2219,8742592823282856),(2220,17074301029544),(2221,8883537131694229),(2223,8953355323399339),(2224,14664815948433),(2227,17549015999641),(2229,2183901135422660664),(2230,8918790232984770),(2231,8948671639255068),(2232,29039080084),(2233,29032788628),(2234,21380014731),(2236,93855),(2237,213885),(2238,15971964264137),(2239,4477020783278135),(2241,26267918560799),(2243,17136699140758),(2245,15695473642133),(2246,211839),(2247,1173569882257803485246),(2248,31855302285),(2249,33468265108),(2251,13081981577898),(2252,8777776389260469),(2254,4439367835581750919),(2256,16797136956100),(2257,17411575733933),(2259,32805067465),(2260,16797136956052),(2261,16796599294612),(2262,4476193597595150),(2263,34290130079),(2265,8460567150432424),(2266,34289608370),(2268,17144362944706),(2269,215863),(2270,34022468244),(2273,2162420405603339437210),(2274,14252499091089),(2275,24204447889481),(2277,6777679272678298168),(2278,13237654829437496),(2279,34013014681),(2280,66928278),(2282,13237930111316021),(2283,28369314986),(2284,17556679805122),(2285,7444104398663094806),(2287,28367202957),(2288,4477021452532796),(2289,17557354572975),(2290,13237654822890037),(2293,16796194517652),(2294,4477021452532756),(2295,29712021682),(2296,28635902614),(2302,8318657663940236),(2303,8811239547181722),(2304,8918857738975413),(2305,48053902),(2306,2183899827063255093),(2307,8460705126259886),(2308,17205148857387),(2309,8918858820065980),(2312,66928281),(2313,221999),(2314,49888921),(2316,3854743916069),(2317,572496741761678349201456),(2320,33467740819),(2322,10913279717174822),(2323,41756302),(2325,27963244177),(2326,17557470404269),(2328,17418838702235),(2329,17419776673986),(2330,26327896846384),(2331,29031214101),(2333,5391537027706421),(2335,13357121610372),(2336,8460291861991589),(2338,8599498025885717),(2340,55929497),(2341,11759150178277958),(2342,8670227180917398),(2343,8742729321386152),(2344,20218437193225),(2346,45956750),(2347,45956753),(2349,8318658069502604),(2350,14592728181383),(2351,5984586550283639364),(2352,15971963998865),(2353,4439684908055106198),(2355,17144231355081),(2356,55915155),(2357,65367705),(2358,27019522708),(2359,25543128217),(2360,13237652943834680),(2361,1118121352194846396996),(2364,17418832679572),(2365,16039743163012),(2367,1135576492943257451977882),(2368,16448428265094),(2369,23932512403),(2370,11758256690334734),(2371,11759150178275854),(2372,16383207119558),(2376,41757838),(2377,26267918564407),(2378,26267918594622),(2379,13352958760068),(2380,12990603201387078),(2381,1044226431070402024518),(2382,6677217972756),(2384,8988395661241998),(2389,11757088458445326),(2391,14252096430734),(2394,7826077127370411),(2396,8425104672366735),(2397,12709269563033676),(2399,16592989691590),(2400,17555867409094),(2403,8319690472528580),(2405,15971291318925),(2406,1196884210842746260915354),(2407,8776947720344196),(2408,17557083483807),(2410,8847524772546700),(2411,108185),(2412,15695473642125),(2414,3027142627265470812689),(2415,5987717959399545356),(2416,7436846110427797),(2417,27425327757),(2418,8170553603281425),(2419,23125344796),(2420,11759152459979334),(2421,181071),(2422,529875341137587553456132),(2423,28507736741),(2424,14252483599943),(2425,15973968859812),(2428,4566241923537394316),(2429,25854782762537),(2430,8883328695494835),(2431,22967089928777),(2433,8318658068952716),(2434,14595962014349),(2435,17213353486002),(2436,33460398215),(2437,52792985),(2438,8460704180426383),(2439,29031213191),(2440,56716953),(2441,16383207118025),(2442,34290130110),(2445,4530356617359754420),(2446,8318657663932555),(2447,17350658477748),(2448,8495681052187276),(2449,56701463),(2450,6978554304994439),(2451,1163827537165161588665478),(2452,27824827531),(2455,3523669570906149),(2456,9471478259026436),(2457,16455819415183),(2463,13238067549745208),(2465,1921998826287383482940),(2466,8318657934755980),(2468,8882775706114673),(2469,60903975),(2470,6837538849098884),(2473,12530343037062),(2476,17418428455620),(2477,14327750679119948),(2479,2021521471400058893),(2480,4406377427791892),(2481,196407),(2482,8530454177733291),(2484,2183901960056381496),(2489,16796192172697),(2490,23380216818196),(2491,4439755275993715350),(2493,1173497824663765557310),(2494,2292093078384439343),(2495,8742591207155380),(2499,8742591614003380),(2500,11971017158466116),(2503,2356508169702435035326),(2506,17411578356890),(2507,13081980264109),(2508,11759150178277902),(2510,8811378326978195),(2512,16243075406476),(2513,591413968163010435381304),(2514,32399237772),(2515,5588936221332890646),(2516,17075375286452),(2517,14321487258247),(2518,15971560821393),(2519,31191304345),(2520,49888910),(2521,8847524773337796),(2522,185125),(2523,7259957204163206),(2524,6837813727534724),(2525,15147331820165),(2526,16314218419850),(2529,3754291407953403012),(2530,2051487103508289498246),(2533,16243075406500),(2535,4403268670215762066),(2536,4403268670215775896),(2540,15147331832453),(2541,14045251968653),(2542,7296517979840132),(2543,24202298038857),(2544,24204447887437),(2545,24202298040397),(2547,8953906156130998),(2548,14592727393421),(2550,3536811502715556885),(2554,6625946055496231),(2555,2183901962205174328),(2556,28494080647),(2557,17416687291012),(2559,8175715625232944),(2561,51304528439),(2565,28628561029),(2566,2291809883942841887),(2567,6903391588219657802),(2570,24206058496073),(2571,6836439740124292),(2572,24202299088457),(2573,16592452820682),(2574,34022468292),(2575,8882986581084364),(2578,13449173906783279),(2580,23376050819604),(2581,529606906682960237564932),(2583,20079519484429),(2585,14321487269511),(2588,27546149),(2593,8882917590800497),(2595,10351839440555526),(2597,32140284639),(2598,16036109831814),(2599,305114664754767349611251709078),(2600,7261128526208650),(2601,14037734197265),(2604,41434129),(2605,28367202948),(2606,10351839440555529),(2607,22590017564),(2608,25854794064425),(2611,7859265676600493),(2612,32946379487),(2613,44121128),(2614,73759),(2615,81040),(2616,8949980403936398),(2617,12942795163788),(2618,16520780027977),(2622,16035036089990),(2623,8531210907521730),(2624,16448426692230),(2625,17074300997799),(2626,7332387263681668),(2628,23126882329),(2631,33884061353),(2633,16036111405223),(2634,45169692),(2637,11980184308365),(2638,5282448598629926952),(2642,8390129283606186),(2645,47270111824),(2646,14321486209675),(2655,13834934361223),(2657,16588959996561),(2658,32407626380),(2660,4602447813338041494),(2662,17414267180191),(2664,11759152459977801),(2665,27835835019),(2666,2039434103625912880),(2667,34289608373),(2668,4602237942708659886),(2670,6633282059194112560),(2671,17551302418065),(2672,24607800974),(2673,11841128651804),(2674,17556665624210),(2675,45956758),(2676,1173497823493786729486),(2677,4477021450435637),(2678,16040145816196),(2679,3898583486015310980),(2680,32400826001),(2682,15969274613828),(2683,17143954774676),(2684,10915890115400217),(2685,7261737586039324),(2686,6837676288580230),(2687,51199004),(2691,8390129547534956),(2692,25854794584089),(2693,26267918588990),(2694,13378666927266364),(2696,11759356201950734),(2697,17557084270255),(2698,8878025998393905),(2699,2356508170046437431486),(2700,8883537143490725),(2701,32400817809),(2702,1173624206928308641854),(2703,8531211309384877),(2705,4263986240721461),(2706,17551303466641),(2708,16383071558791),(2709,16860475116164),(2710,31199162025),(2711,2309344500497749970052),(2712,7296516234747524),(2713,24202298039885),(2714,15971964260999),(2716,28367743155),(2719,6697629893874318),(2721,8668436842228871),(2723,29175148210),(2724,17349582638796),(2725,8882986310277291),(2726,1192254240210519615179418),(2728,8390126300616760),(2729,8883330581113012),(2731,6627123442307724),(2732,2039433621913493545),(2734,4294752974602793009),(2735,4006810749039628455),(2736,8883330574543013),(2738,8597930390147732),(2740,17074704208552),(2745,4403832710939861524),(2747,32138972841),(2748,3392558803611570697),(2749,16860475116173),(2750,14247251221639),(2751,34290130095),(2752,11759356201950751),(2753,4349224717302192780),(2755,17557354540719),(2756,4602590134457166511),(2757,4602480794114019495),(2758,15966451091591),(2759,16592720464012),(2760,25854794051639),(2761,17557083483823),(2762,3681987733367379076),(2763,3140133165159204039188),(2764,13237654560993321),(2765,3027305320353377849926),(2766,8918513877615797),(2768,6133644955769884),(2769,8593591370014728),(2770,16315023724741),(2771,66968759),(2772,33887986359),(2774,4169151857939541654),(2775,8812479994763946),(2776,34288803511),(2777,17556547427006),(2778,16241330047116),(2780,27017947271),(2781,8452853890849308),(2782,55930521),(2783,3970676264559777925),(2784,4602202074095644335),(2785,2256065244646371381),(2787,8812479994763951),(2788,2309849960702911515780),(2790,27567413905),(2792,77855),(2794,66183289),(2795,32400300689),(2798,13237654550506025),(2799,21380013195),(2800,8455809218666012),(2803,1182753896725525078029453),(2804,20075361880580),(2806,56725145),(2807,8458840401011228),(2810,2787496765994171126798),(2811,8318658068973723),(2812,47526533),(2816,13483945434861656),(2820,14588969297037),(2821,2039291644917866015),(2824,15829951401615),(2827,583743134049082723105579652),(2830,17557083487415),(2833,12427863439482928),(2834,26862435868),(2835,1921962874056499606673),(2836,41759374),(2837,12531135705628),(2840,17350251357876),(2841,12390349482628),(2843,17417748961932),(2844,5588936221332884502),(2848,25854794590233),(2849,24607800977),(2850,16035841395332),(2851,1996037799183124351017),(2852,2273100658525699920039),(2853,3898195630327156358),(2854,28507685469),(2855,14539888233848334),(2856,16386830994574),(2857,32931145365),(2860,1996002546301737705101),(2861,12047289496209),(2862,2273154701721228365991),(2863,40025478666),(2866,16034633436815),(2869,52769415),(2870,11267597338962480),(2874,34003049119),(2875,2300987368115119936166),(2878,1192337413392952388069556),(2880,17136699139222),(2886,4186667133836746769),(2887,9776968770062),(2888,2787496765994035334158),(2889,2051558879628159169685),(2891,4476742682307092),(2893,8882986311865036),(2894,33460398227),(2895,8777841881485974),(2897,3753896878814827056),(2898,4476537193404975),(2900,1135521116681964424876182),(2901,17140733536921),(2902,65355417),(2909,13483184410630726),(2910,8599511865023024),(2911,8389851825363505),(2912,171823),(2915,1163753641890543205946500),(2916,34288004767),(2918,8777906835777170),(2919,65134815),(2920,3392558803611570726),(2921,11971292036370964),(2924,56701575),(2925,8390129952855210),(2926,8319690471737484),(2927,4493411031109430934),(2928,8918854247750298),(2930,6624428184314376),(2931,12938336281096),(2932,10492439893397005),(2934,64872631),(2936,17418833472196),(2937,15146924716692),(2941,11266772706553385)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33624,get4 s33624 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33624 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee1ca43a4e13202832e1459666901862638445f317c93cd11dc47641e55832e0ab3521ac86a9e15423005958113ac47213a43cf0f394215a2c1d254650ef19d90ed4e0c2ea4e05673145aac959bc516aab4cc32098cc11aac5a61aa4fd78e78fd559ac5169005667145a32d597c51687646db14586d91b4c5161b446df14586dd1b3c5161b346cb14586c91f6c5161f646c326e86c115fd0ba15f565b145a0f5595c5168ef5647328997558ecc666194bcf2f382a1583cc9668c489f324889d20fc01620f55af14598c9566cad2620525b12392590f6c56e0f6547f102947d1f3d30a43d9099067c1b600a819d145c7ce1454cc30b98cc1557c9422a3a7568ff832a0c9822e011547b1ce96e54f3c16aafa451714595ad49bc01651e5203005976d145c516480512f4f3931d1f2c0165aa4517145960d1d0c2d68c345171d0851600587c9145d26e557ad5a8bc87b20ed9806224912e145555f546926f1d087b256693da90a8612601a2f21f7ad5a22480164288c2a49b8b8e557887a29197ba8f097ad557c0165579771145c016145954d58cc13e9d245c71718f7d58bc0165a656272fca3f9586c0165fc47cb1f29709585c3b257c55a700583965aa47430058742569960f1f2801657dc39659e559b00583b256655b30ec95e9348c80e34854c32b18ba6568439f2948ea653042a74008ba64f9426f0a9826e57b42a70e782a5480c0161d0c7ca5be44bf1d0a5f635d80c24ee920212f55af1f29705569c3b2005a422566c7ca57055975f683965a8558b8bca8dd526c19652698a5561cc929c340bb02e80be03095d1560d582572872a57355831cd874e5cd40bb0bc80ba02f557f00597bd55ec0165f9557300596a555bcd7256f55677e1a0763cda071557c0165dda3c25da42670a1826554be77208e55230059695547c0165485507005968953dc01654e41db53d81dab4754f708481f20819bc9539c1061699a75535dc960849f9d439c36643950d738e8816abf85ce412997e435997e32e83eaada54cf005ac5552fc0161fd87ea5a153cf49fa2f64f343a338c83a152dc19208a54af9889685527c8161b9420b50e9c6a0829bd1165d0a240b85968ea4c3f30fa2fd525cb863ed8c3652d549307d820e6f242030809cb5523c7f659f526f005926e5c5546b5ca97ee3ac97b949bc0165e5978e5e4926e5e0545303796794f4cc363ed8b864f4540b08fa8dd376c8e6376511f4479409512c7be56954470cb9419508d92264c994a28d9959504c81a506540f00597d9502e0ce72888f2830486f9198fa684543cf64683cd21ac86a21b956d358cd626b34c8f3239c5e74282027ea53973e3aa313aacd4616aa2bd15ac56a6504bd32f49fae7e084b67174a132848eaa717536b444a6114d6ccbe4d68dee95d41cb22181c9053c0fa148814d2c3cb0eb734eab3aa9fa92c3cb0e0799d4d4d9c01654b44eb13a91d251153472fcabed4d0e202403a5dd4cfcba62eba1c54bfcbee88752eb2fba5a94b0c36250652bb00595e54abc306506526734ba179494cbf2981524f00596cd48ac0165f552230059721471ccf24e8519f88d9b21381ce063c0518b1a1a0d5461d186b689f09461d18611caaf27a7518770b846e72146ab02886a942ac942a19506f41b90aa818846e7ae511f447a0c623d9c9d447c8ea23b9ca543cd0ee7a3865676350ef194868277550ab9fa906d429d0a67ae9c2e12d9e9d429d0a612784a272950a781884a6721507b3468cca35fa76aa17405333284a6a4e8051138cac6138506f7cb9e361289f093ebc8cab2c4ebb0ec95ed3aac1ee7534e97af09725390eb4217a85de5494c8f3908c8d39cccf24614e6731bad8d0dce52e0dc4e4308681fe74d4a132849ca207d9bf938dce0e351995d35ed67e058952d349d0da38d412f3499449049c07202089d1001c126001812d310c1be310a215358c00a6754c8f6f6820e7224a033198a021e24c634608aed310c09e06f4c3b6da9b562b89a1d2f4cbd272984aa8184bd312c84ae7214b0f084adc915ad25215b856a75d4aef15ea88d2b6cd163499f2d22ac8e622a4a1308681ea75c41bb07481b9254cd263aea8b9219cdee158a6b647e442315884211f5d20661a47c3245a1c91efd46a56547b71588d1a360930e47e471b928895252840d707a80d51bcc062083896a998812d1bbc06225c86ba86d812d1b0ccfa96c40bf54995be02f96b91a7cd3a92045971c690ed161c8e62ac45178f09545144ca0a986416705995dd110d1ea87943df2eb93450eac3aa3a78ea25c743cf64799262989939059d5ea57c946e57b416305881665c743ab5fa97323a997c10e8cc3e43c439b5f7ab765e8437f2c1a1f50dad9a6568434741694ad0d0c2569f4433f04291990c7c6721a286fd00dc34e00d429f2b18e410a4c866249427f85a94f509dc24e9e742374b0abb9088ceb2290816aa7441af0578221005c39a005415b40c82be056417710d84cd056c7e21bf40170ea8015) (ReplayFast.packedGroup 6 0xdf908e45c485f0e595210dfc37e45a90d2412a36a1d9914d0dfc02a1f6853a145970a843837e65f8d3a597873e45a8e3a45c8d9e186947e7c0849212a9c1d186d24e00585ee5ac437f339837e13cd16a9c7847b40f91710dfcce63a08de6145970a84387da14e852e150876e45a8c6a205837e1cf8f8687d8c522c0885e11e96f619486861249f4a80ba0520ee80ea15b84f111ec61a7a59e4a15b84e6483918245c97f678b847aa2e9c25186c65a73b9e627b880ea61a920e46091725fd861a791485f1cf958e7939eb27379ea27a29eae03a8f822178cda61a921a77991725fd9e31563c73e5be974e19b958e805a00603a986a48391da45c97f60ee846a7c0574f1cf9f5a82da08e03a986a48391da45c97f663283b93e1cf866959b4a19b9af53e1d74e3e19a855d3c6521a19b190dfc516596837eaa9570bad391695c1c2d650657032ed909918ac51618a56ff0d9a2f219186215bed6f674c866e74856f7194868674a56f36b5a48a68455935639f5a1949f49563c68619b9f41512c0165e143030bd9cc90bec2fa0c09bcd29cca72512a01219ca0b1512ca721a286568134a737899dde1969df9295c01657247bf29c87be5128a422959949512d44a29cca725638a522969591563ca725638a8264e47bf65687be29b993d39ace6a14356ef30a8b92165524b49287d31f4850d5bac5ee1fca46a4ad50f324188e105ac16a43c4c3f1ee8c3d152c54a143557755d850d5b9c0165d356e3382960d5b7c3b257254b32fba765505c02a9a6424b00582492f3cbce0c1449f7129f1e1279e41500c0165d24bcf00a802e2f352ef4bb94b149bc7f294a402b005802aa7f51231fc912100ad26e00a80160ed83b2500861250556af5ab8852215a0655abdfb22139f955a5ecea143567b2e3a7bd593dc5615b9cb1154c55214355f73fd9575570c52214d8799155c556143547b251a1f627054530ff822941ed02e8f2450f005907a570850ea44478f599862616a8715143c78e143a2f25b987e2a71507ba4a964e1e3d6fa1e397020ec8396570ad5a59e478f1e3947a1e3970657d839659e969645596fd1e3c78e5c29452908a5cd1e3c3b20e595c259e980627d96de1e390795a5c50e2948a6a29d96f25bba38a5ba55f70ec96965c295c290895f551ed47a143569757d969640b9702b56a5cd5a5d6ae38483b22e4969657056af446a2de1435697b56970151ee2de57d4e1330aaa391e3cb8630d85965b8855e1fc8e1251e946d143c78e5be43770dd835a91f4013143801141ec0165bd505b40ca39532ad85e6374bfb00597a11bec0165e640cf04d894a15c40b702d82d62eaa39e3128ac62fe8d4e10e8d3a03386fa32a4fd700596b132ac7d25ab4bfb02d82d620dd05a111c7261d9872102dc2d62ea8ac620d8fd61118bfa34d80b52fec2d62b18baa1118c6a66296ae02d8d9e365916d111d05a111843a0da96ad20dcc4a41ea13241e905a32a8ca632498da0b5a39e2fe872210e962a20d98b12fed6962fe8caa3288c9263698e61c1803e75558e75a58ff241ead9e41682d68e787266398d961df989d639d05a0b5872641ea39e1df84d658a56976368ac62ea82d64168b76237907a32a9696156854a03e883601156972b18baa0b58d4e34da39e31284d60334f273c99fde7fb8f1e7fc4f275a58f323c99ff95a5d6967f858df83c8f2e3cea101617cf2a3cfa0f941ece7e39a905a63682d62ea8c4a2b1907a14c910221f985eaca507b4408e7e39a905a0b58baa3128ac62c5887e41e985fad6985eb6758db0b5a815634c3fe17541432b18c46050ab91633d73a5d388625d4580b2a99809632df227e7847e72558bf0cd850249258a3311887d179c5e662848ff03188fd62dec8e70e43ff06683fd62ad096b5450ef367aa5935ecd9e135416b77490ee19e864e761416335e816205a9691629c0165d640cf2ea80cd626e7b29dd8559620c0165734b1f2c7a34d61ec64e7db581f29b8a7a607462b65a990218a9965619cca63679042b3e58573cc9fad5fcd61e5fc8799320cc8285aa24a01187a2190827d611cfcab6958431b782561b353cf2eb93cd5efea22b60ad21033d7be033583b2d1abd93edd02e3edac0294a5723309a6d1178c72e55144bf10385e212f4b9f5c896c92e5cb962e797d95c8d7e25f7976e5c887fe578582f3048bf2271853e270582b5a1840e59f5827097864541ec07e41e58235c88ea25f55817a9c85d61728d46a40ac9200cad99604d02e9b054872679485603c0721004c830cd803a32044531158452329803219147ffa7c87fe9b1a52500fc03e00b802283b58031919e99530d04653087255fdd08a34e846202a80ae1384feb3faa9ad5fcc9c28c889c55e7ca5e8b5508329d908106cc1b25e757bf86883050a4c8caa6982915e7c8da99255ff14595fd5a0c04689996815c9e38e29d8d72b11438706583852f3c01e00c8bcd5a5cf1a7f953cf410a4c5320c50232044ef2b184ed43aca7635aa2d5)) (q (ReplayFast.packedGroup 6 0xc9825615f97f66554cab3c98caa3cd98dd5fdcca225197f5698cf7e3709165695d8f68e85a43365aaed68fd6165f85a330ec95d168ac3b257654cb31ba73a01194ca02089c54e7ccc623a8d16976525b33188f2496489733683962fe414331188962a689429d5a83631994a64e78142adf50431219ee940ed03a41096b24f29115207c81e43955e748a95c300583b265795e5143d5c214355f757d850d62fd8be14343cb0f2850d626d89a1434a17285850d64fd93e143580b602850d681eb061434c83320850d60bd82e1435a039cb850d359cd6614355ff57f850d521d486143403f00f850d64bd92e143563358c850d435d0d6143486f21b850d006c01a1434b2b2ca850d09fc27e14359f7aeb850d091c246143517b45e850d59cd67214345cf173850d67aeb6a14346eb1ba850d545d5161435927649850d59bd66e1435923648850d647d91e14341ab06a850d594d652143589f627850d58ad62a143552b54a850d22fc8be1434abf2af850d640d90214359d7a61850d25fc97e14359b797c850d63cd8f214359afb1b850d63bd8ee14354d3534850d668e74214359939e5850d663e8e614359878d1850d65fe45a1435977ae6850d617d85e143596fa33850d5ffe13a14353cb4f2850d395ce561434e53394850d14ec53a143453f14f850d0f9c3e614343f70fd850d150c542143453714d850d148c522143452b14a850d14cc532143414b052850d14bc52e1434527149850d147c51e14344ff13f850d141c50614344fb13e850d142c50a143413b04e850d0f8c3e21434e4b392850d39bce6e143454f153850d39ece7a1434e7739d850d0fac3ea1434e63398850d0fec3fa1434547151850d13dc4f6143413304c850d04fc13e1434bdf2f7850d5f2d7fe5f24147051850d65ac7ea9d35967201aa85657d22a0e597eb005995e5faa4225a752f342887ba4bc595f44680165a7ad5a45b595baef80455f5c0160ed97d5655d0f6654d91642640d30349749653cd3a3a155935649e4a798865a793594b41199434f1872500ac6261b4401300a80110ddc02a0dd414300a814164fc02a9b24c8300a8c81069c02a0694d6700a8d6564ec02a9ee593300aab815a0c02a5a0592f00aaa5d557c02a55747cf00a87cd435c02a43550e700a90e554bc02a54b486f00a886d399c02a399437300a8371006c02a0064b2b00a8b2909fc02a09f542f00a942d644c02a644564700a9645545c02a545592700a9d61227c02a227592300a9a29647c02a65f41ab00a81a9646c02a653563b00a9639532c02a5324e4700a8e4554ac02a54a591700aa371642c02a75b590300aaa3d63fc02aa9858fb00aab3963dc02a94b4edf00a8edd63cc02ab3b516300a916138bc02a38b58ef00aac4d639c02aa3f58db00aa1ed62dc02aac458b300aa3850f4c02a0f4588b00a9d55617c02aa7e53c700a93c543dc02a43d57f700aa5995e8c02aa0b579b00aa2495d3c02a98d570b00aa47d5bdc02a8594dbb00a8db93b8c02a3b856b300aa465597c02a8cc558f00aa2d90a3c02a0a353b300a93b1538c02a8ec50c700a90c5529c02a85a4f9b00a8f99526c02a85b53cb00aa11532ec02a32e404700a80454e7c02a2a98c462b1ac2d493c016575518b0b2a251460ccee52c50d316884593f3c2a20aa807eb784e7f39f850d156c55a1434f833e0918a7ad4f8319d867e7b54dd71d2939d336c0165a34af30058399140c50214347db2398dd5186c02a2d98b5a027a24a863804513cccda6548ba600a84f233d8cda0bb87da14e8fda1868df6a0fa37232e8c2e34b8d4645aa8d270e84ca4339972434924e3f5877617b8fcd186c4f233682ee1f6853a3e087663f3916a3f68cf62b187da14e903e65cab4e4238af21368619434cac68888afeaa64f8345a903e98a44f333682ee1f6853a7669952a7b8ba62c68cfa13c4cdb33682ee0c14cdb506802a336916a1f6852e145881a188837e654903e426a35e3398d2e37da71e32e951a206a4ae526a9b1336d16a2d394a62c1e3a25064adf5b28acb0ec95bd0dfccf697e42ef14582ee0aa94a60df916a40f99510dfc5160bb82aa444837e1f6853a14b916a4339172426965a33da5fa1888aca453a2ce136a90270ea8d52b2c80e20584da2bca8d50bbc2ee31a91690bbd9520df82ee1b9d03e45a42ef00a8ba62b187da14b909a3f68b0645a8cda433997e0bb876e2068c1a2528ac614586e62b2828a50646e70a594190bbc5164338ac64538d463508b760938ade84386221b983362b2801e0a582ed2b7d96253894191c5c71610e8add336cc6aa8b876e6224af311998b52b2c02a0a880462378af1261c20e9af437f45a995200a837e34b85163398df632e904aa0fa16aa259abe1f6853a42394aa8da8776425a2222b29112336983e3e089a6261ad253e0c5160aa91124258d2e3e08dd623884c62dda11e0b3823aa374f839858925379c74a1ca96b5336e8968888d2e3398e2a9a9a3fe37589a64f2437f) (ReplayFast.packedGroup 6 0x39a91fe14b9166188a8d5108eb4e4594003332934e4d491ea47583baa17a10a4959cf6740800234684213d7cf1635f8c763458d1a7bf9ef23d788ea7bd52570eea85e74451ffa1c87d714e8f0e1f589d67238cdf1249c6d1f5cf0e03887d647f8cde19ba0a9337c7d63c384ba14b85428119d267dc9f46337805e03aa10a474920661a8f5a81051ff194868681147d73c381f612e8e6e14b8542038a15e4958652749a02a7dc9f4647f80ea0ee8f5e47487d681052577e4a08674b9f560ee80ea00191d282492063d7986a82951ff80c9d2680a80067dc510b39a80aa13682ae35395a23e399010abc0320078afa4068bb60ab4007083896a0ee91e200591ae00146f323a8cc61bc4eff00b80ae3994c3f5b596be5b68c3e5ad41f707d92ae8a981f612e910a4ab8efe4568faa00584ba39b8e6a16c80e268f91fe5db8c3e5f751ff68f80e23ae83b230f95cd3bfc2e6202ad0107dd2ae12e8e6a14b862245941e307d81e26f441ef07b8efd080dcbe086820146cc16e607510b14e9d8a03850d7028a7891a6dc2a704869a72544a727584b21299e6904ac06288a92b246c801604a4a073198a053f2e09a194a0353d1c9a687546831a09d927b5868a7a946831a09e121a19df11a0c6821a6a09d3c3cf6e12e4e5f12e8f7639744e731c84e637c9ce9397c39a15094092b9cba62ed82a912cc4b2275439b92a81920e64a77301aa721eb4a3f05b96911bdeb4e43546e305b951d1a8ce6a57944f313c8a6a29486f913ccbfa0058a3e5ec44bb442841f13c80e10e8c16e556439b60195190bbc72a1d4981905bc0160e5816e4f497d905bc16e935aba10b0c2d641187262ed93e6530a326444a8f905bc16e0e5920105bc39605b80e21ca82c21f980161ec97e21f497de0e2a306037804257893ea4fb93faa3697da5f1a2f68dd9296b1c885a10282ee48a839a5b2840a0e6851634a83061a8947d0e6cdc213542ef2ed87b25ba83a24888bfa39792560c1adb20a4c28a011416f0058396ae8a8da4f497da05b915a48a82ee0a497b10bbc0160e587e6038872aae8a8da4f497da1f4816e10782ee5b28e9a1ec8f1617eadf64a3939265d839aa6e8bf90bbc0e24568306372922a0bb9146559441f05b80160e5aba2a3693d25f687d25f7903e1f980e2456aafe48a922217bacda4a092d60a497b2ac099762fe42932ed8a960a4416f0058396ae8a8da4f497da1f497de40f90ce038872a1f986e21ec9786456995e107847aabf876e48885eeb3692824a1928a49792d636191fe05b97b228596ca35c840e12e86f619a866eb698f0e5f184ee0e64a172ed831ab6c8a160b298fe649441f456995e2ed80e21ca86e20058e9a451841e5b2831ab6c82ca7e1985e64985ee847922213183e6514441f005978603887b217eadf635c92864a38d864e4985a3d38f462fe8a3229d8e1e25081460f2841e2728c1e5f188723f28ae54f4c39600580de1f497dd11ec47a98a53cf3249865038c516500851600593ce5d4943603853cf145824a00585161f4975653387b24f398a64f483b229589f65d154cf14594ce8bc80e30e580e150dc01614583b2b5695c94f3c0161458f27206a42a5b740e314580e11f1c0161f14eff3a39cbe0759d1535ed71e17b97b50fbdffe7fa8f327fd432b1fa8d7909cc32e204a729033c32a67d916a03380823c98072679807a313916e8a982721ec8516442801627289d228c893a57994360fb97e25ec978604d95e25d288ba1d389ea4b9929621687ea2afe2f248043ef0058abe68a83ee68c4abfa5596090fbc0164c692d6a688e9e585427300593ce67d916a033808201c99e63c9832a01e95e62af916e8a994365f482720ec956e5744273020807267999f6579ad5a0fb960a29d8efea55931e361931a4b58c4e3d28e1e27492ea24e91163eaa6ea65595d209c9739655e9a268a57d367d80ce57993ce0ca978635c99554f3d9f645a80ce02080726798f260ca807a5798abe29d97d24f359570f996c95f4d9f6579943701c85ee17e8e7e0f999ae3f553cf45a8c4e579916e6798f523d38e1e04d92ea44590928b98eff5858e9e68a4abf29d93864b5a31a2af97e25ec978622eac9e50d815e35ee4064804abf4e6932a4e192d6a5597d25eb97823a7a38e2f0a9a129dca765ec8a4a5e14a7729d8a525df432b67d916a03380822af41375f88e9e5ec40cf67d916a04d916e2a88c4e67d8c6e39f8abe22f83ca0338d0a5798c0225198f664593ce85f8efe32a41370ca99f631b8c4e45b8e7e051813627492ea300894625298f61f49116a9590925638d4e35e413731385163fd911691894b24ba822604d991b63d8361637c0164808736578566b2cf8ace6554f27a0e916d0cad9f631ba1c62b18c4645a8f26252832a30690fe63780cd3c9d9f6871916e45a8f26637933e3fc8c4639f814664692fe59aa201646c0320f8ad5a9e758df2b18982a664f2787199f645a916e3fca9ee4cf8c462b18d0a31b991a0118402))) (q (q (ReplayFast.packedGroup 6 0xe7cb7e308a9560e7931e3558d86acb4d833a9973a3458d7f4e1939a4b5932a6258bc28e34d173c5831a6334d130058cc654c98065c382ce8bc973689893f24fd92de4ca822e5d098c6294973e948a9560579746292a2c25ce422f0b380160e1974a08b9739331c0163314ccb54c8cc70ed974931dd5ca0ec974908be65200583b659e95325cf81962a38942913a75608b804531cd7865f1a4f25f74c5f2e3987130fcc965fd47173bc87152cac81a5bf4163074816115bc75215b405701592590bac2ea659478f201878d292ca4a409489f326889d2c7c06aaf44ae71f498bd1edcf9632e436b1198369120c4821ed486f39d886d2abc75e55a43ab0ea95e5285eb4a977a60a15649e38f6949620c9811261c0165df496b6908f1114ec14a14e40bb074801602e4837005978d1fec0b201140cf03394d11f5ddaa9f69f591bcd2ee94a42030058202523973114ec3e615642031fb87f21f241ef0058c5d078c1ee72281e214e9bf507bc1ee080468739f89c919bc0f20288045165d79a1ea456f005872a5dc4543005971914ece8e5244167578816645595ed059c1668bc95cd059d15a57a853a45695ea005854257280de56e856e059aa36576416730a8b921ce9062436801657c90a21faa80621e81664fb8a4628e92ce5748b1e575456f206935e5c28f5a04f83f6156454300580de56e8c2a2e4859657c881a210453b00580de56e8c2a2e490321ce80e2165ab8657c8a4620695d214bd6325c244e700587521d395e9132c64a1fe44bb215873d12cc4b21a186526c744b36a2865a69444536d3866e696420f083941a4568bb6423a8de0c6a62213682ca67d85360f994522ca801605b8a3e58b967e5a187ca6318cd9083d08e0008516506a8de2edadb20c1831a98884da08382ca14d83e658082b2011945208f89622858aad0f6c7d245a420f85482ca894a75d07dc1f60839f967dd8656771420f08382ae1959dca3c69dc10abdf923c69f99083df7a3c69f7107dc1f63c88f36786a042195a0a507de0a207d86567858f2a78841f780f8f2a812400753b9419000c0023c38fc9000c0063c3800212e8e623928e6a397853a14581f608380160ab845290a8b9e70e8ac90abe2f2083c4ba3928e6200181f6397a8d6038801605b874a59f87ca17787f27e141f7538ab65017cbaa21fa3168d440534d991b248840071d9800312e8f6e083854214e852e39784ba39a800200183da13281f6145915a017965a442a63e014405f150853a14b84ba00083da08382ae456805e4468f1603895928da84b23449901017c05e7aa44b312c856e37c8eb64de920a61a80ea736865a73b44b37a5865a7b842af3d684b9083c4ba0ab8f5a08342af14e8e5e12e8e6a00080060f681f63988e4a0ab84b270c84ae70a42af11985166b2a8faa498ace02a990a52a82ae0da420f00081f612e8e6e39a852e14e8542038820e7349592797a15e79480623dd8f6e4599e56796906225a89e1083c53a15080021399cea07d84ba39b9e960389eae1969ee285783da3c5852e3dd8f6e7b49eda005820d139c3da00081f612e8e6e39a8f1614e8542038856e1bc9cde7368f6e459865a739906273b8d168579ce23318d7e4d3920613946f30f684ba3c59b3d132cf1631a8c6667299a6691a18a6a089863dd9a6d083c6f20839e529af9ec90f6c00207d84ba39b8f1614e85420389cd63dd8f6e3d69e7679e9e8279a873e8579e72018896a4e787562784007001800212e8f1614b853a1508f0e79e9e3e7399e5a158820631c920648c9c3a18140070f6800612e992284d999d11dd0c645343db0018d5600084ba14b853a1508516132805e0f682d61fe43db12e872220d904e6404007355800212e852e14e85420388006132805e0058de5017ce6a7939e6a7378f5a45980ea7ab911a0f6400714581f6355805e2b98005017c53a70e8faa12e8e6e39a853a038915a132801630f400712e8d563988e4a654400300087d6332852e14e8542038873e5be9592126805ea1780ea47891ae00181d2106c016047400714e87d635584da145854214e8e5e12e81f61f58002038873e5be852e56480ea332849aa1791d2481986a00191e64c38e6e39a8f161068f763d691668da99023448d8211da0fe80d865a82644770838a5e5584007332849aa1791e64c38d563988e6e3c59062648909a5c0a4ce11d8d7e2e9a316344a4ba00180531368459000c7d635581f612e8f1603891fe0008f763d68f5e4188c763f2906212e8e6e8578cca3c58e5e150851647a92563448d7e0149352475a85e6f85257640845a3f6a4b947ac4ba39ba15e3c58e5e14b91ea935845547ad06234480523f5964e7194fcb14e84d931dccca0ee91e64c38c7635f88ea3458fc93d7c4ba000851607d965a1f58d5639a8e5e14ea63e4598c6a136910a116400347f84ba07d8e6e85787d63328f1614b854200091ea4188d7e3d7a23234680073dd8f5a7ce9cfa0019f3547ac53a1f58d5613284ba) (ReplayFast.packedGroup 6 0x33a8dba14580e2762aa7219182c6339825e33b9096422a1c28a880e276287721538516a9c87d2009803a051941a45a8c523f78e650b1ccf20388cea762825e1f4916a45c8c6a11e90964228db20c48b760b183a539ddf0237de8d6375c01605b982936edd9a0384d6352a844632e8b5a5204d1b005972e17b97e5344df8a7e488f27164ccfb0ea02513adc8a7d49f167a99d6a13aa0950bac04677690460ba4c87321868a1959f7d321ddce1969db130ecc3a74a865674c4c3b1a286727484c071d984792bcc10603c854d043c10e8654a1f16b85b659840b74018fe202d8cb9224c16e1cbc0e258b95225a8872e5a1484b00596c90a0c0ae02aadbeaaf40c70ed828102fdbd66f3868a6fb40bb02e830e53d801603180bd1cdc1a628746cb05a86ca03346ef02d901d1aecde660080cd1a5cb4a2da892692742835548282555466b2faadb515dc6ce03344cb1d287521ca98610c0cdd613282e63f442fb0be83026f5416b05a9dd10d2c34a15d9a161a39a4d15dc6621979a09158de6a90c9ee50f2dc5e4109f810f0ce0e37d85490d2dafe697866a687430f005950d0a0c396546951e0b3a2f20a080ce5bb80160c6954d0a0c28222495450a0c01654d87eab56954e1ce946d09ed9165c04243005ac4a54140ef158847e3f5400b2b48ac603b851600280820ac824109bccbe346886503bc0ee2b1800a9778b5a09b86c63ad426f0028ad28948279090cac63bca5dd03bcc062f9826e03b9116965824103bcac6002a5de39b8c062f78b3e09b8b5603b426f0c3826e00289162b1a5de3008ace2f98626880828236e8f2639583ca344430f09baa721ab827b2d6a15609e4283148852615d427b2b1800a39da5dd09bcc0a301827a09b42432b1800a9778c022d58be62cf824109bcc062f991162b1800a9778c022d58b3e0a0824315d9a0603bd09a45c400b3028c063a38696145800a1b186ae09080ee09b9ad6b5e834a25c830e673434b00597a50c3c5221ea426f2398e8e1a5851600286c61ab83e209080ee215826d0a0c5228eb426f6c89ac66cc9b4a438826e6ae8522674897261d801617d86ed090cc06302869600286ae14586c62f9827a44540ef1a5800a1ab85163028c061ea869614585266d882426ba400b1a580ee1ac85163028c06002827b14987a9002c00a1a580ee1ac85161928e8e23983e26b382826ae8fca6b19a126b59ac26ba99ce0d2805a25c86ba5af92aa1d691ca09e42831a5851603b86b209bcc0a301a411002c696002826e3f299d22128d6109bcc06302869603b86b214587a903bc0ee6bc86961459b6a2129b4903bc2821a580ee5bc85166b38c062b18be614f91166ba90e21cd40ef0a08fca6ae80721a585163a38c062d48be62cf830e6d5853e0f883fa4459b9633390e23dc826ea8aa12a4d8920603b99fa2498ad22d48b3e19b892e66c9aa23c38af10c3c2821a585163028b5a0c38c3a0f08f662d48b3e24943c32d48b3e2498ac65518fca1a58ac62d48b3e14f83e20fe8f5e3c3892d0c3c2823f280721a585163a38c062f9853e0f883fa3dc91160f08ae2438826e2b48b522cf892e24999823c3830e07a99e219b9a0e2bcc47e623430f32185fa56d426f0f08c0a2d48b5a2cf892e2498f0e0898af20c3836209b4fcb3a3a5c53dcc2821a5853e14883e20fe8c0a2b18b522d68b3e24b89263c38f5e5518f67089830e4b04f5f17d860261f473700597cd0a0c69623980160a096f23d7800a67742833588282002884a67442832b1864a6739af26849ad6019805a4a792aa49091ca54082826b086266b187365da4d631458d613d7d6f200299c62b899d91a5ce5e0c38b3e2d4892e33c89262b38696000851e3c3941a1f48b2a45a46972cf8b5224b8cf22b38ac63d98e5e0c38f5e1a580cd3d9d08e40746971a59a3a19e9b491a5c67e1a59a193d7cac630e919e3984f273028c062b38ad21e987aa20286453a5c5fa3a54f0f3d98d92a524e8f3a38e5e3bccb5a3adcb3e0c28e753a3cc022f98eb627485260008e7e3a38a9e2d6a5c245ca2a239d4eb72b48d66b358e753a3cc022f989c214f89c539dcc0a3018c022d68be6546941a2a8a2ea0d881865324e6300595dd397c07aa2d4df300597ed379c99661082567a680cd29bca6e5de8a7a54f4a6f29b8a5e54e44b712d9405265c6de2cd80cd1e1c7861e08995360c64a7a6a2722cd4d172b482528884d1396b83a51fecb5a2d48ad21fe4ccb2d18b4e02c4cc775081e67084c9f01b830531dcf721564b7f28ea4bd092c1129de854908bc806a9f40cf005974a09280165d296de0cb80168bc973631d975a40d822e5b9974a2df80e2b2d86125c39742b5280ce5cf4c770058f265d24b7f0058cc908bc01608b8c750e1d036327422f005974a0058d125d690ce0b38cc654ca2ea601970e17b8b7e5d0822e06583864c793260d8973a36193922fc8c0a3048d165578e9a5cf8a2e62488da09a942ea1497452dfc0160b398065c385ee4f68d81)) (q (ReplayFast.packedGroup 6 0x1b804503ac516a378bce8a88067095985d00ec25e00e82ce0b4985ea37403b097941a54682e261740071f480ee001825e00e8dca422908e013841e45a8772019854ea37985e02a84c5019c25e14582e60b88646019983e9a9406710887661dda9b267a81aa0f38115001c0ee00e8dca367908a425908e0138052145812aa47841e45a87721d98422001836e2868b762b3aa7265c8ee287a80ea9db854d001c4221078dca04780662f9800652a84463b898e9001c4222f98b76286819e1d98772001419f2dd80ae9e2983e63a40071728005019c7661dd87723728d9e1458066a9cad262dd8e0a2838a1a3c198ea17240671dc94aa43d8066520412b03b90964238766844811e14582560c68fcd03bc03a4229096423804e01487d2367916a03ba36a1889972001411f8a89419019d656153403b0f6908a423804e038803a108a35ead3aafea498df612e9f0100ed1524229096423804e01491460198d1e4e8832e1458d2e03b8a760f7841e0478a321888516153803a6178d669d88fae1ef403b00e8642849997232e80ea848411f0cb851629d862231a80e21538116095825e9bb8681045c0e26178d669d8a572841868103bd93e1dca36903ac19685e8e2a2ca40674518052454841e4229096423804e01940bf58b8a6a336406731a851601994aa65c82c250640674e885164338066ac5a8de4e8851602f8772a9c854e03a864238a985eb4f82d250640eb1458646843825e855941902fc0e21cf84ba7c0947ea35406731a99ea13d841660f99366058ace1908af28ce985e310404f1458116b22807a0c18116013806602f916e39c842102fd51a14da989019d08e1458116880ac8a01ea1c254681d2012801e013853614780e2355823e3de941a52da8fa01987660c0406703a80be019801672598ca51695bd02fddb676780ee704406700080e2005806602f40eb41a87d639840bf02f82fa1149d0611f95bd019c0ea04791aa46892a648180668229f8ab749f11019cae204a8066af797c65f2933a45f411704584ea0458dc20f641170f984c20138536147851601483823d88d2e44f91460e9908e4258dca1dd819e068aa7211786420ff8a0628289fe04580460b4837208a81da0c383b20e843ff38a8aba0ff85c9117ea7231a8ee21918032097a64d068c4c265897061c9419f31a84b2067863e65899326528d623b8924608f81c5067c25e2db8b5a14586461178e660688e2a06785c9117cb6e117809e011a8dea5683fe38a44b31458446a9c8b76286836e117c23207886e10e9c3a60e0c04e0e08421114dcfe730868a73c44231f48c050e0c516013915a45584221d9a62a2d28b72412a9ca8438312048404f1f4804e45c91663de851e188853650242ff19a83820bf404f145804e01eac8a1f4a91e0148002147908e425908a3678dca37098da3e9916a43d84522fc866a45187ad114c516636a8b600082fe0e08e0ab6c97990e0d60e253959a0ac42ffa2dac665b882a9048c36650640cb372a1c5016c4c2653404f14787d2013908e45986224ab404f14d800214780e20e08a723d580ea37bacbe483921648692064a9919646b918e01680ca7049dfe76d804e07fa1fe0489dee257896e1f09df1032c0e20008a721478f5614d838203a8c86032865a703804e11440cb515804e07f8122257896e25c945e1f09e0d016c0e21478f5614d838203a800229c85164e9805a1178c861a28656720a02e12a81fe0bfa20203284c20249f05117c0e214d8382016800229c851e3d580ea11794567e7a08e07f8122257896e1f0945d117c05a03a80e219c9f6671f845307f84190e0cc3a513436b12c8451014c05233b8cea3398cf211790964228db63698db214a8016174a8be038836a1cf8e962018e4e506436b14583821d987721de82d61c9854e0d09656a0e887e0da916a2f8a28a63a45d31458d1e45aa83ab5682a914ae2f211ae32650643831458381117c05211a845e45b446b0148f621f48421117eb4e0e9cf620e943831dca27215342c705b97e902ec01622440530388cea33c851632680ba8438c9201490964228db612e838211782c5114c4526be445f3e1873e11a9f02669acb90e0c0e21cf84ba3e19a5ab249f0251f82c72128016a2f9efa2b240530e98cf233a851632680ba8438cee3398c963248f7a3d88da66398dae014803211780e2132824e094826a1f491662c195aa90882c6632862a60c838222442c705b9675014c05203884ca1458c9a8438c9208fa26e9f4852a2ea9efa21fade22fc9166527845639d40533248516326a10e01482c513ac7d245942c7038873e67a8016390405303884ca1cf851689ba7d214a8baa6289592b7896228419166117937e64385d201484e902eccee33a8cf23268c9614580e27628dba19182c63d88da66398dae0389d8a097803a145aa721dd877a13287d24598c6a98a8b4a256831202e8699256cb4a2c699d63148c1a256aa368a694190b1c2c60e9c7d245c42c73268cf2) (ReplayFast.packedGroup 6 0x66a47a700087a51e8c0021e8483f000a0cd204c00272947d70009fad1f4c00283747bf000a0611ecc00281b47af0009ee91eac00279b479b0009fa91dec0027ca47770009bd91dcc0027ad476f0009ca11dac0027104767000a05d1cfc002742472f0009c5d1c9c0021ea471f00087991bbc0027d746e30009f3d1adc002714469b0009bf91a5c00275746830009f8119cc002721466b000a055196c0020cb88121e945771058575152c2ca0114547000854626b8549195c00215146370008c7d18bc36619b96f518ac0022cd46230519519181cc9232986ed177cdea22345d3826a0a63cca0ad15dd4e2598455b00087de1e64557ad78cb9154ce7e12c45375ac90c645943cb00083c914ac00241b451f0009185145d3c61c744eb000850612086d5132c8e62ae44bb0008d46731851215544b30008549129c8e6580448333a87b511cd2ba1d380cd003c57aa1586060038c6248e445f00096ad0dfc6b60df445379d865e7db44470008995108c0027a68575107c002156441300085510ffcbaa9dd8edd0f7c49651f9e31068c4a606843db38895190f3e22210443a797f83a397596790e0d8f694843730a898a20ac436b2d78d424ec435706785b10c4cca632696b22f7430f597862e1b343037ea96127ed42ff36d8d0d0bed7fa54883965f142ef19185020fd80450b1c016a7d42c34c28cb90a5ed3e300a55d0a4c946049420fa83ad7e6b88f1a6bb41ab3f8900632e416f05b8f3a615416f8338f367ea41531ab8355050cb7a03240077f080063cd8f228394007050a0e1000c0020019419038cdee120400305480061f4800205b80163ba80e2546a2f2a8d819e67d85b1067c3b268f95c657698c662040e33ba801603897de57892225f8874e1fca2f24808b9e0afa8064fba3769a5ac7105bc152001881a8e8935e0d982e23da951a617823d054c7d245a964a00587d245a917240f800600081520b9a35e546a11e14581920658e2a2ca851e70e84ce2b741531f480678e89169001c0160a4816e00087d2001a4d65a1969a55c8c2a1ec80665aaa2fe3ea8151019c292a3780021f480069358bb605b969a55c8c2a1ec915a40f969e06aa8be17e806660faafe28f8e9a0a5972606799765a38e3231e820e94c406717e80e205b96861ca969a1ec967e37587e221692824a4925e4caa44a8e38c560678a5224d8a3d001c7d20a491660198006a374067038816e1f482925a8875245991725a69056203ab0ead4ab6259f8a3ea378066a2f85de7e3829728e8a46225997606740670c1a1ea08fa622019aa8d0a4ed5a0b387d28e89165083cc2a22d8b2224b8c5621c912d06ac20e5c041a3723a87270a41170459881001c0e2005816e5a180065a8419f05b950505cc01659f415334a9701050cf2a83a412b0f885160f086d6136863643d400740c872a005812a455883e2e483965a78006541a39643a93aa2ef8bc23098c224b5968e5488baa050967ea929692991a3b5050c01662588be5a44007005812a455883e0e5969e2e4903241890ce1ca8bb2050967e1f8a4765488c4a8b0800602f8cda309a7c29fb93564c78faa355927eb78911693088723878b7e5a44143510943e40c855ea6f969229481424c09521050ca522ec8b9207490328b08cda309a7c29fb893e4d5931a4c78faa3ec8d5a4b5927eb7888722df897a3c6930627a89f246e88c2039817104ac01604a809a5a9412b40c872a00587ba3ee80de04a969e58bab862e48c2a2e2a7464eb93be361932a05495062978a465a39692050a5822178b462dba46e6114153005815267d968d054cb92005aa66259a7125a4885e9348ff904ad062047cf1645c400745c910e441887e21c8b1609aab7a0a5828a2ea800203887b2005816e0bb82c65a8968658b90322e4811e54189369d6800628f8cda309a7c24c7933249f92962df8f36216411f05b80161ec908243a928a309885a5a385ee051945259f41170ec920103bcac69bf40eb00c90d284940cb0a58291014c472724404f032a20100ed43a72240071cb962e5a196a28d380be5a38c264d5400300e8006013805214587d245c91661de87721dd87660008f7a3d8854ead3914e2d28b724129052538a9ca84390ca19a8946255803200998d6884815203a84c61a540eb118831263b941900ec7d200e40bb094a7d100ec00601491724598f62433803a141876a538914d00ec00645991723d890ce000804e014862215380ea98a876e00e941a145901a56aa8de2f3985d00ec622ad380e276290de09a803a5068baa02e403b0388f868f18622ad38c6a00e8dc6132acba39d40eb45094e21eb8c12432403b0389d8a8da8622ad385164338c6a000a3c600e8d9634e84ca39d403b0bf8cb9001c04e0148516038908e425908a0018f623db8dbe36394a600e9d8a0daa60e32e993e0bf806e153403b0018d8e3db8f62422909601380521dc8766a52854e00e80ea844941903ac772153876603a8c6e0db8b762bc80a60c48256)))) (q (q (q (ReplayFast.packedGroup 6 0x54682ce0c6805e0f6916d017c2da017951a00585e24d9954a56295360e5873a5478cb255082ce277a522afc9939178c0161789549017d51a005954a01785e30e5839a547405f56283da00582da03387524d98cb2550955640b90c25528396547832e0ad85e254f824229ba40a5c895463ea8c4a0174cb30f68016555902e5528b9243098c232c953e4fb8cb639845e3005954a0b695360e5951e0b380ce855a652b35826a03285e1278ca3229889e13d6c50614098893ccc5b61954e3738d980a1aa4ebb005969114bc12a206852e57947cf59787cd3a5c0165f04e83340844538bc4d63c2884937cdc3a133884935fc28a31180ca359a1bd146cbae1464be343e91652f1cac6002a1c52b2c0ee457ac61017cbe2017489f30aaaf630844ab12184aa7bd468b24a824119ae85247d868a61242db0b68d7e005940e0ed83960ec954e5a8861257a42db0b6866a0058aca5a889da22794692b2c0165a88aca503866a005972a090812a2918b8e37c87f22f1a9a22f58bc28c74bc74b592de4c693f2a0c8bc6a124def265884e8264d7f00597b9059ceda433aa2638e881613d85ce0598ded27dc942278e626090466b0058669261d0ce20584f61e98332393914ea72952a173ce3a205ab4e173466b0e695950b6c0163cc41670f8990212c415b282836d04ac166455881a90a812a00582da8bc976e1ce824248a90328e693aa49781661b5860a578815a0b8d69648841670b6801605997dd0b6c2da00581669088eb9056c76205642db455866a908881a04a8016090a4ae9d8819657083b257195da07bcd6a17b8d7e66e416719a8166436812a418941e04a906200590da20690ce48891728e88b720b882e60b6a35e5db8f5a07b87ba6178e2e03383f70fd841d059c166436abaa04a4167059866b0cb881a9379519059c016908866a0ec816519ae422005881a60d9a2907be42207b881a1f886690bbc4121958cfe3a0412b206a7628bc889e261881a40fa62a4568636064819685e8d2e1b5a9b2847818643383662d182ee04a9c3a2124987227ad5a54644bb99984b9227c0165f6a42256c4837206832e433adc2250964a2d58ad22b3966264e8ee2282889d09cce96212424309080165e5944a0e58f82541424309089e209cad5a20d4273005944a0ed953a51283962788016541827227dac521849782057a35a26149e3278944909cc01609c97893e1c3e213642735128396512950609c8f8300583b290895d109cd062005944a09c83b654e4273512883609c8f8218489e30059a3109cd44a20d8b9200589863e0834e2788f8640b97923eb977a630aa665c5931a601ac8609c925ea7381ee5d7860a0ae87ea1bf4faf43080163988faa3eba2f25d74faf40b944a2e48016ac893aa8c6839a32c97153e1c0165e54f8300d9505278c0165e1950668c80165e1a4223e0975e00597965bb80ce62e83065e0826a2784f83005a4225e5873a1fa946e27d97812b2c0165f683b20e595ea4f696a1218cd7229fa5b9212e8d6005884a0ec95beb5680165b488623eb96cd218cf864fc939221280160ec95be0b38f823f58aca5b68ea217b886285496b93ebc01621283b65498aca5b68f823f58fae5b098c267d96bd3ebc01621283b6a8d95253e1c0162b296da40b884a0ed95263e08fd61fc96c632c912a5b38ffe5b04f830e6a8d52b2e8d6005884a9088ac93dcc8561d94f6749d87c525cca7625c8775354eb461cb48df237844a3544f5f1ed8b193d5c5aa12c46470b582ca1914f330e597d93c9e75245790213c3c2d2883454f347a10e18a431385e854d09ed0f609e400300083110c0c0020c04ef3000911d05bc00205b4eeb0008f250d2c0020d24de70008de51b2c0021b246bb00086b90f0c0020f04c770008c7514ec00214e424b0008249285c0022854a130008a11360c002360459700085953adc00240e427300082713a3c00266d4bdf0008bdd39dc0023e04e730009899398c0029054c830008c81396c0025fc4e4f0009a01390c002521403f000803d38bc00264b4bd30008bd1388c002429456b0008569323c0023234b0f0008b0d2b6c0022b6433b000833937dc002918427f000827d37bc00267b4dd7000961d36ec0026274d630009629356c00246948030008801347c0027a646d700086d5326c0027784c870009c1531fc002b5e497f000897d31ec0024584c630008e2d310c00284c4c3b00094e930ac00266842b700082b5308c0026644c07000998d05ac00205a4be30008e592f3c002a7a484300088412efc0029a14b9f0009ebd2e2c0029ff4b7f0009ad12dec00265b4b47000984d2cdc0028f74b2b0009d952c6c0025264b170009b5d2c1c0027cb4af30009eb92b7c00282e4abb000a05929dc0027274a730009fa528fc0028314a1b0009f25283c00244549ff000a0c9265c002834496f0009fb5256c00272a4957000a0d9253c00281a49370009f3122fc00269748930009e9d21fc002807485f0009acd216c002) (ReplayFast.packedGroup 6 0x55c83b257b839e09081ee1a7ed5a0b6439f04a957a2948d1a5cb83b6017839655c83b257ba4da8b08aa209a839e5f3412b0ed805e67d839655c83b257b83b6017aa3655f97a61a7812a58698c2601972d1a7c39655c83b24f695ed125c4fe125469bb76994118bc9e6104458f598916d07cccc608481f26fc41e716382120799d59163dc0607c9c7915dc34e14bc1d2a3744ab2ec8241128ccf236382c359799160b0449712a84a212581924ab44a312883c2147c81617544b7934941912ac4b237e865601b84aa00c825616544ab195806e12583c26348816128c4b232b8ca24f2916a39284b1125c4b237e865aa37449313f84b111fc4da21281a306884b62758cde70c444300596850fcc01656e43df0f785610eaccaa57942c723982c628d81550d8dfce23c9fdd09bc0165c7421f4ff916eab48575086c0160ea41fb24b8241055c0165ec414f5ac8c4e28340e30e58cd9024ca9e090405744d9169003d0b6283400b3c5821a3da800e02481d20898aa62aa800a09084ce8728b063eb8ada015872e87c8699024c00e02484ce0874093003805e02480e209b821205386b5038c092086805e0038f761178f6a3c5815607e88e608480e1024c21a017800e3dd845e3da8f161cb87d61eb896e0d881561b8858e024436326883610ddc72e1db87d509bc00e08689a22a782422c18f6a3eb857a2b6895e3dd845e3c584de21983f20248cd228f40e31cb876a20486b632f80e107ec2428728ab22c18fae2768dea2b681fa1cb86b615e94a24c491f907ec9521c6858e1b8400f0868f761178f6a107800e017826e04bc21207e873d024cdea32f80924cb9d7e04b91ee44690624c58d26459426f01780631cb82061dd400f3c581d22a98aaa87282422c18fae015872e1dd8a7625c80620034057024826e1f5805629c426f15e84422bb421b086823e1358009086cf820178a1232383769ed8c8e14f845e3c5895e14883f208687d61eb879a4d686e1086c21a1de883e09b86ed0fcc72e1da881209b86b50ddc4ce017800a32341d77189d0e0759d510a6cf7645a4297542916908ac22a04841db0fc85a6048c1da01740eb2d393c6b2e409b0268f3a3c7896d026c09a1e640a75389165026cf222654073488839605c400b2128bd203a8122002821e2128496a4d807211f8f7a36e963e08e8146277837601198fe19b82d2029831a0b6809a3ae82962eca9de0a6ab710a5ccda0908a3612440eb0488c2208781462128072048847e002852203a8f7a36ea45654ba4420b6809a336a9e22f6a4d23ae829628595222ef8241087c05e00280ea3de821d11fc47e546421f08786c111fc00a212847e3de8bd111fc84a2f4862211fa5c6212807204c800a3c58f624dc823a506970a28981860d6985e2b484aa14b86321ab84a112acdbe363909642288e239944a34929165126d8f6506447f002849a3de884a04884b211f851d01cc00a0488072125ce2214784b23de847fb3282390d8c72e29c82161e68a9e3de824223c87d5002c362002951aa3782ce0c68dcd0d8c00a0178122117884a5f5805e17f8b0e1f58f1a0d8948a25b400b00280e90d8cf361cb848e1eb40eb2f48849002d5e62128122117800a0d8909603a847e147941a935adb2a26447f471869e0f28f22256847e24d40eb506831ab3580e90d8c00a35595e62128122ab482da3778296506916e45c90b60d88a0e3ea91f233a94e259887de5374363026962e3078c4e02f80161d7935652b42972ec941903ac2ca617400b03a8dde31b95e62128122117829601c8e86016800a04c8d3263da6ee0f28f3a124429703a884a04882962d3916e45c851e34e8cc28abac2237d83610a5c84a12584a22dc829614744a3212849603a93fe04884b2147acca0a5836e1c491429f3449722f885a125885d0a5cc6eb2e82e6b2195a103ad08e422909631b95e621281221179efa03a807233c970a04c98f60a583ca3ce8492089a44e1fe968262a44931d984aa72242971a78d3a50a82960028ee608e40eb21284b21478d82b328d3a03a849289b8c8629544931b786ce01b877e18b412338584a20488c6e212851ea419096423908a7be8d8203386de1b3806e200862e2b18706b2e41230488b0e017823a12885921248e16212851ea418d3a425a366506a622b35ac951dbc8f229c41233858122212951a388851e028a89a935a9051b0c79a085872d087c21e084876d048c492385822604882421b08ef28d98d3a2bc412338581222248af31478849224c22624a80a2a26a906a3ea4d6b219419048ce1601d84a2212851e028a89aa418d3a19b942a9358121128ce16126ce2221244933db849a1248849126ce161ea87d621284a21a044933db84923db8e162bc84ae2244493212849212687bd3ebc95a27f88f22554b071da8a1a23c8b053e0c92a3bc824132dcaaa0904cb3913995929bc8f209048cb0b480450f6c41eaa58655031c8ca090405f0f68016552805e03145e345795e5017e8de)) (q (ReplayFast.packedGroup 6 0x1078c7633987d92ced0468a193812cdc8be57948633c585fe35c8862132a5e23d34b0f0248e6e3df4b0739b92fd209d3c628f44273a88f4e3d28cbe389912642b859e4dd8425056c2e6209815ab64429f75eaa160a7458725085852bbc1461a14adb064a9c12adc4960f8aad10dbc1920db882a9504ab31bb8b752aad4c66884aa7221a8392a8c13e08a466b28ca9564c79332361929625488ea57985ee19a4a9f27586892a6cbaa032a2e12a5de767e386761e64a9327595e52a3c75240b8c26b4ba40a09a8a352a1c1320114a77051805d29bc19632c4a6739b95e5295c17a32c4a5334088ad28fc76a2dd4a3712a830928ac4aa7be436f20a81920db4a270318a29288c15e08a4a170b78a131aa80c609049e71db88862c449db090a9da24445870318a21074c1d216144cb07484c908fc1d22ad41bf07481bd070c1d207041c707481c5017c23e017423b08e805d23bc8ee01748eb23a805d275ccb60174147051805d25ccaa6017495b2a3805d254ca9a0174227089805d066c19a0174193064805d061c186017418b062805d063c18e0174197065805d05ec17a017413304c805d04fc13e0174183060805d05fc17e01749371df8f5924ccb5e67c492f7008689114c4521e644eb13a863524ac01668f40d300580d1053ce7e0534607181a63d249cb8641e40130048659248cb863ed491f39f8c391b0cbe61b0457339f8571239c8e62ee48a323988a122bc8e622b48a723988a5246c8e6377424324c8241245c92209049132498241243ca86090490b2a48241241c91609048872218241222c88a09048ef2a8824123aca9609048e32468241235c90a09048d32418241233cdc609048bf36f8241224cda2090486f3648241219cdaa090485b3668241204cdb209047cf24782411e3c90e090477724482411dbcba2090476b23482411bbc8ce09046ab2eb8241193c01657644c30059765127c01657c449b0059775121c01650f4473005946111bc016510445b0059465113ccae591442b160a4fd106cb3639643bf2358ef5039c4f61c9409702583be039917646884190eadea61939e910cfcbda011432759c88490c4d0da38f42df3728241014c49e0149c361219ead014c46e01442830a084590a7c6b604a41ff00d82d907ac15e64341d79038311003cc4e39f800d05bc1d605b81ea07f9cb905bdbde0779bfd042d6b24f28a0d03fc16e11740ab020a1ca02a810a4d08dc61308da29778fe24f28d0a32e900e3fc974e0a785229fd833e24280fe2e88bc6b678b760b7924a8a387a50b7cc125e683323869622a5f913e63f818a1e740ff342974e2f1ad9e03f8082126429f977810a87280aa4d08d0a3688fe24f2993e104410b02a8082342a7f6872810a880a59e3718da25ac8a0e394878e020a202967a1ca3718d0a977ad9e9fd833e2e88bc61bba17d042e5de0208d0a9fd844e02a87c28728ba22f186ae0a78a0e14f81e20428eb6366886d042ca0e39a83e26c993c2027810a0a3429f87280aa34290be42d90ba5ac98e6366916d096cf3a3c79f9902acd0a97780829fda1ca2e8876a0cf8bc61dd9342403910243e84d602aa27624caa6a06a825a0a7a1760b78f7e57942df2d7979a382429f2e889322d780fe3b0aa6a8be963610a82de38283260a781ce08e42df3df8caa11c425b1048e0e048cf7e0ea40ab1dd934213590fa440a5de4038d0a020a7f68728ba21da833e2f189061f380aa1db963610e843606a825a2dda49a2fdad9e3868aaa14886aa048425b2d993c60b780fe1c640ab4408d463da81aab678e0e382a25610480f609680aa011476f44082ae1db95e5200d15657947cf13591024038ba21da8d4a06a87ce455913e415963657982af82882ae3c88f3682947cf1358b6243e91022e8916e3b28aaa0a7822a1aa84111ddcd0a97780829fda1ca2e8876a1dd87ce28396b23528e2d1f3ce5239a878f538916d1ddc082977a1ca342a7f60cf844e1dd90fe2e8876a39aad9e1e38ba289d886e1aba7a1078c1e208cc232017478f39aa5de0208d0a9fd844e8728ba21da8906895824e1e3809e04280451e3c53e08a47772e8876a28390b65aca27645b876f2aa95191dacff23ad90990cfc33e0c1471b104941608a471731a90522dd410b5e8810a1c1433f977a1ca2e8adb20cf471308482066fa4707b6791990cfe5de032a1ca8548b661c190c208a81020cf47070208d0a9fda15e14f8c41067c016067427709da3511bbc27611346cf43f92fd1b0cc022f189c10d8c92a09086c21b3836271a46cf23a88f671946c324a82427f79c6e23b9fd11add15e0b6462729e8a662fe461374e9be674f892a29b439f203839d04ac01604a439f415ab4e189966645c8e0e1e38716aa387ce348412b04a97dd07bcc5a53c8b3904ac3b20e583b657b9572017812a5e981ee5cba422184961a630957d07bc39655c83b260195ed04ac39655c83b257b98060e595720ec95ee0ed805e04a861255f412b04a972e55e8396) (ReplayFast.packedGroup 6 0x4b5ad9e0ba8c4e43e810e0f98e7e073a2862ea844e274893a0bea556a5581551a6cc4e39fa29a53884a6b6e44ff13f94e2287464757982da35a8b9a3138e7e13990764ea93ba4b58de227a88ba23e8872274893a288a555156ce7e0a28522313855a27489462508bf698e82ea55d8d065a2869a02484aa191958e32e916e3e38a3e1c1c22a28781c11a6c28a148855a39f8c4e27489421a68d56132915608a8e3613546eb0ed81551a6c28a148855a39f8c4e27489421328f7a199c712746455b0f9828a14895763418e7e156869a22b8af60f9852239f86651a6c776199d68a185e61e0c282ca1c6455b260828a14882ea55d8c4e2c284a689482aa0248776234824e09491320c6916d113c4aa2ea88ad10dd4262dd408f10d8d1e0238d590a2c28a55d44371f59ff61999f710a2ce7e3588706185968a1a680ce1548d0610d95865ac901e3e380ee11386160f98faa0a280b628c898a1568a8a1ba9a3616546eb0b68b9a0ed815648088ba27ba99a58b455b15483e631396b23b780ce18584360a280b639f95e6b679e2a132855a62b469b113855234184360a283e622b861602d8c4e39f90fa423915e42184ca579894227480ce5a2936a3b78d662b4a3fe156ca0602e81f5113c6161138bb65a2444f154843634195865ac84360a28b422cf8e7e10498ae02e8306239443710d8baa1a6443739f8436b7889a210444373138ac60a2855202d8d063fc869a1c1813a2688b1203282d210d87463de9e2ab678d3510dd0fa0328e7e31386ea0338ff2154aa563f88ac610f843606a856e1138f0e1568b7a6cb47471548e7e31386ea135aa55113d05e44f844d1c1ce7e104469b5a28615198ddf680386621ef461739f8146104428b23b80921858aa645bad9e5a2876e221ade243e855231389e68688ac639f828a19181aa113894644f89d228f8d65191c6ee22481f918ec00e45b461718588ee15480b63138e7e2b9924a304833204982b2011a61e5a2420f09382b102dc0b6083861712a968a23b420f55d90fa02d80920838552191869a1858b7e62baa72052863a359876a24d8cea07e469b0838e7e107425f09793c67764647083855255d80b6024890e3e588862228d0226088d240790861918936a9c464745485521408c4e399a56a13d877e16082020869b85083c0b655d8c4e39f820e0ba869a04989d2191aa5622188d22ff82628679dda2ce97991a6c20e0ba957634180b60248f963138982251894a32e86ee1a6908e07e469b45ba19e1c5a7b22c493c6b2946470ba957643e80b62438c4e39f81262748c1aa95890631b8e7e10484d653982290bacc4e39f8c022f189d1083d57643e80b602495e62438e7e04e814a2628616191a19e454908e2df98ae2b4820e0ba879d185c14a04e8c0a2ff82627768d66b76882502dd5763138e7e1858c120989dda0cd87921e08552049aa565e684361a6861655d87921548c1632a8e7e4578f6a867841226880b5185d0c255d861626084a61c1919a31b92ad1c1d57634088ae0208e41191cff21c146171d18caa55d8f9628c8c4e1918ac63fc90062c484eeb67aca6466ab7a644893a18546471d18caa55d8f963138e7e2b282aab2983423608152191adda27485523008bf6250877ea27914e935916d2b2c74655d8c4e39f8aca3fb8da2300aa72274814a24d8eea4ab4da355d874639fadc21328146368841136ac4f61e74da34ab8f96366c77e2d14d7b39f8b17051841d2b2c0ce5799576b6782da9d495868678d6a1208d9a68b8b161a39a711d1ccaa55d897235e8ac63008acaa9c87460d0a2e25a24d7b3da915e25c957639f82da02da19e10798ae31b82a300da8b102dcf963138e7e4018b1239c8256b2982a218180b664fab5d32ad5763e58a323138b3e2d0909243e8da24078baa32a82628748c3eb70893a32e86165a28971185c0ce13982da3ea95e645b8d6a41d93aa4b589ea38e861527ac1560ec864d185c01657988ba27a86163a983b24884cab00595764248f96368901e2bd80ce2ea84e60b690fa2d08b3e3ea8a323139dda36a98aeb70968a25c8caa579916e35aab4e41d8e9a4ea93ba4b593923d393b635e4dab55d9dda4248f96368901e2bd8b4a3138e7e30487921e089d2154814a359a1eaa954da355d90fa2d08b3e34185521e48d9b39f98ae1074b2b35c8d761adc6b657947d32ca87d2787868e7b74d932058e4d360d7fe0398806b294d4b8578305026c09a1174d272338f850fdc13e0fd48a797788a604f841d348cbae2294d1b64e8585337c2de5c04cc70b48319330e44232febf20114cb70518231232c8ca0c54cb32fa8c0e2834a3f0b48a3d32ace7e05199ad323c8b607e4c87064a4a931dc8ee29d4c5b10d996129eca7a0554c3b1bb8241308c0763184c1f3128a0e3f8993d2f4c99e22a4bbf34b87d9103d22210392012eec7ba0334bb322a8baf04f805d2e8c19608e4b8712c89ba1954b6323395e5082c20a01740fb03ea8a5254c9525794b4f))) (q (q (ReplayFast.packedGroup 6 0x31b81c605899fd02ece7e02d80e6048814a051810a313800e45581aa29480ba9ac8f1102ed0fa048915e13d96525a287261c7859602e85c616f8cca98740e7052810a00380b639f8cea5ac8f62097828a12081aa22b9346039428b39fab8d097c25e003915e0b682a2051425f33a96b2003915e03b814a04e81460428c4e03380b639f8c6e63d832e844838230fa3fe3d7877e0708c1e148911264a82532938a7907dc1562aa9201042c00e313810a21988ce5ac825a051814a5a284aa072cede0c54127669a2a9042c00e02d8e7e04281223b181aa39f80b6048812615485aa37c4127049814a0518e7e02d90fa31386c25a284aa3b7868a09089922d78c1a02e8309049c00e02d8e7e18b81e1042c00e39f80b6049812231391563c4810a990412700380b63138e7e0978f25042c14a00382b69ac979a0cb888644492ad003c0b639f95e604982da05d81f618081ca048ad1a18e810a0038552107a17a8af813a161883606e90aa37c410b39f80b6072812235095e604982da05d8602b468c4e56188862798afa245400f39f80b6072812207d8252000cc4e000800e8008109094c0b657981260b681760728602b468c4e39f825206a825f221a58d094ce7e02d81ca04881f60498c4e9d4a19e3c18f0292d9146143420f12a8315072c28a579817618080ce02d8e7e09781ca2248d2e29f809a61e81ad072c0ce0a2820e579817607d86020978d5a0fa80b639f86c214e8126313814e5ac81ca9d482b23e2825246da3fe15b8f0606b425f0a2820e0fa817604995e602d825e29f889205381ca867425f08395e605d8602033812602d879a7e384e615b867e7faa19e18181c9083ce7e0a2853a579817618080ce04980b6313841e083813a29f8c426b684526b7879a79d8cea3e5825e1a39e2a4078d362be9dbd083c12607d8c4e39f8c4233a80ee3ea8552137828a14e8d5605d80ce02d8892b6781ca9d4901e1ed8f8e0a488d6159820e05a42930b695e62709346106894210a87de17c856ead384fd072cc4e39f81aa072a58d0a2c1260b680ce57980b63138e7e212875631091f206b425b02d8e7e1a18237880841d07dc12618e8e7e22781260b680ce1d48e7e05d81260b695e602d8c4e07d89c2250894608d81ae33a8d2e4b887b63644237579868a180ad1907dce7e57980b685d8e7e14e812634080ee05d80ce57980b639f81ae34b9e2a072ad9e23888d69d4901e1ed8f8e2dd820e1808d5906beaa2096aaba7e3417702d8a75049c0b605d81ae8de95763fb812607d968a31d41f75a28e7e2bb853a22b412705d81ae55d8fee8de80b64548c4e39f936a2ed82363008bf63038c1225089462528c9a64581263138e7e0f980460b281f508dc57207ced3a35941af3138e7e31081ae052a8b602d91523138e7e3fc90fa424908642380ba083a3fe07c89c22fd81f72dd893204841f326484a63068b5e09041af02d8e7e247868615c8f8a0aa911201f8c022fd894632c8bb6011958e42184a60b28ab105dc0ce02d91523138e7e05d81ae247868692d8f8a444a20201f8046154825608d41af3138e7e3108176052a8b603391523138ff243eaaf60d080ba154a3fe08d417721280ce02d91525798c4e39f81761a186ce92da202326855236a874a13d821a174417702d8e7e049aaf688094b22f7412703380b64548e7e154862a42381223aa8df102dce7e02d828a55d8faa033817621281f257981ae8688126454908e07d8eaa3c2412705d884a0a295763ea80ce07c81ae14895e60b6875635b8c4e39faa5604989420a48022007a1a234180b645b94e21c188ee246866106bce7e107957605d884a1a68d7a0ba82da57980ce1d58faaacc93ba37891c24e481aeb6790fa02d8c4e052898a0d28c1a02e8252b1983fe2be8d66132916e1da87168ab847d06bd5e617f8a3224380c20be8b9a04681ae21842eb35e817621280ce55d828a02d915257985fe42382362438b2a2e2423713d84fd07cc09225c8a8a45782da08d86e905dcc4e0ba864625c8e421b28176b79968905dc6ca02d82ea39f864614e834a3de957643e8e422a28972156828a5a28afa2b58e7e107813a14e8c4e45584662578ede03284ceac6817638d843e02b92a207ca522a388b764f882026dc46cb02d82ea39f853a0d2957643e841e1b280ba2df98ad0d2c0cea2d834917cd0764ea921e0ed815617c92211a6c0ce02d81690f4e4d20f4464715695760ba80b63138e7e107853a04e898ab6790fa033816aa2d8c1a02e8142b19455b55d82ea42384d913fc21a1e78b9d0becc4e39f84ca129a6890bac0ce55d828a02d8c4e39f852234182ea0f9855a23b895a25c95e60be8ff222b89d298e8bf62519092423958e135a18210f8d4e07d824e01142fb28c95763ea80ce0a2852215688ee256897219195e60b68d6a02d916e0be9076567856d0bec55a25c916e02d86d655d828a1488d0615688ee28c8faa033895a25c864645b869a08a84fe05793be4ca93aa) (ReplayFast.packedGroup 6 0x342851a418839e04a80ce88084662f18f163de8f6a135909a2dc81aa1ef86821ec894e3f1a2324c3923e035869653e80ee435410f0208d0a22aa35622b41070208d0a03f839e02e8152146a2022f1941a0b9810e31b81062dd88aa23441f331e850224d880e145415345c91663da90ce9689419043d0464159165041c2e631b968a23b8972256917245aadda14690ee316843502ec0ba03f81060c6918a0c140bb03fa20204184e202e89a22678d0a020844e0438092370841222b9952a7b850a050410f03fa20204184e202e899a268899e0e78bc6153804e104a9ee45aa91e433810e050410703f839e45c80fe0e7812a03382da3ee84e202e89a22678d0a020844e25c809222b86162c29d1e08482066fb40bb1388d0a02080ba22b81f2041a3d635f844eb6c40bb03f839e0f3a20202e88ce45c40bb03f84e222183ce07c80ba0418d0a020844e0e782421da91722c391663afa36a45181528b88c810f3c106342808211380fe88083ce0b78cde2da82410f3c4e207c8106342808211388ae8f5adb235f41f304184e203f8d0a020844e0e7a2022f1853e39b8e5626c898e07c88ae8f59172645854ea47916a078a28643397a230641f345c99163374107342808211380fe0e78bc6041853e07c901a22b804e4daaac20908f920788b5e62497a20f341f3138810626389b239b808203f839e2f18b0a07ca61245aa8d2433979a30641f303f839e45c410703f839e07ca2b640692ca1388d0a020844e987810604e83d1041d252041848107cc0fe1388082342843a22b84a63118fda98481f2156443b03fa202342808211382de10e455b02e89ce2518cb9153e29645a44e303fa202342808211388aa988839e04a80ce13882da15b8fba0c1a15e14ac7ba1ec44e30b78d2a35297010e7c0b602a42a724295e503fc3ee977a4920fb83e214a884a0a9968a03f42a702a8d0a02088aa977875a1cc98820a988be0e7916903fd41a0fb80aa0f8852a342808297788aa03f84e21f0916a0fba5de4008d0a02088aa1dba291138c3e20ad80fe579884a17e84e24469169138d5e61388a6a7e344e36c9827640f9f8e13c80c6065886a13840ff22f82a6456892a212941a45689d604a811614e80fe0ec87fe48840ff09e80fe005453b064823914ac3ee9778d0a02a91724598fea3af935e506402f00b8a55143e1a21aca50513fd09a2358b75134dfee1f590e27fd44cf63e8e61120d5aa01144531da833d10eebda09040a764580a5041c41204181e10fbc43a2778bc66c983ee114833604e85028888411114cd0a020844e232443b5a2843a0fb9b260208d0a2f18cb623b899a26088ae306832e5e6941a0208d0a11382d2850443b0fb843a29d89de342808211388ee26688ae186a14110ec3ee6c98bc629d899a260944630644031b594190fbcd0a52984021bb90c2433808210e83ee21b9166146824110fca82296815510ec40243090ce0249169100cbee0f8808234288ae21283ee10080c210e90020e0875e0b6443b806968910acd5271c440305189722c143ef43090ce45a4383716885219c43571d480cd005c0160d5434b005921109cc01609c43430058c7104dc01604d43170058b950bec01660842eb005861d0adc01616c42a300597110a5c0165eb429300597c50a2c016571427b00595e109dc0165f8425f0059475096c01651c423f0c0883e3ca8995003c23e00380b61b94163044a77a104410b0a5917103fc8be2428a11003d172003823d03bcf7600285a610440e70fa841d02ec0b603995e604a80ce03ba63e02e8d9e1ee80fd03bc0e6579810a52c934627280ee033814a03f8162148872685d867e19eaae608dc2560dc410b04280ef34b80ed06ac0ce1ee8129042c12203980b632481aa02e83e608d8d421b08ca6328917245a827a042871622b8c4609d42374cf9171058c0b604a80ce10780fe051860205883ed06ac0ba03384d2329843a15340bb02e8c92052840221280ee34b8d4670e4163438869279f40ef02d812a03380e657987ba02640e73298c9202d80e60488ebe3b48d3e350916603b89ca10780ba4cf80821b0810a22b8c462738bf62528b7639993c620b982637540ef32480ce40480e60488ed235180ee3298ebe3288969042c0b61aa891622193cd03bc0b6603812a21287ba14a40e732980b63638d963d8a63e45980ba4dcab4e1ae40bb08d89c902dc00e02e80e602d8d9609640b702d8e7e048800e02d80ba039915e39f857232c95861a18af6247889a2528c0234f8d4239992ad039c0b600380ba404915e3138e7e03980ee27088865618c4103bc0ba02d800e40480e61bb886e4578e7e32c8992561876e24540e700380b602e8e7e0528146324915e3139156094957656180ee2f8968a3b78baa03981223658d3a34d93726628849039ced234f8d420398b7502ed57602d8e7e04280ba1a1857225181aa294808210740bb042800e4578c4e02d8e7e02e8c9625180ee27084a6a6692ad039c016)) (q (ReplayFast.packedGroup 6 0x433822a25881023d1403308f80320518a7623b812a03f8d2e08785462d385aa131421f08f812a03f8e9a0518d5629d8972579895a23b8a3233c8bbe0f880ce09384123878f424e6932aa0a81561ee88ba087a535093c23e04a80fe00c814616d822908fca76035814625c88ee3a3817639f8ff610783e224640ff00c814603f8c2907accc633040ff4368a760a6803205186f500cca7625c803239f917229d895a25c803238795e63558a3223b8e7e04a80fe07a8126a0a93264e48f420868c6a09c8e56339991636790f62b381aa431908e3d187823e941eb04a8f524e1939a4b5a31a4caa82a4888156b0592b6292962e07a8275023c6d2033403300c8a7603581464ba895a25c88ee1078412499808e0f8891a4238bde1b4877e042408f29d8972256814610492661078cf200c80d64ba8d5623b8176033917230b823e09c87da329aac2042877e023423f10784124998cf2367916a042908e1dfa36a64f403329d897208f8b16099917201eac8a3978a76035895a23b8d9e4239096422a91e0dc80320938435099ca7625c895a051823e2c58412499807a33c88ee0f8891a1f68d3229d8146104897245a85028d7941a2778cc6011423f29d80d60518e8e05d86c6107421f2f09979081ce6e03a41db0f88bb9049c5ee48840ff34ba40d03dc4aa24440ef1ac850e099941903ac0ee27240b327d8155014c0f611980d605a804e125820603f80b288488aa2b180520768cba07881262d980ea13ea90612c41272b1846604941db11988d6238804e125998a8ac84b232e853613e81da2dd80a63e3a7f628341db6628b724f181da28f8549076c4661a983de0e0405308180d605a80b28848ac622a80fe03d84660138d3a21b998a579916e48d821e45c913aac981da9fd83fe1a99e3a0148f2e15840b303f80f611980d605a804e02c8dda2468d3a4048e6e1078146043c25278e40b30138b8613e80fe08180f611980d605a849623888d602c810e3748cba39b841e051899226d85365a28ede08f8c6e14b423f2dd8c1a0298f8e37d410f23588e20138b8603f820603d8466035816a34e886e579916e087917244e81da313810d02cc4662d68ad22b3804632e844a02c886e16b821d03fc04e03f8206035816a14680f6013849688488aa2b1885a08f991632e8fda111885a119804e12599a613facba03a830e0b583c508fc206035816a22a88be579a2122b1851a03d804e662908a4239e3a13f8446093873613c420703d8466035816a013807601f841e0768f6e087908e11141f321b95e5043c82213e85ae04387fa1c58ede1a981ad03dc0f601384c621241e33e38f9e10841db035804e107810e195416f9348045043c53216b81e103fc4f62e140f701380d604380fe03d85ba035804e04385a2035804e195816e14b813105bcb86a428655043c07619585a607840ff03d804e04384f603f85d612d866d043c04e30140f707680d605a804e125884a10c8cba05b85a21958b8607c813203d8f9208140f716e85a2195807605a8b8622a8a2603f843232e8ace31b810e03d420710c8cba3e8842107cc076035a8a614e416f035804e439807619585a605b8231076c1da10c8849076c7de035816a013849632e884a10b84f61c794a61908c2219541ab538847505accfa33b812103dc076a2980f6af341531df84b1043cafe2c08445041c70a10840ff12c88b219540fb0768655035c02624180af013847d009c04e390802601380ae01d8f76107401700582b605592220de827502bc0fa0138e8222a402700982da03e804e5798d6a02b80fe22aa4f634080d502bc04e390807601380ae10740d71f4810d02be8ea01d80d600980fa0138cfa22880ae08a8ac63128a0a2809102312a3522d2858d035c04e04180d5043c6de0334027013802604380d703584b1043c026013810701d8655009c0fa01380fe0438d0222a88a200990023f681061e59dda3668469043c0fa0138445041c16a03390021b640ff0138e4103ec04e03e859211f40fb01f80d603bc04e10740d733e8bd102ec41e12c807603e40af22a80760f6408308f83023cf8f2e255404f02e968a02e80d601380fe880839e45a810e69880ee37084d60418082342851a2f1814697788aa0908b6e2da8b5e02b84fe2bf979a0da410f03580ba043404f0208d0a03b80d602e80fe880915a40f95e6013908e07c942285d810f14f81075a2805d013c0ee0208d0a14680fe880903e4338c6a03580ba426a59e0138c46a7b968a9e7a7a20518d168da855903bc0fe02e839e342916603ba1de10040ef03384e60b6812a0338fba14a40d703f839e04a80ce02e810650880d60b691724598fba3da852a433839e4e5941245340d72f180fe88080ba0208d0a14680d6423941a31b90865a284d63bf80ee63d8e663538a6e43c40ef04c817a08a40d702e941a0208d0a14680ba03f839e8808bc631b80d645a90ce40f909a96782de26689823a4810d035cc6e02e80fe04194220e08082) (ReplayFast.packedGroup 6 0x5dc0fe02d817624381be57d847506fc00e03f884a05d890e35c803217d898a6b8a99a14b417700c800e03f884a13589aa05284ae12a8176076821e42d81c903fc0fe06f811e00c852e00cad5a5a241bf00380fe052813a00c837207d84e2033812a0c18142444a7d20b2831a0b6901a3ee94d6079856e070881e06f40ff0c4803203f85ea0ed92210c4c00e02d89ae0f889aa3108ff604b8fe619290da11980d600c895e133821e13484ae3b884e613e9e821ea9e7e37a8cd20c48f664db44fb33883ba47791e649d918e1178e3e37a87c625b44e77f59e727f6832233585dd134c00e26b89aa31090fa05284d21f381ca138c62200344d75a28031134cf8602d44cf02d81f70f8833e13641a70ed827607d922103fc0fe0cf84d103fc00e26b80b60f8849206980fe13344d300389ae02d83e212480d697998fa3439515133c00e26b80b60f8849297981a503fc0fe22441a73c581a5039cf1603940633c58061040cf16040420708195e5075cf1607540573c58055132cf1615344bf13395e512ecf16163429f0a795e5000cf1600044b73c58ab512bcf1613244a33c5a8e9125cd26579448340495e5086cf16086447b3c59e2911dcf16246446b21995e5024c09257944532a795e5113c4a257942ef3c582ed002c00a579444b3c58e05059c166579405b3c58059091c246579443b69895e510dd17a57942fb3c582f910ccf16621433b0ce95e510bcf16651441739195e50bacf160ba44133c5a2ad100cf1680043ff3c58c890fecf1616043f7ac795e50f7cf16b4d43db95f95e50f4cf16aa443cf3c5a71d0f1e12e579439f3c5a1790dcca8a579436f3c5879d0dad15a579433f3de95e50cccf62579430f3b695e50c0ced657942ff37095e50b9cd9657942b336395e50abcf163c0429b36b95e509ccda657942673db95e5093cf1645a421f3c5916d06ac31ab6c854903fc07a3de884a00c84ca03f8db600c968a003807a212814a26a813a06c8bb60118ad20b2833258e40ff0038f7a00c84ca26281aa78a8cf203f41ab06a83bd069c0b60f8800e26b80d663e863a0bf814d039d0da039917101ec07a05d8f7a01e817602d9b2600c800e5a2846605295e617f821e03084ca24699962ed908a2f68d6606982d23c3aaf9087c07a00380325a284aa02d8bdab6c8d65076c0b63fd885a204814d05dc0b600c968a035817657981da35c8d6e12a81fa0b68b6a3fd9701076c032003968a052813a035a5ca12a845207e417700c80920308b2a17d9c6d01ec03200380675a289ae052813a04a806602480c201e8d5635d82da05d84ae0e041772ed8466666999610a908611f8f0aabd8f0e0cf407b03085f63de9c6d019d17200c800e5a28466052813a01880662ed847e868aaf6987833d019c06201e8031018c032003968a2ed95e617f812a26b814a26a80e603088121e3885a423916a4318ede0198061039d08e10a406731f9ae9018cc6aa64400f00c800e024806239e80e621280c210783fa34180b604a85f610a400f0188032579800e1808e7a10783ea33c83fa341884a02d8d721348129003c0660188e7a324800e1448411003c0d605d890e019806200c8986071881a8d7847a003900a3a34067035806239e9626019803104bd00a02d40675a28bca14b4063019803204b8061019c24e019884a00c968a14b821e04a826639b81da10742671328a29093c0325a2852e0b3821e2a2831a45c40fb6928cbd019c0325a2852e0b3821e03e809201940fb08780fa2a2916a00c823f5a2a42214b40fb00c852e08780fa03584ca39b962608f915a4a682da0ed922212f920108fd68a14b82ce0c69165087c0d600c8e7e02d821e05d80923de841e0f8884a2ca8665087c0b60358e8e3f98e7e5899b266898c3e32e92eab708c4e98e803245594e213286ee5a295fe12a8e6614b409f8e8964a02781c106dc52e00c41ab06d852d05dd16a45b80b63fd8e8d051e44259b84fa011410b00881c103fc4f615140fb00c80ef0e6852d01ec54e5a2403300c8a7625c95e623b807a05d8e7e31381460359626274a63a3a389464028ff63f998fa0b6916e35a80ee10783e209c810903bd05210583f610788de01183e203b407b03f814606a8a7625c807a087917101ec1aa03f836e506814606a80fe00c8a7625c80fa01e917103ec0fa37c421f08a81923cc807a50641ab29d897245a40ff29d897245a80fe29d895a25c854600c814608a8df212e935e53940ff00c8a7625c95e623b80fe09c884a35c810b1f5884e7e440ff29d897245c83e201e8a7625c895a43380fe05184120428e2a506881a2d1410b433810a1df8401040d0ce57984d6539a18296894220ab40ff29d89ae08a8cfe433807a31a83e639580fe29d803225c966a1358f46999941a0d6810903fca7639589a626790ce31a80322568972b188f46040ac664058ca638a81aa0d6a8a2135407b40f8c6a00c8a7623b831a5c0a5ae2edadb20c182ca129807a1b18d660ac8046))))) (q (q (q (ReplayFast.packedGroup 6 0x39940e73118032b55968902dc0320048002132968902cc002047409b01e8012003803224b86120778361024c0120038361007c01e042407b004807a04e814a00c852e63d80921368df2522a521024c09a003803214b8092299814a202832e013852252c872602c86aeb29823502cc09a00c852e5a2813a05298f601e9146000a2a24594093024809b04e814a06d98f6844409301e8002022d146093407b004800e00c812229989ba019c6020d840630f28849014c3ae09e403b31a824d004c03214b803a299805200e800e004848233c94a60cb808a944809223683f6359852201986421c9405300e8332004803a299841e000800e9448b6a236a35e459908e3798d65004c03a022801202480020038a6608194b2014852218dab5e10e91661139371014c06200e803202280120948a6600084b20148506033807a0ac82c1024c32e31b8002003804e0818b8626489b614198b20ac8079004c08a018832e00e800e33c827233a8ce60a68cee1088de611194b2272806e00480020038032054916633380e5022c03a0cc406300e80620cc8bee00e846a07c808a1058065022c03a11a8b360008cae01ed166029a35d018c03a0cc803a11a8b3607c80020189165019d93e15540630cb8c6e8d78b56412991100ec066018803a01e8002093407b00c8efa10f406300c803a29f800e018858610f4063019806200c807a0db8636071407b00c8066018803a29f8a82003807a022858a4d1804e2e1408b0cd80320cb81ba30280660fe803a29f8842452a28612a941901ec0c605783fa34b8e9a003807a10082ae16283fe1128b1a09f84ee0228e0a1b084b1022c7de00c8602000812a3558be6488829209d92b624893f20b692260b786aa167884a1c2840d01ec03218d852d019c06600e406b003804e14989c9018c06200c86020038209018c4f6140850600c803a29f8002003814a14c852204a86020198d2e0ab839e161806206e80a213191f20858429018c03200e8a7e0038062346406700c8a7e2968a8200380b1018c6d613a82561114053000800e19280521d9877239d865233a908e877887d014c64a000800e0189ea61a4865e827805280240631928002003867639d83aa014ccea018403b0038032014803a1808a9500ec05200e800e00c853e013852260b8cf252c872672282121928002003879a7e3867e7fa8063423a1dd014c00200e812a052800e00c80ce014853e013852260b83e252c872621286be17f9fea1e690e27f8405300e8d5600c805201884b21808e1e0339b26000812a003895e6b6879a79d9f8e7f38f523388b1e01aa65e4e291e236189be220883230d8b827ef878656b4063000812a003803225785327b186021e69e767f89fce4388b1e01aa65e7fa91e24238cea26f847a2208ad63a2405300e80ce6c9800e00c89b62648b861809ada1e69f8e1e288327ef403b003803a00c400339f8c4e02d800e0008052048806228394b20fb8f5637c406339f800e0148122000806202d8ff662d821d014c00201880b60148d2e0198ff612d98f9019ce7e313800e2839182053405300080620038e7e02d8c4e00c80522708cb22508ff60b6808a019884a11d85fe10f80b61928e7e003895e7b19e769979fcd019c00e02d8e7e0188c4e0008052270894632c98fa3fd82da0228032119889229f86020038e7e7b180b619290da25784e67f89fe679d8dea22383b9000c0620038e7e02d864a436803218080660008d2e02695763fd82da02287c649c91da01e84662248a7e7f8832279d407b55d80b60038e7e01880660008d2e3fd807a0b6408b0f8807b212875e06b400339f8c4e31080620038032180800201980b61928ff604b841211e84660f889f6087843e14b968a79d9c6a10b82f280e808a9a94003019806202d80023fd841263e83e20f040670188e7e31380b60038122019800263e89460f083ee270406739f800e048806200c860201e836e0199152b4682d901ec06239f8c4e02d8eee3108ff608740673508d3e0038e7e03a806200c860204e80b657f843e14b9ada5a284aa399406339f80b657f8c4e00c806217d884a0f88c4201984d9018c00e39f80b6018807a024849203f84be46096b103fc00e00c82e634e81f212080e70438849024c00e39f80ea02d95fe31383ee0f8852260b89c252c8cb21af872501ec0620038e7e03a880202d95fe6c98c4e00c807a0fb83e260b968a1b089c252c83c63b7947a32c98fa1af8d3234e81f21c881a501ec06239f880231380b600c8c420cc900e43e833a01e98fa07c852e0f581a501ec506154406704b80b64038e7e313800e0b98b6263e88ae963406302d8f8621280b600383620fb81a1003c03203f884a17d8062024800e1788b2a0b6875e0cf9f91003c03200380fe0198849018c0fe212817601e8062047407b00c80fe212807a05d80e60938c6a13584ae12a80d607e8b6e2da8b525688f09039c00e05d812a00c80fe21285f626b890e0308d720399c6d) (ReplayFast.packedGroup 6 0x358fbe3f0934a49e87c629c4047000803e00382762fe800a4fa93ee36192ce4af91f6a1489262408faa09a80430c980cd009c06a1e64017005803e488401703b8009003c00e009801500fc3b600240335a28009009c00a4d7830220690ce00f809d005c52e00240132068841002c00a2a4805e04f823a03c8016695800a2a480122cd82da017811a08e815e009800200d962e50688963ae8b92029aa65009c00a2a4806e08e401300280ae114400b004800a00c802629c88562ae4027000802500cc0020028d560048032009c02633b8bb100cc85220e80167ee91460da80420b6400b00288522138d12005804e00c8df1002c0120028a721f5872e00988f61e6400b215884600480160da82da0118d760028aba00cc02600c823a01785c2847830203c80a28bc81cd011cbce2b780264518031004c87200480460dd88561ef88f20e040470048872214884e344401335580160da833e09983320b6823a00d80421178016ad3935e003a29e00440430008036213ab4e4d78442336962e40c8c265e7401701d80165064033000816a2ec4017005807658b81fe005807a019827601d962e1fd80320249222026818e06080469348292178a4d6330812a4808042033409b0008bfa05582c622e8eb20074093000807a00c80162fe8066057819a05f818a05582c6011893e10182ca93492da0a4927e3618c32a14887609a897a0c2811a2ed8436459407b0008032005827601d962e2fe80660578bae2548226055951210192de4fc838a09e843604a80dea01809101bc06e5064033005807658b803600c82d901dc0020058bfa09d8066057819605e81920618156488893e1fc8eb20a793f24b789f228c805e04f80460d9801601d807a033874e1ca875209e8093480a4d60b6407b0008076019818605e8016011827606492221fc81960558eb20a793f20578bfa4b7840618c84960a1884a1d6827901dc002019818605e8016011835e09d819248887f206581563ac829e4fb93f20578bfa4b7840624f89f228c89fa2cc8b2222da3764fa8d8601d807a18c828e0a489da30c8aea1aa88720b68452355a6f901ec0020058066064827648887f206581563ac829e4fba3760578bfa4fc92de101893e27e88b62cc835e061817a0118ad227c8a320d6807a02489da12a82a9024c00231b876e39989120908d3233b804e2c0a15e2cd824a0418f9901ee506182996a2af40772b48c6e09d826a28d863294180d2182829265a876e1c29201019c01609d801601da4aa0008066055832a2fe9222024812a42898e201e40930008bfa17882da40b807a0de80660554077005962eae880360b6831a08a82ca0b48c9e2a1401fb5d829d005c002005889600080160adac52000801600786fa5ea815e01d817a064818615087f23ac829e4fc93f64b7932a0ad82ce02480ca28d8a469434093000ac9aa0c8a2901dc00200580e1007c002005801e0658895007c95208e40170078952005823901ac84e7e3401700595a6005801e066820206381822548396506807201b967a4c6a31a01a406f000818e06080c612a80f6017824201d816e1c3406b0a78e9a4c892ce01a809a0b6406b2e4902e49b812a1a88122355907241f80863ea83561108df603e401f005801e0e58eb9005cc860198016007826e3a587f201a807a03c81860ec864e0b38a3609a806e03280460a5828603392f22a386b604a406b0078e9609b801601aa406007801609b8e9601aa5220b3819d01ac00259e931a8c687f203c83b2193a2f2130806aa018bea3048112092812a091924a01385e2b29ade686740178bc800200780160658e9609b87f205e8162130806a2a4805d01ad03611c845a31b8c262978b8e59e887a9bd8e124c793222f5909e42b832e04a927e4b3919a17882960b68876021933625d4017000801e08c89522a48e9690184c294890360b38015007c01e0ec941a0e68055007ca3a3098092057806a2a4805e04680a63158b222e4a50a0b692da007927e96f40a701a8a3a309931a4c792d649fa50a85288b621c80f5024ca3a309807a59e931e49f8092852887608a8396b1495229348baa04f8132232409b178a4d604aa8061104093046822901eca9208e406b0e88405019c9522e840570a298c212740332cd80ae007cb361144013000817258b8cda007896629780122d8804e2bc401f1de899615e8799004c9fe286857a29c400f0c38166412aafd000c1b601e801201a8002003804e5818659004c00201e8c05000c002003807a081400300c852e0008012047824e40fa35d004c012007800200c811e5a2a2a614b4013004800e00c804e019401f01e8012000800e007811e1aa8a1230e81d5007c002047801e0268002015824e022913e02980321808091029c07a004800e01f88ae33e92521e8970257e409b01e800200384a6272837e0228419007c03229f807a000800e2b18c4602c93d62e980e602d8fda129855a271809a395991e2528942071801e0298d42)) (q (ReplayFast.packedGroup 6 0x3409303e800d020c0f2003407b925800d01de7c6003406f037800d018e732003405f94e800d013c876003402724f800d007cc260034013023823a004815e065819a060818e01b8172007800e355809a00c80260b68b9a506962e309967a03a932238792ce02184422a681d2b519521009c00a0038d5604a962e59e91524c987ca4e480b6058401f002800e026817200c846e121812a7f7805201d82da58b967a454931a4c982021f2921e8c6939271a80e6078401307f800a003802621280ba15d801e04f812a0d3941a0048bb631980c603d82420758cee2168ac63128ff25ac8eb63b784fd00ec4f608b40270098a1607f4027003857600781320d3809a506823a0c1839606681420a48126077ad45007c57601740130268025002c00e02b803a11790da018811e37f8ce6038800a004801d002c01200e90da0028106004803a0138f72003803202e809a02482de6144063436801200e800b020800a210401f1e681ca06f4013023800e041801203280ae00e845e436810a013801e31a909601e81762178282018407b003804e032803a43680ae117810a01e80a6380801e0418dfe03884660b78002051814a1cb896e1b8ab4e9a9846203f87ae7b3873d052c1060048125041d0da04140134368012041c842205801d004c00e02b803a11790da01e810a013801e0528106004884a50a80ba0f2401300380ae11790da01e80a638080ca0528226195804e42580120f982de000818206a9419052c00e436803a02b845e01e80a638080e215a804e0329096004822a04c813e05c81aa0e38289032c04e00480ca1aa941a60e809d032c00e43680ae00e845e01e80a637f80e20138012000814650681f23ea814a4f7932a4be967a47d82924ab983a0328182b284147063aa5101ec00e02b845e01380124368cf633981f2506403b21390da05187ba033808e00e804e004941a21481ea9249ac6140833604c807a87d81c5051c00e02b845d004d0da004801d041d03e4548105028d0ce13d88161e9401b20182d666f8346006801d027c24203581f9019c06a23f402320190c25ff998613d8bf2304863e0ef93ca283801652e958d003c08e070814602782ce008820e061942e070820e06581be051809e08281ce0b3800e028a9564c892ce06e8065083c1c2051ac5202741bb1ce81ba083420b8bc81c1051c3b2003402f07aabf204c8145008c0220b3802d013d0da0134207355852611f41f752f8499044ccb23ea908e04482d9023c52e5a2ad5a08f8015022c60a023400b022800900ec03a00241030408009049c12600241f31328009079c4ba00241e31098009000c00a00084a1020c08200241df0008d21076c21a00241d700089d902ac00202a41d300088a5073c0025d841cb2788009071c0020bb8009070c00222541bf002800213c405b016800902fc00a00080bd06ed05a00241b70e1800904dc13600241af1798009069d7be00241a35c98009067c2fa002417faac800905eec9e002417710c800905bd582002416b53f8009059caae002416361b8009054c42e002414fa068009052ea1a002413b0ba800904bc8c6002412348b8009047c0020f78009001c006002411b0d48009044e8c2002410f7268009042c00a00083d1041c00a00083cd03fc00a000a69103ed4da00240f3a88800903be43600240eba6a8009039e26200240e30028002a2140df8698009034c36e00240c335b800902ec5fa00240b73a8800902cce9e00240af38c8009029c0028968009028c00250c409f000924d026ca62002409329a800901ec0023144077357800901acd72002405335a8009013c11e00240473a9800900fcf4e002403317b8009007c24e00240170878009003c0022fe400b000800a0078626011801617a800e00c803e21282fe0b682660cc91667f89fe6436804e79da1aa71a404f0f880ce1d49f8d00fc002002801e189804600585ea00280c271a403300c80ce000800a0078626011801617a879a0d887ba013812a1a880b900cc002002801e18980463e1884a0309c89007c002011803e2fe800a0078a4205580c60148242000803e2fe800a0078a4205580c601183da11a81f232e80522b38c6600c839258b82ce2dd891201381e1014c03e00284aa014401f00f801e05580c601183da002852e31b801617a855e6b6968a12a82ce0908b762d8846a07c990a21284561039ef5007c002005803e00382761fc8bfa0078009011c002005803e00382761fc8bfa0028a3201182a6055801f3ac82222cb801d011c00a5a28046002869e14b40670c682d9011c00200281d2005803e00382761fc8b9a01182922b1806694a912204a909e312839258b968a0b3a42a3b3a521019c002005803e00382761fc8bfa00293ee4b380d600c8baa14b82ce019a67e3eaade29b9812aa7580cd019c7528f880cd011c046000803e00382762fe80161fc86f221d8c3228c825e096800a17a91220a78bd642c90ae3ab806647da4e64bd93364b44067) (ReplayFast.packedGroup 5 0x506401b0ec800f000808e0068036008827a193800e0a2801e03a802e0fc80260b6906659280564c64027002800209e808e00680361938022454800d008c00a000802e5a583f1006c00a000802e0fc801a000802e0fc808e09e81064c692d6008849e01b864e065a31a039a40662040230028146000827a04193264e493224b38b8e00b83f241880520219882008849e0548e9a03780f619391ce0a24023002800203a802e0fc8122006d6960a2400300b800258b801a0418b8e4c892ce00882da0148086110ab7a548805e029809a09a8faa00a80cd008c00a454800a000962e00681064c692d602f808e1f2806e3ae8012035a83a548805e029826a3ea802205c820204c80b601a8041008c00a006800258b81064c692d61f2806e3ae8012035a83a54880a63ea805e09a925e023819a01c8022212844252f96728a8903603382ba0c7401b000962e00780be02384aa00d8eba009803a01687ca04380b205ca81e038912a06d87de07d8742006405b002915200ec08e00d8eba00782da419931a4c793264b5927e4e4803a1f2805a05c8032011803e02b8d5622d809d016c00a009801e43084f6028881665f80ca098805a057818a0188c623a683e6173405b00280aa20584f605085ca3a6805a32380ad00ec01e419931a8c68026043817a05981b605c815e212803a110400302382ce948a9ce908819628a81be03481da0008ded01cc00a00480d601381064c892be4b3801e02e8b2a068817e0429fd23a68e1e22d811228b403723a801100bc02e00daba20e5922201c9202201884101cc1fe2ed815606f87e604e827604d80f240d811a031938622d809e35582de00f80ba212403700b87ee00c855e0d3803621283960d28156020804602492e6355a4269a5859d00dc7ee0d3839600c855e0d2815603f8046024848a123838100beba2052802e15780360b68bb60d3a62220b884101ac06a06b93864e6a31a4b1912a2cb80f900bc00a00480d602388ea00d82daa0e834e01c83960a4804e00b884a02e8a722139f8900bc00a023819a00480d6a0e81b20c692ae08a802e590414b0028036051d1520b6414313d851d04ed15200240574b5815e020400f015800d04cc66a003412b07b800d002c00a04a411f0028341043d8c2003410b317800d041d67a00340ff069800d03ec16e00340f7058800d03cc14e00340eb04e800d038cb2600340df0e9800d032c97e00340c7043800d02be5d200340a7362800d026ea46))) (q (q (ReplayFast.packedGroup 4 0x578aa2439402f1f9803a58b401300383b2003802604e82da1d892020af9032008803a004ac824ea925e1bf860a1b540130099202008803a00a803e00b80d601f80127ef9906055914648880467f9402f002800e00f813a00992020b683163ea903200a876242d80420a4802e7e24043003800a1d88c4a8d08a0e1db8e1e01480ed00bc00e000813a0c5802648082da008802a2b08ad601382aa9fc8036055802e488819220a8366b04822900bc00e40c82be157804604a802e2308d56030884a0f88df29409c7646f9e8100fc00e04e802648082da008803a00f876276d403f0038faa480802a0b6826a0bd803e49793aa04b811e71a8ae20359c6500fc00e09a8faa0b690320af87621bf831e022403b00287e20b84027000941a009801a2b68125009c00e0ec80260568011009c00e002813a0b6831600a90b69688e9a055802e009820618d4027002800e0008026212813a0b6831600a90b69688e9a055802e3559056036a406040863500bc00e1d8803e4e1938e4b592ce9388079009c00a000800e00a813a0b687620c590b602e941a0308026968402b28c801206f40273a6803e4e1939a4e392d64ca92c64b3807641f8b2e019807a00d8155008c002) (ReplayFast.packedGroup 3 0xb6876248081264f282be00b8006355aa124ea925e1c0840a176838a064962d007c01200c802600a813a0b68036014803e00380523a68762007935603782a23be84c100dc00e3a6802600a813a0b6876200d803a00f801e4d5a2d603884c100fc00e004802604e82da1d8831648081260af903200b80864ea925e1bf860a364403b003801202e884a009813a0b68762355801a48082be40c802e00eac824ea925e72b403b003801a009920200b8036055813a0b690320af801204980ba2128d563a687623ea803a49a86fe1c0860a10299360fa8df100ec00200a9192018941a)) (q (ReplayFast.packedGroup 2 0x6782be40d87ea049922244a816a4fb93f28dd922665a8702498860a102884a15f8ae649284de141859a63c815e033991a197860e012813e0f9809673540170018015004e2f2008400700383ae0008012001801a049882a506400700383b2002800e04e801e079904a414902a0048026) (ReplayFast.packedGroup 0 0x383ae000800e00283b20058012001941a24a811609798de670832e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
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
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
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
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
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
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  intro h16 h22 h32 h68 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33624 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 57 1 [59,41,25] (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R Z933 u81 81),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1591,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1591,Z1591⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,6,39] [] 0 0 (by decide)) u68 68),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R u128 (zu 61 1 [63,57,53] (by decide)) 128),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u93 Z1076 93),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z366,(zb 19 3 (by decide)),Z366,Z366⟩,⟨(R u32 Z1221 32),(zp true [11,19,25] [] 0 0 (by decide)),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,(zp false [6,53] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨bk113.2.2.1.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z582 16),(zb 42 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1385,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1385,Z1385⟩,⟨Z2199,(zp false [24,30] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2835,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2835,Z2835⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,bk107.2.2.2.1.2.2,(zp false [24,51,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z979,(R (zp true [13,14] [32] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨bk45.2.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u68 68),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z286,(R u128 (zu 62 1 [63,58,30] (by decide)) 128),Z286,Z286⟩,⟨Z1141,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨bk109.1.1.2.1.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 24 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u93 Z1299 93),(zp true [11,26,41] [] 0 0 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2053,(zp false [17,18] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2762,(zp false [17,18,54] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z685 16),(zb 48 3 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1422,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2861 u64 64),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z996,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z996,Z996⟩,⟨Z1756,(zp true [19,41,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,24,57] [] 0 0 (by decide)) u68 68),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z330,(m.conC 2 (by decide)),Z330,Z330⟩,⟨Z1157,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1157,Z1157⟩,⟨Z1970,(R (zp false [3,9] [40] 1 0 (by decide)) u68 68),Z1970,Z1970⟩,⟨Z2651,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z485,(zb 31 0 (by decide)),Z485,Z485⟩,⟨Z1321,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2069,(zp false [17,54] [46] 0 1 (by decide)),Z2069,Z2069⟩,⟨Z2781,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z781 16),(zb 54 5 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1504 93),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk43.2.1.2.1.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z160,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109),(zp false [29,33,39] [] 0 0 (by decide)),Z160⟩,⟨Z1019,(zp true [26,37] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.1,(zp false [5,9,18] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z349,(zb 7 3 (by decide)),Z349,Z349⟩,⟨Z1193,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z1193,Z1193⟩,⟨Z1990,(R (zp false [3,57] [40] 1 0 (by decide)) u68 68),Z1990,Z1990⟩,⟨Z2672,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2672,Z2672⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 35 3 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1352,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2816,(zp false [17,29,57] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zb 59 5 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1538,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk45.1.2.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2962,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zl 57 1 [56,59,61,49,41] (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z953,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z953,Z953⟩,⟨(R u93 Z1612 93),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,9,27] [] 0 0 (by decide)) u68 68) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zu 61 1 [57,53,29] (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u93 Z1083 93),(zp true [7,11,14] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1874,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1874,Z1874⟩,⟨Z2575,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),(zb 20 3 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1258,(zp true [11,19,59] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2035,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2035,Z2035⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(zb 44 2 (by decide)),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1404,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨Z2203,(zp false [24,53] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2839,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),Z2839,Z2839⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk107.2.2.2.2.2.2,(zp false [24,54,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z983 u81 81),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [3,20,29] [] 0 0 (by decide)) u68 68),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R Z295 u78 78),(R u128 (zu 63 1 [62,61,59] (by decide)) 128),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u88 88),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2626,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 24 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1309,(zp true [11,37,41] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2057,(zp false [17,24] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2769,(zp false [17,20,33] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z732 16),(zb 51 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1426 32),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨bk107.1.2.2.1.2.1,(zp false [29,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2866 u64 64),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R u128 (zu 59 1 [57,63,43] (by decide)) 128),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1000,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),Z1000,Z1000⟩,⟨Z1772,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z1772,Z1772⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [3,27,54] [] 0 0 (by decide)) u68 68) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z334,(m.conC 10 (by decide)),Z334,Z334⟩,⟨Z1164,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1164,Z1164⟩,⟨Z1976,(R (zp false [3,18] [46] 0 1 (by decide)) u68 68),Z1976,Z1976⟩,⟨Z2660,(zp false [9,17,39] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z499,(zb 31 4 (by decide)),Z499,Z499⟩,⟨Z1325,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2081,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2081,Z2081⟩,⟨Z2785,(zp false [17,24,39] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(zb 55 3 (by decide)),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u93 Z1509 93),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z164,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109),(zp false [29,39,54] [] 0 0 (by decide)),Z164⟩,⟨(R (R Z1039 u68 68) u92 92),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z353,(zb 17 0 (by decide)),Z353,Z353⟩,⟨(R Z1197 u88 88),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1994,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1994,Z1994⟩,⟨Z2676,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 37 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2820,(zp false [17,39,54] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R Z905 u22 22),(zb 61 1 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1554 93),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u68 68) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z2970,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zl 57 1 [56,61,49,41,25] (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z959,(zp true [11,26] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1616,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u68 68) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R Z270 u22 22),(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1127,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1884,(zp true [35,37,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z376,(zb 22 2 (by decide)),Z376,Z376⟩,⟨(R Z1279 u29 29),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2044,(zp false [9,30] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2736,(zp false [9,53,54] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zb 47 2 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2844,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2844,Z2844⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.sepC 59 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨(R Z988 u81 81),(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [3,23,30] [] 0 0 (by decide)) u68 68) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z308,(R u128 (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) 128),Z308,Z308⟩,⟨Z1149,(zp true [7,19,37] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1950,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1950,Z1950⟩,⟨Z2637,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z2637,Z2637⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 26 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1313,(zp true [11,41,59] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2061,(zp false [17,30] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2773,(zp false [17,20,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R Z772 u80 80),(zb 53 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1432 32),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk107.2.1.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u128 Z2871 128),(zp false [20,29,54] [] 0 0 (by decide)),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,bk45.2.2.2.2.1.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z1004,(R (zp true [21,59] [32] 0 0 (by decide)) u22 22),Z1004,Z1004⟩,⟨Z1778,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u68 68),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z341,(zb 5 0 (by decide)),Z341,Z341⟩,⟨Z1185,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z1982,(R (R (zp false [3,27] [40] 1 0 (by decide)) u68 68) u92 92),Z1982,Z1982⟩,⟨Z2664,(zp false [9,18,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R Z506 u78 78),(zb 33 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1333,Z1333⟩,⟨Z2088,(zp false [18,33] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2796,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(zb 57 3 (by decide)),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u93 Z1515 93),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z194,(zu 61 0 [57,53,29] (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z194⟩,⟨(R (R Z1063 u22 22) u29 29),(zp true [37,38] [32] 0 1 (by decide)),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1833,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z357,(zb 17 4 (by decide)),Z357,Z357⟩,⟨Z1207,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1207,Z1207⟩,⟨Z2006,(zp false [6,9] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2680,(zp false [9,24,57] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 38 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1360,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1360,Z1360⟩,⟨Z2175,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2175,Z2175⟩,⟨Z2827,(zp false [17,54,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z920,(zb 62 0 (by decide)),Z920,Z920⟩,⟨(R u32 Z1577 32),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u68 68),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z2978,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,bk43.2.2.2.1.2.1,(zp false [24,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z969,(zp true [11,55] [32] 0 1 (by decide)),Z969,Z969⟩,⟨(R u32 Z1626 32),(zp true [14,41,59] [] 0 0 (by decide)),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u68 68),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z276,(R u128 (zu 62 1 [63,60,58] (by decide)) 128),Z276,Z276⟩,⟨Z1131,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R Z1888 u68 68),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(zb 23 0 (by decide)),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1286 93),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(zp false [9,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2748,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zb 47 5 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1418 32),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2852,(zp false [18,29,54] [] 0 0 (by decide)),Z2852,Z2852⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z992,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),Z992,Z992⟩,⟨Z1731,(zp true [19,37,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R (zp false [3,23,53] [] 0 0 (by decide)) u68 68) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z321,(R u128 (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) 128),Z321,Z321⟩,⟨Z1153,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1153,Z1153⟩,⟨Z1962,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2647,(zp false [6,29,39] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z475,(zb 29 2 (by decide)),Z475,Z475⟩,⟨Z1317,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1317,Z1317⟩,⟨Z2065,(zp false [17,51] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2777,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z776,(zb 53 4 (by decide)),Z776,Z776⟩,⟨(R u93 Z1497 93),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [30,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2878,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),bk45.2.2.2.2.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z139 u68 68)⟩,⟨Z1008,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z1008,Z1008⟩,⟨Z1782,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,33,54] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z345,(zb 5 5 (by decide)),Z345,Z345⟩,⟨Z1189,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z1986,(R (zp false [3,33] [40] 1 0 (by decide)) u68 68),Z1986,Z1986⟩,⟨Z2668,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R Z510 u78 78),(zb 33 5 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R Z2097 u112 112),(zp false [18,54] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2807,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zb 59 2 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1519,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1519,Z1519⟩,⟨bk107.2.1.1.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2950,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2950,Z2950⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64),(zp false [39,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R Z1068 u29 29),(zp true [37,62] [32] 0 1 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1853,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 18 2 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1211,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨Z2020,(zp false [6,29] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z565,(zb 41 2 (by decide)),Z565,Z565⟩,⟨Z1371,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1371,Z1371⟩,⟨Z2180,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2180,Z2180⟩,⟨Z2831,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z924,(zb 62 3 (by decide)),Z924,Z924⟩,⟨(R u32 Z1581 32),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,6,17] [] 0 0 (by decide)) u68 68),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z2984,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 57 1 [61,49,41] (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),bk1.1.1.1.2.1⟩,⟨(R Z934 u81 81),(zp true [7,14] [32] 0 1 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1609 93),(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,6,57] [] 0 0 (by decide)) u68 68),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R u128 (zu 61 1 [63,57,29] (by decide)) 128),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u93 Z1077 93),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zb 20 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1224 u22 22),(zp true [11,19,26] [] 0 0 (by decide)),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2028,(zp false [6,54] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨bk113.2.2.2.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(zb 42 2 (by decide)),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨Z1397,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1397,Z1397⟩,⟨Z2200,(zp false [24,33] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z2836,(zp false [18,24,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),bk107.2.2.2.1.2.1,(zp false [24,51,57] [] 0 0 (by decide)),(R (R u65 Z34 65) u81 81)⟩,⟨Z980,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z980,Z980⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,18,51] [] 0 0 (by decide)) u68 68),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z289,(R u128 (zu 62 1 [63,54,30] (by decide)) 128),Z289,Z289⟩,⟨(R Z1142 u88 88),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk109.1.1.2.2.1,(zp true [37,41,61] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 24 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R Z1304 u81 81),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2054,(zp false [17,20] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2763,(zp false [17,18,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z687 16),(zb 48 4 (by decide)),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1423,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2862 u64 64),(zp false [20,24,51] [] 0 0 (by decide)),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u128 (zu 59 1 [58,57,63] (by decide)) 128),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R Z87 u68 68)⟩,⟨Z997,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z997,Z997⟩,⟨Z1768,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u68 68) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z331,(m.conC 3 (by decide)),Z331,Z331⟩,⟨Z1158,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1158,Z1158⟩,⟨Z1972,(R (zp false [3,17] [40] 1 0 (by decide)) u68 68),Z1972,Z1972⟩,⟨Z2653,(zp false [9,17,24] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z488,(zb 31 1 (by decide)),Z488,Z488⟩,⟨Z1322,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨Z2076,(zp false [17,57] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2782,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z782 16),(zb 55 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1505 93),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk43.2.1.2.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk49.2.2.2.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z161,bk109.2.2.2.2.2.2,(zp false [29,33,51] [] 0 0 (by decide)),Z161⟩,⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1807,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1807,Z1807⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 9 0 (by decide)),Z350,Z350⟩,⟨Z1194,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1991,(zp false [5,9] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2673,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2673,Z2673⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 35 4 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1353,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2817,(zp false [17,33,39] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(m.conC 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1544 u22 22) u29 29),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨bk45.2.1.1.1.1,(zp false [54,57] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2964,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zl 57 1 [56,59,61,49,25] (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.1⟩,⟨Z954,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z954,Z954⟩,⟨(R u93 Z1613 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u68 68),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z244,(zl 61 1 [60,57,53,45,29] (by decide)),Z244,Z244⟩,⟨(R u93 Z1088 93),(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1875,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1875,Z1875⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 20 4 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1275 u29 29),(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2038,(zp false [9,24] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u92 92),(m.conC 4 (by decide)),(R (R (R Z616 u68 68) u80 80) u92 92),(R (R (R Z616 u68 68) u80 80) u92 92)⟩,⟨(R Z1407 u92 92),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2204,(zp false [24,54] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2840,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2840,Z2840⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk107.2.2.2.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨(R Z984 u81 81),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,20,33] [] 0 0 (by decide)) u68 68),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z296,(R u128 (zu 63 1 [62,61,55] (by decide)) 128),Z296,Z296⟩,⟨Z1146,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨bk109.1.2.1.1.1,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2628,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 25 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1310,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1310,Z1310⟩,⟨Z2058,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2058,Z2058⟩,⟨Z2770,(zp false [17,20,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z750,(zb 51 2 (by decide)),Z750,Z750⟩,⟨Z1428,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨bk107.1.2.2.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2867,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2867,Z2867⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u128 (zu 59 1 [63,51,43] (by decide)) 128),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z1001,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1774,(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),Z1774,Z1774⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u68 68) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z335,(zb 3 2 (by decide)),Z335,Z335⟩,⟨Z1167,(zp true [7,37,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1979,(R (R (zp false [3,23] [40] 1 0 (by decide)) u68 68) u88 88),Z1979,Z1979⟩,⟨Z2661,(zp false [9,17,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z500,(zb 31 5 (by decide)),Z500,Z500⟩,⟨Z1326,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2082,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z2786,(zp false [17,24,54] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(m.conC 9 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u93 Z1510 93),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [33,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z165,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109),(zp false [29,39,57] [] 0 0 (by decide)),Z165⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(zp true [35,41] [32] 0 1 (by decide)),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z354,(zb 17 1 (by decide)),Z354,Z354⟩,⟨(R Z1198 u88 88),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,(zp false [5,29] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨Z2677,(zp false [9,24,29] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 38 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1357 u92 92),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2155,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2155,Z2155⟩,⟨Z2821,(zp false [17,39,57] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z906 u22 22),(m.conC 7 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1563,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1563,Z1563⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u68 68) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2973,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zl 57 1 [59,61,49,41,25] (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z960,(zp true [11,35] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1617,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1617,Z1617⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,17,24] [] 0 0 (by decide)) u68 68),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R Z271 u22 22),(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1128,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨(R Z1885 u68 68),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z383,(zb 22 3 (by decide)),Z383,Z383⟩,⟨(R u93 Z1281 93),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(zp false [9,33] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2737,(zp false [9,53,57] [] 0 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 47 3 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1411 u92 92),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2846,(zp false [18,29,33] [] 0 0 (by decide)),Z2846,Z2846⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zu 59 0 [58,51,27] (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z989,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [3,23,33] [] 0 0 (by decide)) u68 68) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z309,(R u128 (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) 128),Z309,Z309⟩,⟨Z1150,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z1150,Z1150⟩,⟨Z1955,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨Z2639,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),Z2639,Z2639⟩⟩,⟨⟨Z455,(zb 26 3 (by decide)),Z455,Z455⟩,⟨Z1314,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1314,Z1314⟩,⟨Z2062,(zp false [17,33] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2774,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z773 u80 80),(zb 53 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk107.2.1.1.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2872,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z2872,Z2872⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,bk45.2.2.2.1.2.2,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1005,(zp true [22,26] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1779,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1779,Z1779⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z342,(zb 5 1 (by decide)),Z342,Z342⟩,⟨Z1186,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z1983,(R (R (zp false [3,27] [46] 0 1 (by decide)) u68 68) u92 92),Z1983,Z1983⟩,⟨Z2665,(zp false [9,20,24] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨(R Z507 u78 78),(zb 33 2 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1338,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨Z2091,(zp false [18,39] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2797,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z792 16),(m.conC 2 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1516 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk107.2.1.2.2.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2942,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zu 61 0 [57,45,29] (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1837,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 17 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1208,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨Z2015,(zp false [6,17] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨Z2681,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 38 5 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1361,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1361,Z1361⟩,⟨Z2176,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2176,Z2176⟩,⟨Z2828,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z921,(m.conC 6 (by decide)),Z921,Z921⟩,⟨(R u32 Z1578 32),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u68 68),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z2979,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,bk43.2.2.2.2.2.1,(zp false [24,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z970,(zp true [11,61] [32] 0 1 (by decide)),Z970,Z970⟩,⟨(R u32 Z1627 32),(zp true [14,41,61] [] 0 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,17,54] [] 0 0 (by decide)) u68 68),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z277,(R u128 (zu 62 1 [63,60,54] (by decide)) 128),Z277,Z277⟩,⟨Z1138,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨(R Z1889 u68 68),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 23 1 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(zp true [11,25,26] [] 0 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(zp false [9,54] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2756 u22 22),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zb 48 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 Z1419 32),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2853,(zp false [18,33,54] [] 0 0 (by decide)),Z2853,Z2853⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z993,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),Z993,Z993⟩,⟨Z1742,(zp true [19,37,61] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u68 68) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z323,(zb 0 0 (by decide)),Z323,Z323⟩,⟨Z1154,(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),Z1154,Z1154⟩,⟨Z1964,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨Z2648,(zp false [6,29,54] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z478,(zb 29 3 (by decide)),Z478,Z478⟩,⟨Z1318,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨Z2066,(zp false [17,51] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2778,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z778 16),(zb 53 5 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1498 93),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2241 107),(zp false [30,39] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z2880 128),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨Z149,bk109.2.2.2.1.2.2,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z149⟩,⟨Z1009,(zp true [22,55] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1784,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z1784,Z1784⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z346,(zb 6 0 (by decide)),Z346,Z346⟩,⟨Z1190,(zp true [7,55,61] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1987,(R (zp false [3,39] [40] 1 0 (by decide)) u68 68),Z1987,Z1987⟩,⟨Z2669,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z511 u78 78),(zb 34 5 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨(R Z2099 u112 112),(zp false [18,57] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2809,(zp false [17,29,39] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(m.conC 8 (by decide)),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1531 32),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk107.2.2.1.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z2958,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2958,Z2958⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64),(zp false [39,51,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R u93 Z1070 93),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,18,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z363,(zb 18 4 (by decide)),Z363,Z363⟩,⟨(R u32 Z1218 32),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,(zp false [6,30] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z576 16),(zb 41 3 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1381,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1381,Z1381⟩,⟨Z2195,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2195,Z2195⟩,⟨Z2832,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2832,Z2832⟩⟩,⟨⟨Z926,(zb 62 4 (by decide)),Z926,Z926⟩,⟨(R u32 Z1582 32),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u68 68) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z2985,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2985,Z2985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 57 1 [61,49,25] (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk1.1.1.1.2.2.1⟩,⟨Z936,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R u93 Z1610 93),(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,9,20] [] 0 0 (by decide)) u68 68),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R u128 (zu 61 1 [63,53,29] (by decide)) 128),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1078,(zp true [61,62] [32] 0 1 (by decide)),Z1078,Z1078⟩,⟨Z1866,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 20 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1254,(zp true [11,19,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2032,(zp false [9,17] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(zb 42 3 (by decide)),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1398,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1398,Z1398⟩,⟨Z2201,(zp false [24,39] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2837,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2837,Z2837⟩⟩⟩,⟨⟨⟨Z35,bk107.2.2.2.1.1,(zp false [24,53,54] [] 0 0 (by decide)),Z35⟩,⟨Z981,(R (zp true [13,19] [32] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨(R u32 Z1636 32),(zp true [14,59,61] [] 0 0 (by decide)),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [3,18,54] [] 0 0 (by decide)) u68 68),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z292,(zu 62 1 [58,54,30] (by decide)),Z292,Z292⟩,⟨(R Z1143 u88 88),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk109.1.1.2.1.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 24 2 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1307,(zp true [11,26,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2055,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2055,Z2055⟩,⟨Z2764,(zp false [17,20,24] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z688,(zb 48 5 (by decide)),Z688,Z688⟩,⟨(R u32 Z1424 32),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z2864 u64 64),(zp false [20,24,57] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (zu 59 1 [58,63,51] (by decide)) 128),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z88⟩,⟨Z998,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z998,Z998⟩,⟨Z1770,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u68 68) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z332,(zb 0 4 (by decide)),Z332,Z332⟩,⟨Z1160,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨Z1973,(R (zp false [3,17] [46] 0 1 (by decide)) u68 68),Z1973,Z1973⟩,⟨Z2654,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2654,Z2654⟩⟩,⟨⟨Z489,(zb 31 2 (by decide)),Z489,Z489⟩,⟨Z1323,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨Z2078,(zp false [17,57] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2783,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zb 55 1 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u93 Z1506 93),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk43.2.1.2.1.1,(zp false [30,57] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk49.2.2.2.2.2.2,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z162,bk109.2.2.2.2.2.1,(zp false [29,33,54] [] 0 0 (by decide)),Z162⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [26,61] [32] 0 1 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z351,(zb 9 3 (by decide)),Z351,Z351⟩,⟨(R Z1195 u88 88),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1992,(zp false [5,17] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2674,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z2674,Z2674⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 37 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1354 u92 92),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2818,(zp false [17,33,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z883,(m.conC 1 (by decide)),Z883,Z883⟩,⟨(R u93 Z1550 93),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u68 68),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z2965,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zl 57 1 [56,59,61,41,25] (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨Z957,(zp true [11,19] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u93 Z1614 93),(zp true [14,26,59] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2328 109),(R (zp false [3,9,57] [] 0 0 (by decide)) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z247,(m.sepC 62 (by decide)),Z247,Z247⟩,⟨(R Z1091 u81 81),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1877,(zp true [35,37,38] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z372,(zb 20 5 (by decide)),Z372,Z372⟩,⟨(R Z1276 u29 29),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2041,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2731,(zp false [9,51,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u92 92),(zb 47 0 (by decide)),(R (R (R Z617 u68 68) u80 80) u92 92),(R (R (R Z617 u68 68) u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,(zp false [24,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2841,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2841,Z2841⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,bk107.2.2.1.2.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨(R Z985 u81 81),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u32 Z1647 32) u64 64),(zp true [19,25,59] [] 0 0 (by decide)),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u68 68) u88 88) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R Z298 u78 78),(R u128 (zu 63 1 [62,59,55] (by decide)) 128),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u88 88),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1939,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨Z2633,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z2633,Z2633⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 25 4 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1311,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1311,Z1311⟩,⟨Z2059,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2059,Z2059⟩,⟨Z2771,(zp false [17,20,51] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z764,(zb 51 4 (by decide)),Z764,Z764⟩,⟨(R u32 Z1430 32),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨bk107.1.2.2.1.1,(zp false [29,39] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u128 Z2868 128),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk1.2.1.1.1.2.2⟩,⟨Z1002,(R (zp true [21,26] [32] 0 0 (by decide)) u22 22),Z1002,Z1002⟩,⟨Z1775,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u68 68),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z336,(zb 3 4 (by decide)),Z336,Z336⟩,⟨Z1172,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1172,Z1172⟩,⟨Z1980,(R (R (zp false [3,23] [46] 0 1 (by decide)) u68 68) u88 88),Z1980,Z1980⟩,⟨Z2662,(zp false [9,17,57] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z501,(m.conC 11 (by decide)),Z501,Z501⟩,⟨Z1327,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1327,Z1327⟩,⟨Z2085,(zp false [18,29] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨Z2787,(zp false [17,24,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(zb 55 4 (by decide)),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u93 Z1513 93),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [33,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk113.2.2.2.2.2.1,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z166,(m.sepC 61 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z166⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z355 16),(zb 17 2 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1199 u88 88),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(zp false [5,33] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2678,(zp false [9,24,39] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 38 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1358,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1358,Z1358⟩,⟨Z2169,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z2169,Z2169⟩,⟨Z2822,(zp false [17,51,54] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z907,(zb 61 2 (by decide)),Z907,Z907⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u68 68),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z2975,(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.sepC 58 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z967,(zp true [11,37] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1618,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1618,Z1618⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u68 68) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u22 22),(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1129,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z1129,Z1129⟩,⟨(R Z1886 u68 68),(zp true [35,38,55] [] 0 0 (by decide)),(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨bk49.2.1.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(zb 22 4 (by decide)),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1283,(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),Z1283,Z1283⟩,⟨Z2047,(zp false [9,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2745,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2745,Z2745⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 47 4 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1414 32),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2847,(zp false [18,29,39] [] 0 0 (by decide)),Z2847,Z2847⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 59 0 [57,51,27] (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z990,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u68 68) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z310,(R u128 (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112) 128),Z310,Z310⟩,⟨Z1151,(zp true [7,19,55] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1956,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨Z2645,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z459,(zb 26 4 (by decide)),Z459,Z459⟩,⟨Z1315,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨Z2063,(zp false [17,39] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2775,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R Z774 u80 80),(zb 53 2 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.1.2.1.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u128 Z2874 128),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,bk45.2.2.2.1.2.1,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1006,(zp true [22,35] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1780,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u68 68),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z343,(zb 5 2 (by decide)),Z343,Z343⟩,⟨Z1187,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z1984,(R (zp false [3,29] [40] 1 0 (by decide)) u68 68),Z1984,Z1984⟩,⟨Z2666,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2666,Z2666⟩⟩,⟨⟨(R Z508 u78 78),(zb 33 3 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨Z2094,(zp false [18,51] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2802,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(zb 59 0 (by decide)),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u93 Z1517 93),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk107.2.1.2.1.1,(zp false [39,54] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2946,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64),(zp false [30,53,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R Z1065 u22 22),(zp true [37,55] [32] 0 1 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1849,(zp true [25,26,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z359,(zb 18 0 (by decide)),Z359,Z359⟩,⟨(R u32 Z1209 32),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,(zp false [6,17] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 41 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1362,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1362,Z1362⟩,⟨Z2177,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨Z2829,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z922,(zb 62 1 (by decide)),Z922,Z922⟩,⟨(R u32 Z1579 32),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u68 68),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z2982,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,bk107.2.2.2.2.1.1,(zp false [24,39,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z971,(zp true [11,62] [32] 0 1 (by decide)),Z971,Z971⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u68 68) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z283,(R u128 (zu 62 1 [63,60,30] (by decide)) 128),Z283,Z283⟩,⟨Z1139,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1890,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1890,Z1890⟩,⟨bk113.2.1.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(zb 23 2 (by decide)),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2051,(zp false [9,57] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2757 u22 22),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u16 Z682 16),(zb 48 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1420 32),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u43 Z2225 43),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2856,(zp false [18,39,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z994,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z994,Z994⟩,⟨Z1754,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u68 68) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z328,(m.conC 0 (by decide)),Z328,Z328⟩,⟨Z1155,(zp true [7,22,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1965,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨Z2649,(zp false [6,33,39] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z480,(zb 29 5 (by decide)),Z480,Z480⟩,⟨Z1319,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z1319,Z1319⟩,⟨Z2067,(zp false [17,53] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z2779,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z779 16),(zb 54 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1499 93),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2242,(zp false [30,51] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u128 Z2883 128),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨Z158,bk109.2.2.2.1.2.1,(zp false [29,30,51] [] 0 0 (by decide)),Z158⟩,⟨Z1011,(zp true [22,61] [32] 0 1 (by decide)),Z1011,Z1011⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [5,6,30] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z347,(zb 6 1 (by decide)),Z347,Z347⟩,⟨Z1191,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1988,(R (zp false [3,51] [40] 1 0 (by decide)) u68 68),Z1988,Z1988⟩,⟨Z2670,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z512,(zb 35 1 (by decide)),Z512,Z512⟩,⟨Z1350,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨(R Z2100 u112 112),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2810,(zp false [17,29,51] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zb 59 3 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 Z1532 32),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2294 u112 112),(zp false [51,57] [40] 1 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z2959,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z2959,Z2959⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(R u128 (zu 61 1 [60,63,57] (by decide)) 128),(zp false [39,53,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1071,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z1071,Z1071⟩,⟨Z1858,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.1.2.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 18 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u32 Z1219 32),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,(zp false [6,33] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z577 16),(zb 41 4 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1382,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),Z1382,Z1382⟩,⟨Z2197,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2197,Z2197⟩,⟨Z2833,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z927,(zb 62 5 (by decide)),Z927,Z927⟩,⟨Z1589,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1589,Z1589⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u68 68),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z2986,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 57 1 [61,41,25] (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z941,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),Z941,Z941⟩,⟨(R u93 Z1611 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,9,24] [] 0 0 (by decide)) u68 68),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R u128 (zu 61 1 [63,45,29] (by decide)) 128),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u93 Z1082 93),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨Z2574,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z369,(zb 20 2 (by decide)),Z369,Z369⟩,⟨Z1257,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1257,Z1257⟩,⟨Z2034,(zp false [9,18] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,33,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zb 42 4 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1399,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨Z2202,(zp false [24,51] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2838,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2838,Z2838⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,bk107.2.2.1.2.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z982,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z982,Z982⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [3,20,27] [] 0 0 (by decide)) u68 68) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨(R Z294 u78 78),(zl 62 1 [60,58,54,46,30] (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 24 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1308,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1308,Z1308⟩,⟨Z2056,(zp false [17,24] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2768,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z724,(zb 51 0 (by decide)),Z724,Z724⟩,⟨(R u32 Z1425 32),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2865 u64 64),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R u128 (zu 59 1 [57,63,51] (by decide)) 128),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z999,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),Z999,Z999⟩,⟨Z1771,(zp true [19,55,61] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (R (zp false [3,27,51] [] 0 0 (by decide)) u68 68) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,(m.conC 5 (by decide)),Z333,Z333⟩,⟨Z1161,(zp true [7,37,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1975,(R (zp false [3,18] [40] 1 0 (by decide)) u68 68),Z1975,Z1975⟩,⟨Z2659,(zp false [9,17,29] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z495,(zb 31 3 (by decide)),Z495,Z495⟩,⟨Z1324,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2079,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z2079,Z2079⟩,⟨Z2784,(zp false [17,24,29] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z784 16),(zb 55 2 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1507 93),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk43.2.1.2.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z163,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109),(zp false [29,39,51] [] 0 0 (by decide)),Z163⟩,⟨(R (R Z1038 u68 68) u88 88),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z352,(zb 14 0 (by decide)),Z352,Z352⟩,⟨(R Z1196 u88 88),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1993,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1993,Z1993⟩,⟨Z2675,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z2675,Z2675⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 37 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1355 u92 92),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2819,(zp false [17,39,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z904 u22 22),(zb 61 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1552 93),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,5,9] [] 0 0 (by decide)) u68 68),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2968,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zl 57 1 [56,59,49,41,25] (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z958,(zp true [11,22] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1615,(zp true [14,35,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2329,(R (zp false [3,17,18] [] 0 0 (by decide)) u68 68),Z2329,Z2329⟩⟩,⟨⟨(R Z268 u22 22),(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1126,(zp true [7,11,59] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1880,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1880,Z1880⟩,⟨bk49.2.1.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 22 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1278,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Z1278,Z1278⟩,⟨Z2043,(zp false [9,29] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2734,(zp false [9,51,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z618,(zb 47 1 (by decide)),Z618,Z618⟩,⟨(R Z1409 u92 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2206,(zp false [24,57] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2843,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z2843,Z2843⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zl 58 1 [59,56,62,50,26] (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R Z986 u81 81),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u68 68) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z300,(R u128 (zu 63 1 [61,59,55] (by decide)) 128),Z300,Z300⟩,⟨Z1148,(zp true [7,14,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1943,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨Z2634,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2634,Z2634⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 26 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1312,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1312,Z1312⟩,⟨Z2060,(zp false [17,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2772,(zp false [17,20,54] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z767,(zb 51 5 (by decide)),Z767,Z767⟩,⟨(R u32 Z1431 32),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨bk107.2.1.1.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2869,(zp false [20,29,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.sepC 60 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z1003,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),Z1003,Z1003⟩,⟨Z1776,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),Z1776,Z1776⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u68 68),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z340,(zb 3 5 (by decide)),Z340,Z340⟩,⟨Z1173,(zp true [7,38,55] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1981,(R (zp false [3,24] [40] 1 0 (by decide)) u68 68),Z1981,Z1981⟩,⟨Z2663,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z505,(zb 33 0 (by decide)),Z505,Z505⟩,⟨Z1330,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨Z2087,(zp false [18,30] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2795,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z790 16),(zb 57 2 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1514 93),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk43.2.2.1.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z167,(zu 61 0 [60,57,29] (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z167⟩,⟨Z1042,(zp true [35,61] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨bk107.1.2.1.1.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z356,(zb 17 3 (by decide)),Z356,Z356⟩,⟨(R u32 Z1206 32),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2003,(zp false [5,57] [40] 1 0 (by decide)),Z2003,Z2003⟩,⟨Z2679,(zp false [9,24,53] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 38 3 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1359 u92 92),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2173,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2173,Z2173⟩,⟨Z2823,(zp false [17,51,57] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z908 u22 22),(zb 61 4 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1572,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R (zp false [3,5,30] [] 0 0 (by decide)) u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2976,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk43.2.2.2.2.1.2,(zp false [24,33,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z968,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z968,Z968⟩,⟨(R Z1623 u96 96),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u68 68),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z273 u22 22),(zl 62 0 [60,58,54,46,30] (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1130,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨(R Z1887 u68 68),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(zb 22 5 (by decide)),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1284,(zp true [11,22,26] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2048,(zp false [9,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2746,(zp false [17,18,24] [] 0 0 (by decide)),Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(m.conC 10 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1417,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2850,(zp false [18,29,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zu 59 0 [51,43,27] (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z991,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [3,23,51] [] 0 0 (by decide)) u68 68) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z320,(R u128 (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) 128),Z320,Z320⟩,⟨Z1152,(zp true [7,19,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1959,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1959,Z1959⟩,⟨Z2646,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z472,(zb 26 5 (by decide)),Z472,Z472⟩,⟨Z1316,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨Z2064,(zp false [17,39] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2776,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z775 u80 80),(zb 53 3 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1495 93),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk107.1.2.1.2.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u128 Z2877 128),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,bk45.2.2.2.2.2.2,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1007,(zp true [22,37] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1781,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z1781,Z1781⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,30,57] [] 0 0 (by decide)) u68 68),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z344,(zb 5 4 (by decide)),Z344,Z344⟩,⟨Z1188,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨Z1985,(R (zp false [3,30] [40] 1 0 (by decide)) u68 68),Z1985,Z1985⟩,⟨Z2667,(zp false [9,20,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z509,(zb 33 4 (by decide)),Z509,Z509⟩,⟨Z1341,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1341,Z1341⟩,⟨(R Z2096 u112 112),(zp false [18,53] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2805,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zb 59 1 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u93 Z1518 93),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk107.2.1.1.2.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2949,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2949,Z2949⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64),(zp false [33,39,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R (R Z1067 u22 22) u29 29),(zp true [37,61] [32] 0 1 (by decide)),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1850,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z360,(zb 18 1 (by decide)),Z360,Z360⟩,⟨(R u32 Z1210 32),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2018,Z2018⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z559,(zb 41 1 (by decide)),Z559,Z559⟩,⟨Z1365,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1365,Z1365⟩,⟨Z2178,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z2178,Z2178⟩,⟨Z2830,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z923,(zb 62 2 (by decide)),Z923,Z923⟩,⟨(R u32 Z1580 32),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u68 68),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2983,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,bk107.2.2.2.2.1.2,(zp false [24,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z972,(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),Z972,Z972⟩,⟨(R u32 Z1630 32),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u68 68) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z285,(R u128 (zu 62 1 [63,58,54] (by decide)) 128),Z285,Z285⟩,⟨Z1140,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨bk45.1.1.2.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(zb 23 5 (by decide)),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(zp true [11,25,59] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,(zp false [17,18] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R Z2759 u22 22),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u16 Z683 16),(zb 48 2 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1421,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2859,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z995,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z995,Z995⟩,⟨Z1755,(zp true [19,41,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [3,24,27] [] 0 0 (by decide)) u68 68) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 0 2 (by decide)),Z329,Z329⟩,⟨Z1156,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1156,Z1156⟩,⟨Z1967,(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),Z1967,Z1967⟩,⟨Z2650,(zp false [6,39,51] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z483,(m.conC 5 (by decide)),Z483,Z483⟩,⟨Z1320,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨Z2068,(zp false [17,54] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨Z2780,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(m.conC 3 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1503 93),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk43.2.1.2.1.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z2889 u88 88),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨Z159,bk109.2.2.2.1.1,(zp false [29,30,53] [] 0 0 (by decide)),Z159⟩,⟨Z1014,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z1014,Z1014⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 6 4 (by decide)),Z348,Z348⟩,⟨Z1192,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z1989,(R (zp false [3,53] [40] 1 0 (by decide)) u68 68),Z1989,Z1989⟩,⟨Z2671,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),Z2671,Z2671⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 35 2 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1351,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨Z2102,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2102,Z2102⟩,⟨Z2815,(zp false [17,29,54] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zb 59 4 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u32 Z1535 32),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk45.1.2.2.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z2960,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(R u128 (zu 61 1 [60,63,53] (by decide)) 128),(zp false [39,54,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1072,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1862,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,18,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z365,(zb 19 2 (by decide)),Z365,Z365⟩,⟨Z1220,(zp true [11,14,61] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2025,(zp false [6,39] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z579,(zb 41 5 (by decide)),Z579,Z579⟩,⟨Z1383,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u78 78),Z1383,Z1383⟩,⟨Z2198,(zp false [24,29] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨Z2834,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z932 u81 81),(zp true [7,11] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1590,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1590,Z1590⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,6,30] [] 0 0 (by decide)) u68 68),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z2987,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
