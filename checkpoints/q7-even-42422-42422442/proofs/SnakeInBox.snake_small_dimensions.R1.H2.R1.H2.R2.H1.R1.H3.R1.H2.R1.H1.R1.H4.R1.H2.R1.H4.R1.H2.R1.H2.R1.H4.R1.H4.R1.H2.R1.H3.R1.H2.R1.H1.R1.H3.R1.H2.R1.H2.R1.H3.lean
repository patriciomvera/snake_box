import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s16561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86865713938462) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 7010510423617259749390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1013431976714764448) (lf 3514795)) (node (node (lf 13624500363) (lf 109955995140140) (lf 13624500363) (lf 13624500363)) (node (lf 35738356244535) (lf 8707718976887310499876) (lf 35738356244535) (lf 35738356244535)) (lf 7315497005) (lf 107214597996598)) (node (node (lf 2080579607) (lf 9371954895824997842998) (lf 2080579607) (lf 2080579607)) (lf 5302231115) (lf 2056315) (lf 1143993478645497872)) (node (node (lf 417827) (lf 720652915320127496) (lf 417827) (lf 417827)) (lf 1777875) (lf 3178789) (lf 9371900836136794882072))) (node (node (node (lf 1409392645) (lf 1144001175226941470) (lf 1409392645) (lf 1409392645)) (node (lf 35737416572945) (lf 801730904363253796) (lf 35737416572945) (lf 35737416572945)) (lf 1876069) (lf 3539321)) (node (node (lf 25840603750411) (lf 1144030862041055276) (lf 25840603750411) (lf 25840603750411)) (lf 69823216672799) (lf 909361) (lf 116561319460928)) (node (node (lf 10330573011789929414664) (lf 109956263641152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100948774286038799349235726) (lf 1148553160883421374) (lf 9371954874934276915216)) (node (node (lf 1035927981061849222) (lf 8560036922513145774088) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8120901657) (lf 3195187) (lf 3087368220))) (node (node (node (lf 1122313) (lf 92364077367336) (lf 1122313) (lf 1122313)) (node (lf 1466517) (lf 1044928582776586282) (lf 1466517) (lf 1466517)) (lf 16443547845) (lf 954870333587488792)) (node (node (lf 97316511015053) (lf 139646432968750) (lf 97316511015053) (lf 97316511015053)) (lf 97926681079912863791333380) (lf 1675403390463279188) (lf 1144050657881211000)) (node (node (lf 10671579275) (lf 1144037459110920256) (lf 10671579275) (lf 10671579275)) (lf 6510223437) (lf 3293443) (lf 83567179038744)) (node (node (lf 128104447402149) (lf 765699906978791436) (lf 128104447402149) (lf 128104447402149)) (lf 614427) (lf 3342661) (lf 139646432919580))) (node (node (node (lf 84122371432581) (lf 5100650540) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737953558569) (lf 1044942876427747396) (lf 35737953558569) (lf 35737953558569)) (lf 1117020816129425576) (lf 86865713848350)) (node (node (lf 10403094675) (lf 954863182198341686) (lf 10403094675) (lf 10403094675)) (lf 44535120437257) (lf 16577880247) (lf 756683906530738192)) (node (node (lf 8191075032088930599054) (lf 9372062995410194464846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 64327135043605) (lf 3375385) (lf 83567984508952)) (node (node (lf 26941055131661) (lf 7231889365801174908940) (lf 26941055131661) (lf 26941055131661)) (lf 1843421) (lf 3375445) (lf 1144027563506122780)))) (node (node (node (node (lf 1597573) (lf 9371765731446508404766) (lf 1597573) (lf 1597573)) (node (lf 26941189365777) (lf 738678309751390228) (lf 26941189365777) (lf 26941189365777)) (lf 106994141370981130044981282) (lf 3285391)) (node (node (lf 42333143965709) (lf 123151745286188) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738356211759) (lf 7010555475006696325162) (lf 35738356211759) (lf 35738356211759)) (lf 7449927759) (lf 1008913531129298998)) (node (node (lf 3691241495) (lf 116553870213178) (lf 3691241495) (lf 3691241495)) (lf 44535388921925) (lf 2056427) (lf 954842291477413904)) (node (node (lf 1466531) (lf 7674512142180183867400) (lf 1466531) (lf 1466531)) (lf 2023623) (lf 3162407) (lf 86865713807388))) (node (node (node (lf 10000375941) (lf 1008893184392658974) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 1044925284241702948) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7852630117) (lf 3383707)) (node (node (lf 87420906365063) (lf 100059450884142) (lf 87420906365063) (lf 87420906365063)) (lf 17047216310) (lf 860209) (lf 123158389325900)) (node (node (lf 10330573028832560971784) (lf 113254932774976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 131405666967751) (lf 8523817025) (lf 1116976278524887064)) (node (node (lf 57727112241189) (lf 7674647250169005228040) (lf 57727112241189) (lf 57727112241189)) (lf 14564368537) (lf 3309881) (lf 139646432804892))) (node (node (node (lf 22541666230281) (lf 1144006672784916520) (lf 22541666230281) (lf 22541666230281)) (node (lf 2007189) (lf 96767761121328) (lf 2007189) (lf 2007189)) (lf 16040927463) (lf 1144003925751349272)) (node (node (lf 97316510998665) (lf 1008922871206674478) (lf 97316510998665) (lf 97316510998665)) (lf 954873085387358340) (lf 16712114405) (lf 9150269686876188377104)) (node (node (lf 1279072873654468628) (lf 9150593976835685220424) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 5436416017) (lf 3547567) (lf 83567179055128)) (node (node (lf 128104447385737) (lf 882793497290637324) (lf 128104447385737) (lf 128104447385737)) (lf 1810635) (lf 3457353) (lf 116553870213148))) (node (node (node (lf 110511187435657) (lf 136347495284780) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737953443865) (lf 1099005863165591656) (lf 35737953443865) (lf 35737953443865)) (lf 7449960491) (lf 954870333990141982)) (node (node (lf 46731190542357) (lf 8265042165009354391606) (lf 46731190542357) (lf 46731190542357)) (lf 99135754527527676485877768) (lf 66528440393785) (lf 1116971880478507024)) (node (node (lf 8191210140077751713934) (lf 9372063005305799114848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 102762974708232082422267924) (lf 3522841) (lf 1143997876692058136)) (node (node (lf 59926403964941) (lf 8560081960708442816524) (lf 59926403964941) (lf 59926403964941)) (lf 1040479) (lf 3539285) (lf 1117015860944044060)))) (node (node (node (node (lf 1335435) (lf 1008893184392511518) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 1044923084413141012) (lf 35737416622097) (lf 35737416622097)) (lf 1876131) (lf 3178869)) (node (node (lf 79174300680324) (lf 1117002666804314156) (lf 79174300680324) (lf 79174300680324)) (node (lf 69823350956063) (lf 7674728333653995716650) (lf 69823350956063) (lf 69823350956063)) (lf 140203773485263) (lf 13086752826)) (node (node (lf 10671546503) (lf 1117002666804314170) (lf 10671546503) (lf 10671546503)) (lf 59928551661581) (lf 2007277) (lf 9150485859658302554128)) (node (node (lf 15369314469) (lf 936836692550746120) (lf 15369314469) (lf 15369314469)) (lf 1777753) (lf 3391789) (lf 954849988058529820))) (node (node (node (lf 13221666949) (lf 8265096195010743402526) (lf 13221666949) (lf 13221666949)) (node (lf 11879645328) (lf 936839992696242214) (lf 11879645328) (lf 11879645328)) (lf 7852564517) (lf 954852740864573456)) (node (node (lf 927828394254614662) (lf 123151745237038) (lf 927828394254614662) (lf 927828394254614662)) (lf 4362543153) (lf 7852679219) (lf 1008922877850550356)) (node (node (lf 972865490711134344) (lf 139646433067072) (lf 972865490711134344) (lf 972865490711134344)) (lf 53331750412365) (lf 991329) (lf 9371657641756916432920)) (node (node (lf 57727112241161) (lf 7674728314962298044424) (lf 57727112241161) (lf 57727112241161)) (lf 16711885001) (lf 3375425) (lf 100059450884124))) (node (node (node (lf 79790579942186610048679940) (lf 92364077531176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772796967) (lf 1062946279820984368) (lf 31339772796967) (lf 31339772796967)) (lf 7047258185) (lf 107214597963804)) (node (node (lf 97317584773257) (lf 1144050653250650158) (lf 97317584773257) (lf 97317584773257)) (lf 5302198343) (lf 2007253) (lf 79168729743376)) (node (node (lf 1302559) (lf 1117009263874179148) (lf 1302559) (lf 1302559)) (lf 123709085573265) (lf 3375377) (lf 8264961083723387158552)) (node (node (lf 32438747504683) (lf 6272631652368769122316) (lf 32438747504683) (lf 32438747504683)) (lf 9224371956932425629850) (lf 3457357) (lf 1008916274136809500))) (node (node (node (lf 2885787659) (lf 1116992771199516716) (lf 2885787659) (lf 2885787659)) (node (lf 11511308769138242404392) (lf 765702100364902436) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 15906726059) (lf 10939269164)) (node (node (lf 10268876947) (lf 1116992771199696950) (lf 10268876947) (lf 10268876947)) (lf 128107132035209) (lf 8121032761) (lf 1116971880478523408)) (node (node (lf 123705863905425) (lf 76971384438796) (lf 123705863905425) (lf 123705863905425)) (lf 9002984002601856041108) (lf 3473693) (lf 9371846792941266337816)) (node (node (lf 59926403915789) (lf 1044912086343680012) (lf 59926403915789) (lf 59926403915789)) (lf 2089183) (lf 3359067) (lf 9371702681051725103134)))) (node (node (node (node (lf 1089541) (lf 86866519392286) (lf 1089541) (lf 1089541)) (node (lf 3288703017) (lf 8707800032884510294036) (lf 3288703017) (lf 3288703017)) (lf 1925315) (lf 3277175)) (node (node (lf 1171471) (lf 139646433067052) (lf 1171471) (lf 1171471)) (node (lf 34638576082975) (lf 7674728336952530599984) (lf 34638576082975) (lf 34638576082975)) (lf 7449976937) (lf 139651063988282)) (node (node (lf 1253401) (lf 1144030862041055290) (lf 1253401) (lf 1253401)) (lf 100344827939109294114947084) (lf 115457101795695841518534718) (lf 8265096187314162008080)) (node (node (lf 100616656707719) (lf 7674584199774221926408) (lf 100616656707719) (lf 100616656707719)) (lf 5973385241) (lf 3359023) (lf 92361929850908))) (node (node (node (lf 2617319431) (lf 9371954882630858309662) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 93469226237994) (lf 12282388627) (lf 12282388627)) (lf 15638241445) (lf 878301993096364056)) (node (node (lf 10035389073414974177288) (lf 113254932676654) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1630403) (lf 66528306159701) (lf 1117015860944044099)) (node (node (lf 3959660571) (lf 1008922871206674496) (lf 3959660571) (lf 3959660571)) (lf 6510223439) (lf 3162371) (lf 9371702677753190219800)) (node (node (lf 57727112224777) (lf 9002947931467330224136) (lf 57727112224777) (lf 57727112224777)) (lf 761931) (lf 3506497) (lf 1144014369366392860))) (node (node (node (lf 79791760605869320014209030) (lf 9371954888128416448552) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 105015642841255) (lf 104464342564920) (lf 105015642841255) (lf 105015642841255)) (lf 136904835915977) (lf 123158389325852)) (node (node (lf 7674566190327676371080) (lf 1144014369366425654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1646665) (lf 113039213253971786519593014) (lf 1143993478645252112)) (node (node (lf 86441664369572064459407374) (lf 1144050653250650188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1745107) (lf 3522833) (lf 1008889885857628184)) (node (node (lf 128654337392778) (lf 8707601870102859120652) (lf 128654337392778) (lf 128654337392778)) (lf 6241820749) (lf 3408207) (lf 123151745384476))) (node (node (node (lf 11476770955) (lf 116553870164012) (lf 11476770955) (lf 11476770955)) (node (lf 11584834533905444192282) (lf 8707655926492527198244) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16846250155) (lf 13086703662)) (node (node (lf 14295441557) (lf 8265096208204882935862) (lf 14295441557) (lf 14295441557)) (lf 8560262138234951729288) (lf 136905708437720) (lf 9150404794865009737744)) (node (node (lf 123156108083344) (lf 114359947386960) (lf 123156108083344) (lf 123156108083344)) (lf 729111) (lf 3440927) (lf 9150512885654113337368)) (node (node (lf 26941189349415) (lf 8707718963693170966540) (lf 26941189349415) (lf 26941189349415)) (lf 123709890896033) (lf 3375457) (lf 1116979577059901470))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819741997492781086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 7010564466812788293646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1013431976714698912) (lf 3539297)) (node (node (lf 1155085) (lf 5100797996) (lf 1155085) (lf 1155085)) (node (lf 35738356244527) (lf 9003056033251550101540) (lf 35738356244527) (lf 35738356244527)) (lf 15906717924) (lf 107214598045750)) (node (node (lf 3691192343) (lf 9372062982216054931510) (lf 3691192343) (lf 3691192343)) (lf 5167996939) (lf 8523833403) (lf 900799095143661584)) (node (node (lf 1351843) (lf 6493884492663606050824) (lf 1351843) (lf 1351843)) (lf 1777863) (lf 3260709) (lf 9150593950447406153752))) (node (node (node (lf 4630618117) (lf 8265042151815214858270) (lf 4630618117) (lf 4630618117)) (node (lf 4362477609) (lf 90170691354660) (lf 4362477609) (lf 4362477609)) (lf 7315726437) (lf 3187075)) (node (node (lf 43433863667727) (lf 1117015860944044076) (lf 43433863667727) (lf 43433863667727)) (lf 69823216607263) (lf 893033) (lf 123158389325888)) (node (node (lf 10330573028832560988180) (lf 954873077803057216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 100949364644900102929465358) (lf 9408965512754617893054) (lf 9372062961325334003728)) (node (node (lf 1384489) (lf 7674611221371986198536) (lf 1384489) (lf 1384489)) (lf 15101272277) (lf 3359031) (lf 4295327772))) (node (node (node (lf 40133852209159) (lf 954855485616783400) (lf 40133852209159) (lf 40133852209159)) (node (lf 2007219) (lf 1062942981286101034) (lf 2007219) (lf 2007219)) (lf 16443547813) (lf 1008913529116033048)) (node (node (lf 114908697059465) (lf 1117002666804314158) (lf 114908697059465) (lf 114908697059465)) (lf 97926681115941660810297348) (lf 2007283) (lf 684626312492679184)) (node (node (lf 86871821664394) (lf 1144050653250650176) (lf 86871821664394) (lf 86871821664394)) (lf 53331750395921) (lf 3318163) (lf 1008889885857513496)) (node (node (lf 128104984289447) (lf 792721504743063564) (lf 128104984289447) (lf 128104984289447)) (lf 1007643) (lf 3375433) (lf 109955995140124))) (node (node (node (lf 92918464454789) (lf 113254932529196) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737953558553) (lf 1062957274937262148) (lf 35737953558553) (lf 35737953558553)) (lf 1049465172316979368) (lf 86865915412510)) (node (node (lf 1220629) (lf 1008906378532094006) (lf 1220629) (lf 1220629)) (lf 57729259970569) (lf 17114783975) (lf 79167924568080)) (node (node (lf 8191210140627843104918) (lf 9150593983432754987092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102762974726248130400632900) (lf 3408153) (lf 927825091357048856)) (node (node (lf 59926672416811) (lf 8707628891700623392780) (lf 59926672416811) (lf 59926672416811)) (lf 1810645) (lf 3391829) (lf 1008922871206674460)))) (node (node (node (node (lf 1138823) (lf 86865714036766) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 765699907515662356) (lf 3288719405) (lf 3288719405)) (lf 1892581) (lf 3408241)) (node (node (lf 42334217707533) (lf 136347495432236) (lf 42334217707533) (lf 42334217707533)) (node (lf 35738356211743) (lf 8707655929791062081578) (lf 35738356211743) (lf 35738356211743)) (lf 8523735119) (lf 1116999922186387510)) (node (node (lf 10671562903) (lf 123151745286202) (lf 10671562903) (lf 10671562903)) (lf 42336231399437) (lf 17114816755) (lf 1008885487811166224)) (node (node (lf 1351717) (lf 738678308946083848) (lf 1351717) (lf 1351717)) (lf 1630359) (lf 3211559) (lf 900806791724777500))) (node (node (node (lf 11074117765) (lf 1116979577060163614) (lf 11074117765) (lf 11074117765)) (node (lf 1450152) (lf 1098968479770247204) (lf 1450152) (lf 1450152)) (lf 7315693637) (lf 3408255)) (node (node (lf 113809185431687) (lf 100059853537326) (lf 113809185431687) (lf 113809185431687)) (lf 139650796011678) (lf 663601) (lf 1117005970372755534)) (node (node (lf 720660063086346376) (lf 116553870311488) (lf 720660063086346376) (lf 720660063086346376)) (lf 8191291231262545068174) (lf 1040481) (lf 1143997876691763224)) (node (node (lf 26940786663433) (lf 936823494652919816) (lf 26940786663433) (lf 26940786663433)) (lf 15101272265) (lf 3326265) (lf 4295344156))) (node (node (node (lf 40133852274697) (lf 8264961092519480180776) (lf 40133852274697) (lf 40133852274697)) (node (lf 134152365310100) (lf 882802294725836848) (lf 134152365310100) (lf 134152365310100)) (lf 15638257831) (lf 1144021517937393688)) (node (node (lf 97317584773261) (lf 1117009263874179118) (lf 97317584773261) (lf 97317584773261)) (lf 1026930679425286276) (lf 16712114389) (lf 9371630615761105649680)) (node (node (lf 1279072873654468620) (lf 9371954905720602493000) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 6510223377) (lf 3178761) (lf 1008889885857529880)) (node (node (lf 792726454291169416) (lf 1044923083876270092) (lf 792726454291169416) (lf 792726454291169416)) (lf 1810587) (lf 3375437) (lf 123151745286172))) (node (node (node (lf 110512261177481) (lf 139646432821292) (lf 110512261177481) (lf 110512261177481)) (node (lf 66524816023593) (lf 6494001601647080685604) (lf 66524816023593) (lf 66524816023593)) (lf 16040960235) (lf 1008913529518686238)) (node (node (lf 46731190509573) (lf 9150485880549023481910) (lf 46731190509573) (lf 46731190509573)) (lf 99135754527527676485861384) (lf 8121131113) (lf 1143993478645383184)) (node (node (lf 88521357598865) (lf 950373879711924232) (lf 88521357598865) (lf 88521357598865)) (lf 9003002018649834406084) (lf 3375389) (lf 7822320290746845429784)) (node (node (lf 26941055082509) (lf 8707655913298387664908) (lf 26941055082509) (lf 26941055082509)) (lf 778271) (lf 3359063) (lf 1144037459110920220)))) (node (node (node (node (lf 1597579) (lf 1116979577060016158) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 1062937482922655764) (lf 4362477615) (lf 4362477615)) (lf 1925351) (lf 3277173)) (node (node (lf 9664831626) (lf 1144024264971190316) (lf 9664831626) (lf 9664831626)) (node (lf 34638576148527) (lf 8781695107665167712298) (lf 34638576148527) (lf 34638576148527)) (lf 140203773452495) (lf 116561319460922)) (node (node (lf 12282224791) (lf 136347495530554) (lf 12282224791) (lf 12282224791)) (lf 100344827939109294114947140) (lf 1941725) (lf 1116971880478769168)) (node (node (lf 1026913085091496068) (lf 1044923083607834632) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6510288981) (lf 3457325) (lf 1008893184392282140))) (node (node (node (lf 13221798021) (lf 9150539910550412492830) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1044926383753330726) (lf 1466419) (lf 1466419)) (lf 15906709733) (lf 954870333050617872)) (node (node (lf 1187857) (lf 136347495383086) (lf 1187857) (lf 1187857)) (lf 1441187619047669808) (lf 8255365235) (lf 1117009268907638868)) (node (node (lf 972865490711117960) (lf 954876376337989696) (lf 972865490711117960) (lf 972865490711117960)) (lf 5436465229) (lf 991297) (lf 756688303235072024)) (node (node (lf 26940786647049) (lf 8560226073697495678984) (lf 26940786647049) (lf 26940786647049)) (lf 14564270233) (lf 3408193) (lf 100059853537308))) (node (node (node (lf 79791760533807327459983364) (lf 927833887450071080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65424767508531) (lf 1098975076840013872) (lf 65424767508531) (lf 65424767508531)) (lf 8121032777) (lf 13086703644)) (node (node (lf 114909770817673) (lf 100059853570102) (lf 114909770817673) (lf 114909770817673)) (lf 6912811079) (lf 2023543) (lf 79169132396560)) (node (node (lf 10551960965571011592206) (lf 1144030862041055308) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 123709085524113) (lf 3408145) (lf 9150404799263056248856)) (node (node (lf 90068884478223274941366282) (lf 6493992581253686394892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321749) (lf 3490125) (lf 1117002666804314140))) (node (node (node (lf 2885804043) (lf 1144014369366392876) (lf 2885804043) (lf 2885804043)) (node (lf 11511308765289750265880) (lf 7010528450110397169700) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16846282987) (lf 4496818220)) (node (node (lf 14295408787) (lf 1144014369366573110) (lf 14295408787) (lf 14295408787)) (lf 8560262142083443769540) (lf 113643491687329514818043960) (lf 819734301314039824)) (node (node (lf 88521290481808) (lf 1044913185855528974) (lf 88521290481808) (lf 88521290481808)) (lf 9003002017000365523092) (lf 3522845) (lf 1008889885857775640)) (node (node (lf 11068532859376786292772) (lf 1062926485121597452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1826975) (lf 3391835) (lf 86864505962526)))) (node (node (node (node (lf 1409359877) (lf 927828389891932190) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 747687708834709540) (lf 35737416605713) (lf 35737416605713)) (lf 1990851) (lf 3375481)) (node (node (lf 25840603766799) (lf 1144027563506122796) (lf 25840603766799) (lf 25840603766799)) (node (lf 69823216705583) (lf 9003056039848619868208) (lf 69823216705583) (lf 69823216705583)) (lf 909421) (lf 109964249595968)) (node (node (lf 31337759301641) (lf 1117015860944044090) (lf 31337759301641) (lf 31337759301641)) (lf 100344827939109294114897932) (lf 1148555360443678942) (lf 9150539902853831098384)) (node (node (lf 819747502366670982) (lf 8560027915313891016712) (lf 819747502366670982) (lf 819747502366670982)) (lf 6510288921) (lf 3457327) (lf 1008898681950502940))) (node (node (node (lf 2617368583) (lf 9372062969021915398174) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 855777398426681386) (lf 16308953267) (lf 16308953267)) (lf 16443613413) (lf 107212584730648)) (node (node (lf 10035389090457605750796) (lf 116553870213166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1663171) (lf 66528306045013) (lf 1117015865977405536)) (node (node (lf 2080595987) (lf 1117009263874179136) (lf 2080595987) (lf 2080595987)) (lf 53331750395977) (lf 3187075) (lf 83565971079192)) (node (node (lf 57728186064937) (lf 720657313635139596) (lf 57728186064937) (lf 57728186064937)) (lf 1007709) (lf 3547567) (lf 4295442460))) (node (node (node (lf 79791760605869320014209028) (lf 100059182383148) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 855784546461073558) (lf 114359947362360) (lf 855784546461073558) (lf 855784546461073558)) (lf 136904835899561) (lf 136352529055772)) (node (node (lf 1204243) (lf 900819985864589366) (lf 1204243) (lf 1204243)) (lf 57729259987013) (lf 17114800375) (lf 711647910256951312)) (node (node (lf 105014166282395) (lf 8265096221399022469198) (lf 105014166282395) (lf 105014166282395)) (lf 1728707) (lf 3178773) (lf 1116976278525132824)) (node (node (lf 128654337392778) (lf 6494019602851450667020) (lf 128654337392778) (lf 128654337392778)) (lf 6241820701) (lf 3440975) (lf 136347495530524))) (node (node (node (lf 13624254603) (lf 123151745237036) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957909034) (lf 1044925280483213348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15772246187) (lf 13086752814)) (node (node (lf 14295408773) (lf 9150539923744552026166) (lf 14295408773) (lf 14295408773)) (lf 8560262142083443769480) (lf 1121531563521933528) (lf 9371765723749927010320)) (node (node (lf 303139) (lf 1044928579018317866) (lf 303139) (lf 303139)) (lf 680007) (lf 3473695) (lf 9371873814539030609944)) (node (node (lf 26941189349391) (lf 9003056020057410568204) (lf 26941189349391) (lf 26941189349391)) (lf 123709622460577) (lf 3408225) (lf 1144001175226777630))))) (node (node (node (node (node (lf 1106053) (lf 819741997895434270) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 855761998687174670) (lf 26941189365801) (lf 26941189365801)) (lf 1013431976446263456) (lf 3260771)) (node (node (lf 42333143932939) (lf 113254932676652) (lf 42333143932939) (lf 42333143932939)) (node (lf 35738356244511) (lf 6494019617145101828134) (lf 35738356244511) (lf 35738356244511)) (lf 1957999) (lf 107214598144054)) (node (node (lf 2080563219) (lf 109955995140154) (lf 2080563219) (lf 2080563219)) (lf 13893197963) (lf 2089211) (lf 79169937997840)) (node (node (lf 1368227) (lf 7674476113383164837896) (lf 1368227) (lf 1368227)) (lf 2023641) (lf 3309861) (lf 9371954879332323426328))) (node (node (node (lf 4630683653) (lf 9150485867354883948574) (lf 4630683653) (lf 4630683653)) (node (lf 3288670225) (lf 882795697656070180) (lf 3288670225) (lf 3288670225)) (lf 7047258181) (lf 3416479)) (node (node (lf 87420906365067) (lf 1144037459110920236) (lf 87420906365067) (lf 87420906365067)) (lf 140200551833759) (lf 7315726417) (lf 136352529055808)) (node (node (lf 84628054252196339615170568) (lf 1117002666804314176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 100949364644900102929432590) (lf 1040505) (lf 83567178907672)) (node (node (lf 26940786663461) (lf 7674638242969750470664) (lf 26940786663461) (lf 26940786663461)) (lf 14564368585) (lf 3424567) (lf 123151745122332))) (node (node (node (lf 13745036271621) (lf 1008898681950535720) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351829) (lf 1098971778305130538) (lf 1351829) (lf 1351829)) (lf 15369543845) (lf 1116982327987077144)) (node (node (lf 97317584773263) (lf 136347495530542) (lf 97317584773263) (lf 97317584773263)) (lf 97926681115943859833552900) (lf 16712114389) (lf 7822104113566684741648)) (node (node (lf 1279038238836817932) (lf 8265096218100487585864) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 5436448785) (lf 3326211) (lf 1116976278525018136)) (node (node (lf 97318121808009) (lf 801728703997820940) (lf 97318121808009) (lf 97318121808009)) (lf 104576584825608356753915930) (lf 3408201) (lf 5100797980))) (node (node (node (lf 92919001325701) (lf 116553870065708) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339772715033) (lf 1044949473497514064) (lf 31339772715033) (lf 31339772715033)) (lf 1117020816129196200) (lf 107212987432990)) (node (node (lf 46730922074131) (lf 1116992771199598646) (lf 46730922074131) (lf 46730922074131)) (lf 99135754527527676485877828) (lf 17114783927) (lf 79168729874448)) (node (node (lf 8191210140627843104910) (lf 9371954912317672259668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 102762089264516544363790356) (lf 3424537) (lf 954846689523925016)) (node (node (lf 24741897609229) (lf 792710503989641228) (lf 24741897609229) (lf 24741897609229)) (lf 794719) (lf 3424597) (lf 1117009263874179100)))) (node (node (node (node (lf 1597575) (lf 900806791725006878) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 792721505279934484) (lf 35737416622121) (lf 35737416622121)) (lf 1925349) (lf 3457393)) (node (node (lf 42334217805837) (lf 139646432968748) (lf 42334217805837) (lf 42334217805837)) (node (lf 69823350956087) (lf 1062942977796014122) (lf 69823350956087) (lf 69823350956087)) (lf 7449731119) (lf 1144021519950659638)) (node (node (lf 12282175639) (lf 136347495432250) (lf 12282175639) (lf 12282175639)) (lf 59928820162629) (lf 17114816747) (lf 1116971880478670864)) (node (node (lf 10773348921001831055364) (lf 765699906710355976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 2023575) (lf 3162411) (lf 86866519113756))) (node (node (node (lf 13221601413) (lf 1144001175227039774) (lf 13221601413) (lf 13221601413)) (node (lf 11879645328) (lf 765703206855852070) (lf 11879645328) (lf 11879645328)) (lf 7315693605) (lf 878301992559493136)) (node (node (lf 113810124972175) (lf 1116992771199516718) (lf 113810124972175) (lf 113810124972175)) (lf 17047216286) (lf 13577299093589848621104) (lf 1144027568137027662)) (node (node (lf 972865490711134356) (lf 123151745384512) (lf 972865490711134356) (lf 972865490711134356)) (lf 1712209) (lf 1040449) (lf 711652308303462424)) (node (node (lf 57727649128487) (lf 1044909887320424456) (lf 57727649128487) (lf 57727649128487)) (lf 16711950553) (lf 3359035) (lf 123151745138716))) (node (node (node (lf 40134926016521) (lf 9371765736944066543656) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 936845490254381104) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 107212987154460)) (node (node (lf 114909770817677) (lf 1117015860944044078) (lf 114909770817677) (lf 114909770817677)) (lf 8412670170696942895236) (lf 16443547861) (lf 711647907975233552)) (node (node (lf 10478164980977407000588) (lf 9372062992111659581512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 123709085573321) (lf 3293449) (lf 1116976278525034520)) (node (node (lf 1044928033423917192) (lf 1062937482385784844) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1663131) (lf 3391821) (lf 136347495432220))) (node (node (node (lf 110512261243017) (lf 100059853537324) (lf 110512261243017) (lf 110512261243017)) (node (lf 66524816023577) (lf 8560036937906308562980) (lf 66524816023577) (lf 66524816023577)) (lf 16846266603) (lf 1144021518340046878)) (node (node (lf 10182981044251920580612) (lf 9371846809433940754486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 128107132035269) (lf 8121131065) (lf 954842291477266448)) (node (node (lf 123705863954585) (lf 1004417075240370184) (lf 123705863954585) (lf 123705863954585)) (lf 8117540287063797563540) (lf 3391773) (lf 8265042148516679974936)) (node (node (lf 59926672416805) (lf 801717703244398604) (lf 59926672416805) (lf 59926672416805)) (lf 1843423) (lf 3424599) (lf 1144050653250650140)))) (node (node (node (node (lf 1597587) (lf 1144001175226892318) (lf 1597587) (lf 1597587)) (node (lf 3288719377) (lf 6272640663966070390804) (lf 3288719377) (lf 3288719377)) (lf 1892547) (lf 3309941)) (node (node (lf 9463480452) (lf 123151745384492) (lf 9463480452) (lf 9463480452)) (node (lf 34638576148511) (lf 1044931877552980016) (lf 34638576148511) (lf 34638576148511)) (lf 1144045712696983758) (lf 123158389325882)) (node (node (lf 12282159239) (lf 1008922871206674490) (lf 12282159239) (lf 12282159239)) (lf 100344237589254090412032012) (lf 137455329968348) (lf 1143993478645645328)) (node (node (lf 30239724216359) (lf 6125057697579801018376) (lf 30239724216359) (lf 30239724216359)) (lf 5973385289) (lf 3506477) (lf 1116979577059786780))) (node (node (node (lf 1105927) (lf 9371900839435329765406) (lf 1105927) (lf 1105927)) (node (lf 11289668611578869858322) (lf 792727003643379754) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 16443580645) (lf 1008913528579162128)) (node (node (lf 44531361898505) (lf 109955995140142) (lf 44531361898505) (lf 44531361898505)) (lf 565315) (lf 9224480056519836713138) (lf 1144030866671910996)) (node (node (lf 1269787) (lf 1117005965339246656) (lf 1269787) (lf 1269787)) (lf 44535523155985) (lf 8120967233) (lf 756688304577249304)) (node (node (lf 57727649128485) (lf 8707800026287440527368) (lf 57727649128485) (lf 57727649128485)) (lf 16711884953) (lf 3440961) (lf 1008906378532012060))) (node (node (node (lf 79791760605864921497911300) (lf 1144006672785080360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170178103) (lf 936846589766008882) (lf 65425170178103) (lf 65425170178103)) (lf 8121032745) (lf 4496818204)) (node (node (lf 114910844559497) (lf 1008906378532044854) (lf 114910844559497) (lf 114910844559497)) (lf 4899528711) (lf 8121147447) (lf 900799095143366672)) (node (node (lf 10551960982613777399830) (lf 1117015860944044108) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912791167120) (lf 3440913) (lf 9371765728147973521432)) (node (node (lf 11476942986) (lf 738667308461096972) (lf 11476942986) (lf 11476942986)) (lf 6510321741) (lf 3539277) (lf 1144024264971190300))) (node (node (node (lf 9597722763) (lf 4295442476) (lf 9597722763) (lf 9597722763)) (node (lf 34638576115755) (lf 8707628904894762926116) (lf 34638576115755) (lf 34638576115755)) (lf 16040943819) (lf 13086752812)) (node (node (lf 10268876933) (lf 9150512902146787754038) (lf 10268876933) (lf 10268876933)) (lf 7969930299079227113608) (lf 1121531563521933528) (lf 7822239221555506102288)) (node (node (lf 123156108132504) (lf 116009483894820) (lf 123156108132504) (lf 123156108132504)) (lf 778329) (lf 3359007) (lf 1116976278525280280)) (node (node (lf 11068532859376786292748) (lf 1098955282677432332) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1843297) (lf 3539291) (lf 86865713922078)))) (node (node (node (node (lf 2483101701) (lf 954849988058808350) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 765702107344224292) (lf 4362477613) (lf 4362477613)) (lf 1597603) (lf 3408249)) (node (node (lf 43432789811215) (lf 1008922871206674476) (lf 43432789811215) (lf 43432789811215)) (node (lf 69823216705567) (lf 8560226106682844512324) (lf 69823216705567) (lf 69823216705567)) (lf 7449976881) (lf 13086851136)) (node (node (lf 31337759285257) (lf 1144037459110920250) (lf 31337759285257) (lf 31337759285257)) (lf 61028197523471) (lf 1148555360443547838) (lf 9371900831738748370960)) (node (node (lf 1035927981128999074) (lf 6494001586253917896712) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8120901705) (lf 3178801) (lf 1116985074618007580))) (node (node (node (lf 11208351879) (lf 92363272060968) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 882798996190953514) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906676933) (lf 107212584779800)) (node (node (lf 10035389090457605750792) (lf 123151745286190) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1613893) (lf 1675405039932162148) (lf 1144037461594194016)) (node (node (lf 3959676955) (lf 1144030862041055296) (lf 3959676955) (lf 3959676955)) (lf 5436448841) (lf 3219847) (lf 819738698689380376)) (node (node (lf 57727649128457) (lf 738678309214519308) (lf 57727649128457) (lf 57727649128457)) (lf 761883) (lf 3178821) (lf 123151745237020))) (node (node (node (lf 84122371432583) (lf 4295344172) (lf 84122371432583) (lf 84122371432583)) (node (lf 1107986125593821334) (lf 127554087092280) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 136904835670185) (lf 139651063988252)) (node (node (lf 3422724115) (lf 100060658925622) (lf 3422724115) (lf 3422724115)) (lf 40136939708425) (lf 16712130791) (lf 9150296708473952649232)) (node (node (lf 105014166282391) (lf 9150539936938691559502) (lf 105014166282391) (lf 105014166282391)) (lf 1990867) (lf 3277077) (lf 1143997876692008984)) (node (node (lf 128654337392778) (lf 765688906225369100) (lf 128654337392778) (lf 128654337392778)) (lf 6241755165) (lf 3457359) (lf 139646433067036))) (node (node (node (lf 11476787339) (lf 136347495383084) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 1062939679261130788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1941613) (lf 123158389325870)) (node (node (lf 954846693886673028) (lf 9371900852629469298742) (lf 954846693886673028) (lf 954846693886673028)) (lf 8560262142083443753096) (lf 136905708339416) (lf 79169132642320)) (node (node (lf 319523) (lf 950367285326413872) (lf 319523) (lf 319523)) (lf 581655) (lf 3490079) (lf 8265096191712208519192)) (node (node (lf 61026184060971) (lf 738678309348737038) (lf 61026184060971) (lf 61026184060971)) (lf 1013431976714764496) (lf 3440993) (lf 819741997224280094))))) (node (node (node (node (node (lf 1138821) (lf 9150404802561591132190) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 8781505941087655018510) (lf 35737416622125) (lf 35737416622125)) (lf 942183) (lf 3309923)) (node (node (lf 24740957921293) (lf 116553870213164) (lf 24740957921293) (lf 24740957921293)) (node (lf 69823350956091) (lf 8560081975002093977638) (lf 69823350956091) (lf 69823350956091)) (lf 7449960527) (lf 954870335600754742)) (node (node (lf 2080563207) (lf 5100798010) (lf 2080563207) (lf 2080563207)) (lf 1053955576127045770) (lf 2056435) (lf 927820693310537744)) (node (node (lf 1400995) (lf 7674485120582419595272) (lf 1400995) (lf 1400995)) (lf 1777815) (lf 3326245) (lf 9372062965723380514840))) (node (node (node (lf 11074084997) (lf 9371846796239801221150) (lf 11074084997) (lf 11074084997)) (node (lf 4362477585) (lf 936838893184614436) (lf 4362477585) (lf 4362477585)) (lf 7047258149) (lf 3359103)) (node (node (lf 113809185431691) (lf 1144050653250650156) (lf 113809185431691) (lf 113809185431691)) (lf 12819284126) (lf 7315726385) (lf 139651063988288)) (node (node (lf 10330573028832560988168) (lf 1144024264971190336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 131405666967755) (lf 8523817057) (lf 1008889885857382424)) (node (node (lf 22542605918217) (lf 8560081958509419560968) (lf 22542605918217) (lf 22542605918217)) (lf 16711885013) (lf 3178809) (lf 136347495268380))) (node (node (node (lf 40133852209157) (lf 1116985074618040360) (lf 40133852209157) (lf 40133852209157)) (node (lf 2007205) (lf 801737501433020464) (lf 2007205) (lf 2007205)) (lf 7047274535) (lf 1116999920173121560)) (node (node (lf 88520417976457) (lf 1117005965339246638) (lf 88520417976457) (lf 88520417976457)) (lf 1026937276696404162) (lf 2040053) (lf 8264825971336519286800)) (node (node (lf 10478164980977407000588) (lf 9150539933640156676168) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 6510223433) (lf 3350935) (lf 1143997876691894296)) (node (node (lf 128104984289445) (lf 87970325921804) (lf 128104984289445) (lf 128104984289445)) (lf 1827037) (lf 3424585) (lf 113254932676636))) (node (node (node (lf 92919001391241) (lf 123151745138732) (lf 92919001391241) (lf 92919001391241)) (node (lf 66524279136281) (lf 1098992669026058320) (lf 66524279136281) (lf 66524279136281)) (lf 1117020815994978472) (lf 107212987531294)) (node (node (lf 46731190509587) (lf 1144014369366474806) (lf 46731190509587) (lf 46731190509587)) (lf 99135164195684672269221896) (lf 2039929) (lf 79169132527632)) (node (node (lf 8191210140627843072142) (lf 9372062998708729348180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 102762974726248130400632852) (lf 3473689) (lf 1116976278525181976)) (node (node (lf 59926403964965) (lf 7010555458514021908492) (lf 59926403964965) (lf 59926403964965)) (lf 778319) (lf 3473749) (lf 1144030862041055260)))) (node (node (node (node (lf 1204363) (lf 954849988058759198) (lf 1204363) (lf 1204363)) (node (lf 3288719401) (lf 936836693356052500) (lf 3288719401) (lf 3288719401)) (lf 1876163) (lf 3482023)) (node (node (lf 79174300680324) (lf 1008916274136809516) (lf 79174300680324) (lf 79174300680324)) (node (lf 35738356146207) (lf 8707718980185845383210) (lf 35738356146207) (lf 35738356146207)) (lf 69826438094895) (lf 10939269178)) (node (node (lf 10671546515) (lf 139646432968762) (lf 10671546515) (lf 10671546515)) (lf 44535388872717) (lf 2056429) (lf 1143993478645547024)) (node (node (lf 11342749829) (lf 792721504474628104) (lf 11342749829) (lf 11342749829)) (lf 9076798002143725928598) (lf 3375405) (lf 927828389891653660))) (node (node (node (lf 11074183301) (lf 9150512888952648220702) (lf 11074183301) (lf 11074183301)) (node (lf 1450128) (lf 792724804620124198) (lf 1450128) (lf 1450128)) (lf 7852564549) (lf 107212047908880)) (node (node (lf 7600770206283894702214) (lf 4295442478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4362592313) (lf 7986913395) (lf 1008922875703066708)) (node (node (lf 972861642219094152) (lf 136347495530560) (lf 972861642219094152) (lf 972861642219094152)) (lf 44535523156041) (lf 8523620417) (lf 9150296712871999160344)) (node (node (lf 31338833174537) (lf 7674701293364533772296) (lf 31338833174537) (lf 31338833174537)) (lf 15101272217) (lf 3350935) (lf 136347495284764))) (node (node (node (lf 40134926082057) (lf 1116985074618155048) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930803) (lf 1044931881311469616) (lf 34638441930803) (lf 34638441930803)) (lf 1908841) (lf 100066497314844)) (node (node (lf 114910844559501) (lf 1144037459110920238) (lf 114910844559501) (lf 114910844559501)) (lf 1026937276495052932) (lf 2007269) (lf 79167924437008)) (node (node (lf 1279072873654419468) (lf 1008922871206674508) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 114912858284177) (lf 3326217) (lf 819738699360550936)) (node (node (lf 1044931881915941000) (lf 1098966279404814348) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 2056347) (lf 3440973) (lf 139646432968732))) (node (node (node (lf 7379454313395251101828) (lf 1008906378532012076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 66524279021593) (lf 6494019616045590200356) (lf 66524279021593) (lf 66524279021593)) (lf 15906726091) (lf 4295327779)) (node (node (lf 10182981046450943836164) (lf 1008906378532192310) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 114912455598217) (lf 66528306077753) (lf 1008885487811018768)) (node (node (lf 123705863954577) (lf 950356287794053132) (lf 123705863954577) (lf 123705863954577)) (lf 9003002018649834406036) (lf 3440925) (lf 9150485864056349065240)) (node (node (lf 59926672416781) (lf 855760899175546892) (lf 59926672416781) (lf 59926672416781)) (lf 1827023) (lf 3539287) (lf 756691603112132638)))) (node (node (node (node (lf 7158066364012550996100) (lf 900806791725056030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 6567806583544469602324) (lf 35737416605737) (lf 35737416605737)) (lf 1892515) (lf 3342709)) (node (node (lf 9664831620) (lf 136347495530540) (lf 9664831620) (lf 9664831620)) (node (lf 69823216705591) (lf 1098975073886732336) (lf 69823216705591) (lf 69823216705591)) (lf 131407344877774) (lf 136352529055802)) (node (node (lf 6715326495144419672198) (lf 1117009263874179130) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100344827885064449117683724) (lf 2089087) (lf 9150512881256066826256)) (node (node (lf 88859811120682653817520134) (lf 6493992579054663139336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8120901717) (lf 3522861) (lf 1144001175226662940))) (node (node (node (lf 1006706695) (lf 9150593953745941037086) (lf 1006706695) (lf 1006706695)) (node (lf 11289920813158002606098) (lf 801734202898137130) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15638241477) (lf 1144021517400522768)) (node (node (lf 26939175837705) (lf 5100797998) (lf 26939175837705) (lf 26939175837705)) (lf 1614019) (lf 2007157) (lf 1117015860944044067)) (node (node (lf 2080612379) (lf 1144027563506122816) (lf 2080612379) (lf 2080612379)) (lf 5436465225) (lf 794689) (lf 8264898033328603856920)) (node (node (lf 31338833158153) (lf 8781587002582412951560) (lf 31338833158153) (lf 31338833158153)) (lf 778333) (lf 3473729) (lf 1116992771199516700))) (node (node (node (lf 79791760605869319544422404) (lf 9150593959243499175976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93696104730989123407757334) (lf 1044932980823097394) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047028777) (lf 13086752796)) (node (node (lf 114910844690577) (lf 1116992771199549494) (lf 114910844690577) (lf 114910844690577)) (lf 13893181639) (lf 8523800631) (lf 1116971880478375952)) (node (node (lf 10551960982613777399822) (lf 1144037459110920268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 696403) (lf 3457297) (lf 83567179153432)) (node (node (lf 15704875170) (lf 7010501415318493364236) (lf 15704875170) (lf 15704875170)) (lf 6510321693) (lf 3359055) (lf 116553870311452))) (node (node (node (lf 10403029131) (lf 109955995090988) (lf 10403029131) (lf 10403029131)) (node (lf 67624193450035) (lf 8560081973902582349860) (lf 67624193450035) (lf 67624193450035)) (lf 16040943787) (lf 123158389325868)) (node (node (lf 117108257235077) (lf 9371873831031705026614) (lf 117108257235077) (lf 117108257235077)) (lf 8560226109437932765320) (lf 136905708437736) (lf 8264961079325340647440)) (node (node (lf 123156108132496) (lf 122606553661476) (lf 123156108132496) (lf 123156108132496)) (lf 974937) (lf 3408159) (lf 1143997876692156440)) (node (node (lf 11068532859376786243596) (lf 7231979437793722482700) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12986944728738600517712) (lf 3318163) (lf 1008893184392396830)))) (node (node (node (node (lf 4630585349) (lf 1116979577060065310) (lf 4630585349) (lf 4630585349)) (node (lf 3288702993) (lf 792723705108496420) (lf 3288702993) (lf 3288702993)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 43433863553039) (lf 1117009263874179116) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307647519) (lf 8707908152260916215888) (lf 34638307647519) (lf 34638307647519)) (lf 909393) (lf 113262784528448)) (node (node (lf 10330428896601853558792) (lf 1144050653250650170) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 100949364644900102929465414) (lf 1148555359906676926) (lf 9150593946049359642640)) (node (node (lf 1035920284480454790) (lf 7674593206973476683784) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5973286937) (lf 3162419) (lf 1144006672784883740))) (node (node (node (lf 7305658333200028598407) (lf 900812289283031080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466533) (lf 936842191719497770) (lf 1466533) (lf 1466533)) (lf 15906676901) (lf 107212584878104)) (node (node (lf 10035389090457605734408) (lf 136347495432238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 46734412161093) (lf 13724918087124272316500) (lf 1144037463741677664)) (node (node (lf 10671579283) (lf 1117015860944044096) (lf 10671579283) (lf 10671579283)) (lf 44535388905489) (lf 3285391) (lf 83566776385560)) (node (node (lf 97318121824421) (lf 747685508469276684) (lf 97318121824421) (lf 97318121824421)) (lf 1007691) (lf 3260741) (lf 136347495383068))) (node (node (node (lf 92918464454791) (lf 109955994992684) (lf 92918464454791) (lf 92918464454791)) (node (lf 1107989974220062870) (lf 936856485370658884) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1117020816129425608) (lf 107212987383838)) (node (node (lf 10134659219) (lf 927841584031465526) (lf 10134659219) (lf 10134659219)) (lf 57729259986953) (lf 16712130743) (lf 9371657637358869921808)) (node (node (lf 105014032031887) (lf 9150593980134220103758) (lf 105014032031887) (lf 105014032031887)) (lf 1744981) (lf 3293461) (lf 900803493190172696)) (node (node (lf 26941055131685) (lf 7010528436916257636364) (lf 26941055131685) (lf 26941055131685)) (lf 15101305045) (lf 3539279) (lf 1117005965339246620))) (node (node (node (lf 11476885643) (lf 139646432919596) (lf 11476885643) (lf 11476885643)) (node (lf 1564735) (lf 1098968476816965668) (lf 1564735) (lf 1564735)) (lf 7315742797) (lf 139651063988270)) (node (node (lf 1237015) (lf 9150593966940080570422) (lf 1237015) (lf 1237015)) (lf 1663051) (lf 136905574121688) (lf 1116971880478621712)) (node (node (lf 352291) (lf 1004410480854859824) (lf 352291) (lf 352291)) (lf 103367511432038938879508502) (lf 3522847) (lf 9150539907251877609496)) (node (node (lf 25841409253391) (lf 765699907113009166) (lf 25841409253391) (lf 25841409253391)) (lf 8302034753247350751392) (lf 3473761) (lf 86865311285278))))))
set_option maxRecDepth 524288 in
private def p16561 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16924d4c5fd134b187c2b249a3801e0252422c35906dd0dae1ac836a8677131c26d833b09f110962358424908704e40a4433b87220ed41d383ad07620cea420c149107f151c2b14799826e040429c8154855b0ab409147338202184219dc845108620fc39983e507a60d5c3cc884101d20cec15f8365157e11ba4cfc4490866118a4c4c0e90b130d5c2c4498789b626161f885050a3925b61da812c92d7044c0b1455d876a15720a0c141014a05822cfc39906ae167a2dcc6010b71185e31486268c270fb42c6461187d60a1409e81548bcb0bac2f1c5e30b7b18942e245a18c3e17922cfc367024616762f186250ac516361d6853e8b130d9c2b4c5e50c3e15bc0a4455f8892146a2aec10d025915262dc83b70c0215f22a3c6250ad914fe1f084008a7b15d431485b08a7704dc55085398292143e2ba86290ad513fe1f183a706dd13de26d84a9899611c61d384f888df0e6c1fb446d860a2ab2234c4e50a3910962198482812f030404740938126001c04b4421876a04ba209c47103ad0dc622581c300790c461ef836e858b137c161c3b108ba13ea0fcc2b506220b12038c2b506c20b0a01dc5470c2d00d627b838509fd006600c8035134a00ec0e084a91365006601a807103f2006213ac46b090501ee29c8002803326ac00c8035134a0ac442e4071806a060c0eb847108ee01ea00cc035134a104c01a89a5048a262403880190042261421089b503c609d44d14071806a26941b88071130a1086015896b12da0254289850f00ed0b3e15a842f06c20b12038c245131201c428889b880e312dc01a89a503c2268c238896b01c601c411f89a9135603bc4d882b7059e2b342c541d3874a0dba077c0dd09620ad4217836103fa0b1404680ee80e300d44d281e11346060c0e9403b806a26940c180710842064c003802b130a07840f7803b134510860388035134a104e21f8371936a07bc0f18985134600ac13ac079012909b6311859e845315242b440ef898203bc0fdc53d0c29076e304861283770adc1674071848e26e401a89a5030625ac1228989135601c4015819308f610e44d889b306c206ec277884306e2211a038c9ab047e26a41228989048e26e40c18985004211ec4d882b5085e0d840fe82c500e20c444da843f08e2064c0e9c00703b501c64c2847b1362091c4dc842f048a262401082b506c208fc4d489ab03fa0b1406e84b1006a26940c189a303f609d421f8193000a01c429d855b0b3a184407680ef097e0224137826d045101c60388245131208fc4d480dd048e26e425881811356060c2c6859f03a608dc2348251136e267c226819e83fb037425881810b7a16fc29d853f0b3e157430981fd046d09d64d88985136a0c4443041fd897e099c076403d807a067a0fdc9a3006a26940fc81fb03fa00f44c341fd934600d44d2818303f207f40cf844d136d08d6311858883bb11b423783d08337045412f403b83ba26d201ac245131226ac0c1803b037e11ec4d88ad1046a26bc01a8193000a067c0cd844b049a09644d989a9084a037412389b906c213bc2588ad5046d08d601d8ad10b422b3a01ac2451312110c4dc803b037e11ec21c82f70abe26ac4d984ef0842102c20989a315a226c401282b5030606740cf8035007a261c039823504ea26bc12c89a901ba12c400184bf15a614e211ac24d048a262422189b9007606fc23d843905ee157c4d589b309de10845688acf135e096411a4413837e060c2094ad1837e060c0bf89a30827104c0c9840d03ad104e0028007033e104c0ec45a1837e060c13a89a303ae07542068007032509d613a85a0959f00ec0df8183159e001c00581930816067a567cacf00562b4211ac9a9096208d456ac4bf0b3e2b4e311861095a326440658090959f26ac567824f0b412b3e4c28245007606fc23d89b1048e08fc4c489b906c210bc01282b5135626a406e84b1046a167c29d855b0b7a184407780ed058a12fc046826f04da20f201dc03b048e26e211ac0dd0469169e2cf86230b4d00ee4cf803b0b4308fc4d4458b856e00cc22282ca8abf0d7c1b089b1056e00cc22282cc8a870adc0198445059d0dc61d383708a7b150c2af403b82fa09144c489ab01ba12c412882370b3e14ec308803b08f626c4217836105fb13b425f403b935609440be84b1048a262406e82370b4214f42c581a3038e26cc17e803b1322261c062822e959b0e94565c3e306dd11ee0c18033088a064a040c47b0102076a564c551158f18a42ba4ac5886e117a54fc43d0a29266e19e8453153d25fe42384571121077623881dc92fb183c2e441f9933e26940fc89a288cf0fb41d5835307fd1196233840b08c906960d681a5133512564bf897d071d11ce2398494954f2a9c0b484478282005a17ec447032d0bde17e838305ed11ce23a847307a12b0e1d9812e95830ecc0984abf8bf62af631285e295770f6c1b281471573179455bc61f0add2ad61eb814707ee2ace2b686250bf52ac61808314955f0eac1f6834d155a0f241fe4aad85ae0fb41a6832a955711dc0ee42ad8aea18a42b0425b84b6097427282ac82670ed4098412b82660e1c0954aa980fe076a553c10f027e05a2552c43508bd2a8e1138345011202ea550c3eb026e0ede145849c86eb0d5c1ba83b706cd1276084815480f726dc4da849d134901de03b807b07a1) (q (ReplayFast.packedGroup 6 0x834101873d0a0a2b6c13f899f04460fc417882b30b6618942b684db0e8609ac44e84c509f10bc639e873f10f616e41f083fd056616d430f85650a9104a64cf8203009a0cec58a82f1025215d429988a307560e8c18545758a661d12094c04d0676088c4cf8203041a0fc4299874511460f8429f83fd025205cc1a980d301ae1194448897f009e269a094c99f114605bc118812888ab0fac08081548253267c451833b009a080c58a816f02521ba2135c3db01d2210a101c04d04060ed41d785370b85080e1068983041a14141f8804d067614dc22a81390dca09ac13088a310e2088c1f0853f09ca05b40b883fd0a3a146c2eb86e9065a09fc24283eb0b9221a40ab85750af618a430785510b3602f40d782028dcb013422a8139041a14dc1f8833b0446170c29f816d02e2175c1f58285056616c4314857502ae14cc2e4c6e9013621a22e1c5331145115602682f18a6621f2106c04d067608344d982f1074e0eb41d884550b190bc619d804d041a26cc39e804d041a0cec4d9887f0a6e14b43a388a504460bc42e482b285e32ab42d885b50c52187c2ba8565160621cc55087fb02de1bac02482f110f2047a2a4c11f0092013c372835310ed0836026899f0a920ed41d7820c8a93013419d89e90a92098429685c28a9301344cf89e910fe04e419d8acb114a088c57587fb07d60a1458182b30a9221ca565c52d009921fe296887e93d301344d9c52d0a66229a284c5090a0e107a43cc0e310f1267e29b804c8b8f187c2e3436586ae03a44218ab906c91636447887b113a1d0c027826905e1115622a82690a5e1d1a22ac58d0a5e11524c1c4db160121e656588a08e7b09841348b030e7916e607180e9159621e22bec57d0b720aca313c18b01c6092a2e4c2810b872c0c439458d8a5e21fa2b9cb130565159e2e182e4894316ec2b9430b91220c2c44f44558e8e224c450830b809e0bc61ed80e9023e20fc42142258112225a106cae111450356130820c809b0cec06a804d0e8226cc44483ed07c20eb41fe832d06160d4c1a6888301261b9c118888507ba02241808049044a02fc4c1855305e218944f485cd09460c62185c9b311120fb406a83ad07c20c2c28284db0a36131c28a899f09e90c2e19d8881009a03544d9888910ea223418583dd11050c2e1f6858d075a115428183e908ae1d04027839f07c20fb41fe832d02720a5c13284d702062b642b085650ace18a430f860f0be2189c2aa85c90a322c3c17482eb094205bc1bd86e7078a0c2c05f49b3809a1d0406a833b07ca0f5c1cd8b07074e0ec4443888101d2013c1a3845708de17f430f85c70aca26ca583c33b01aa01343a0845507360f5c1f2826502062b642b2861f0bfa11bc1a0888286170c2c441404d809a0354579c4db15af0ed4580404d81aa0ed419d888d0a5622241f683e10b1a0ff457581710fea1b9c1128b0d110201345818875111a2bac3fa83ed0b1a05c437383b507c20ff4196813910da12742ba862916151156581886c841f131c01a40d58676222c58d874104de14c444483e108aa2c1c446850515e61fd456b83ed0676222c137816f0806119c4408465009e26b406a885d041e2a5258dcb1b0fea222c43a8139067614c444483ed07c211541d7840107fa05c43738225163a221404e888307ba2b942a986250ada2c5a58ec33b0dce0894118834d08ca220c049808913d12c6e57a8aeb11110ea644380f9875203e2234c3f3054a11a22e1c2210b852c661ab8364962f02240a54b1584d609a43a2459f81d2167a589c5470b652bce3a08101026e0fac0a883a115e615842b386290c1e15d42e4815504fe1d041d0845507c20fb458783850a3a2c46292888c961f1d041f6840107fa05cc196835306a22204442804f05a20ba2586c32d07d60d344418885091602741808ae516120c8a585c551017e02244414b098442154256bc33b0dce08941188ad711052c1e292888a959f0f745674b0581c613fa2c4c3db0b112c0e26f8b01898e13e257fc4db09f12bf615f82e495f70a8c42e4541800617dc2a040f989a203e257cc101024512761f582a109392bde4448af58a62222a579c10104de2b62578c5470aa52bbe4be85668baf1fe429987f48ab316ec2ac42218c52175a094c33b0442024c4f280890a66225a08fc12906f2047a576c16f0dcd2bae1f0884787da05b44234ae987860eec0a44ae7934a16d2565c35915950dde1bc837704ad2b960448335017508361068ae385120aca570c52911492b7e307860c95bb0e1c1c684f88a4f149c4464adb87e2136c28e4ad98246049c07180e9009e221c44081d386b20f8c26881d2959713145654abf87322afa56bc0930112279207cc35907c603e2569c10b07e605ac0b08131025a02945694ad581d2221c27fc4c709fd2b4e078805c95a303a40a44ab787ba02242b28ab7028d03ce07d80f3002d2b3e0448146958313944c2436f86b213441b7496b87da211a1e3c3cb078e25aa030c06915810176030805d002d2b361ab82bf06c5168e31485a2908f0ebc20045eb8c5217ac1bf45dd8c1e177241ec04b024d0cee41e833b0a66211a55fc0e902452ab61f6853e81f303e41b749b789be13e24d9c2e913630df409049af80960482424c13f002d13fe1ac84fe86230d64188457f8b7615fa19dc83d067614b442445a58c3e) (ReplayFast.packedGroup 6 0x220426583a705be12cc53240d9911214c40718047110e13fc445404791121d041cd831f008e08e41e983f70bf62af42f940479112222c06c831f07a61d041cd8043009a26441fb806b0bf617f44408abd0b8e26941b38121096e0df402340d991160c7c44483d306ae1d041cd83e50472010c026804102360fdc50785f90bf62af41b38b19057a10bc12a888105ba17ac25780d904a6090452a40d9809a068c25e8271007616aa041c1370a32054c041809901b117361f08400863f1d0407487a28473296c021c2390f461d04021888b07420c7c133886d0c0a0fe40b7835306a20fec3fa88831102221409b845305a2182422a85790b8e0b9415e82bf110e170e268836a863f08e43d187410086222c1d0860507f205bc1a9835107f61fd44418881110a04dc080830105a204ec443836f02461584563822102aa0c7c13f848509162234282851e86df038c1b7413b87ba03a455f82bf027513a615f8882860b15042e142398f461d04021888b074213a411c816f07c21fd409b8101060a099c436860908aa15e44d2812101c611be074888707460dba182c2390f4613a4021888b02de1fd43a081010742121c09342398f461d0444483d7071217ec2a38239108621d211cc7410086222c444846f04ce21b43d183890bfa171c0ba84e907420134338867501c603a444383e309a221141b98383074a0af444082e705d60b4427788850b1626e4056832b0496017c03183050472005a237c7410f460e242fe89a50b8e0f5c274804311160e84026846f023e0df407180e9110e13441f1837313560af403582e7110113a63d18043111618140b787f50c020dfe3a08101026e0fac1d0835707b603a42438abf04ce21b42e688810c1211542bb857f157a2c641b382dd09d20dfa304c27f15f62b0444645cd87c2149e1d583ee890f04dc2b08ac7090d02960528526833710dc16540a582260a94272819b0b9a0294079449989320c7a303c3a5108918160218af68c0317dc443419b8332066a2fbc3df07460fba2fac55f07aa220a2f9c4ed06cd17c613f8ac08bdf141428d45ed86020c7a1c4c3d70abd0bee035845d07120bea2cec4c509b30e9c01a84b386d6211422d818e8087010c204c3a7009a1314228803508b613fc1f1840889130dac42280fb0595114622e803488130dac0c7c031059502161d380e309962112021c7a30e82221c1cc83db01d2010c04280d301ae220c0c783f7111205bc1a987f51102040415f81210277167458c408580861e8c3a0888701d20f6c1cc804d110610240358881057e2c642f385e912fa08a44d882e6808f166c17440438f461d0444380e907b60e641ab84e70ce619bc02088830812035c0c783f7111205bc1a983510fea220444283eb026e04040218047057e0b4418085bb163202142f085e70bd22b1c11085bd0bd625f4114831f09660b9455f84510275063e4418741110e03a41ed8399009a17ec55e8b1906ce063c15f84b711020be61d8845d05f20e261c484fa88131e8c3a080e907b60e6402684091632178455e8ac70bf60fdc444816f0fea04dc080848782aa217414c887488130af415f825511010bde245831e84ab117417b418f809a063c0e7845d032310dc163418f8322063c0dd413b8912122c243840909b2170c12a854102761152026c04d0f45178e16b82f48baf0c4c18f82210b95174e1f587988ba30f6c4c445cd87e62a9a2ddc357157514661f28ab48827061c20941f9885607e20d2c1ab034908de0b6878882af0fac0ab4181830208da160c2b505810da61ab836886430f9c190436786ae0d9a1b1c35706c505661f5815882a70fac0a9432587d21462191c3e706490c7e1f3831e831b0f9c191417b82f606322cbc5bb0b2d172630785d08b27183c2c945578c1e155a0cbc61f032d151631285448b8318942e645918c4a16422dec6290b7916b631485ac8b3318a42cc45af8b5e17022a6c5f70a99136630484d880f7188c03d44d98c321362204c6050811170e3038408878b17d41e245bd8be20f122a2c5f307890dfe2f7837e832f17b41bf40038a8a000a0bec17d032d16e6084815587d605522afc39b07ef0f941fb43b787d60eda29fc3f10abd12d61f8853e859f0094167403d830a00f2201c18715550b1e15b82c6859b0adc166435d86ba12d20c9c1871551060e0c18192834306140d041d5830e0752200c3ed08050ffe1f6840087fb0fb41ff43ef87da0ff20cfc185033d06760c2819c86e70d641b9436d86b20db2183c2bb060d0b2615b82c885970adc165432b87de0caa202c3ed0809075e0c381d683b3061c0ec452387e2148a28dc3f10a35147e1f8851e803300644cc423d831208f20b3c3f302cd05861f9816082c70fcc0b1416587e6059228ec3f10a3914861f8852086e306141b84081830e02022cdc44f006905a61f981688b1b0b5c1a782fa88df0e6c1f28127135211ba1e3c2a5078d157e271855e8aeb1414234414187e605022b6c5c50ac604841be810105d21fd41a48aec8acb18042e94549896e00d2178c5bd0b9908362f182e484070294054801682530cec0268203133e04a410683a7075a0ec42c6420d841a14140948adb09b60fc428d848504fe080c026833b0e7a088c15985b70c1e183417883e107fa0cb4185c4c709ea1454227847d09590bc619d804d0252))) (q (q (ReplayFast.packedGroup 6 0x446014802d06d9043e0878203021e059c0b28111088d043e09f810f02c5051e1c983d70aee2b1c2a38abd0bf2051c58c830f07ed1266180818c86eb040c2e242f7867a0c0416882f680c70cf4180849900c50da604489ba845303a41cc813704510c8e1cb839d0ed50b8e1d5835308090b7e1ed81030b3d0b7609b845485b70e8402580aa855b0c8c0ac405f87b20afc02f422982120ab42dc412586ae0b6c2f085e9157a17ac114861d024a0b7c27942db86ae0dd41b482dd024a158411485eb0c420b6a16ec2dd05c617ac30d84f28bfb0424081872e8beb0cf420445f38206048a2f2c2bf1631173600381d88b8b040440345c3908204822d5c3ad1605142e2de856a89fb0e5403140038b5e000a191c2e70645136615d83d085b70b6c279444987a60fda1ffc45b006902f610a809b01790f0628e852115fe13f4286850b089210d420f43a98532055a0aac45d09f902161e0831880db04f41ff404389b2010c1d78aad09b2010c0b886e70f46220c044816d0fea0ebc1a2806d110202144458525073a114c4468155075116362498491083d0b2e21e82ca82ab14141ee8137057e16ec071856d0aee171417282eb06fa01040aa812f04fe0e3428e456d8a8e052a042c06d09b20f843d181290b3a01b444084d9008605c43d181290dce220c044809302da1fd41d78887057e083c2638b0308b621d457f886d058e0a5415589f680db010c26c83af07c20fbc0b887a302521b9c441834501120f740b687f5026e0d340368885060202742b680ff06fa2b0c19080e3010a17622b6c345060202740a985770af617042ee831909360632291c51b0a3a121413f85230645127609b849c8a9304dc0aa405f86c6017c18d45238bbe15fc0ab45198ad62b1c110836f86de054a220c441058d13ee071812e877f0efc18c44e9860216f2270c2d10bd913664448af5111214ac4468af3008512ce033812a895f1414243c4db0a3511be033813088db11f428a445182b60f4221dc44503750dfe085813086df0df4190420d857a0be2026c295027a16e2021c0430dce01341a28882809b013410683e106fe08340268613111610ec3a080430dce1e8c44380e906de220402584530812220a1b7c20d009a0f8417840858a8e051a026c88915ea013444383e30e821e8c02186e711120d2c1c485fb098a0e9c042836b057a220c129c08904a50bee0818267157d0b161528162809b222457a874111120e6c3d180e907ae010c373834b071217ec55e8b19057a0d9c25b85fd134a171c17d8741009a0be4162804110da040c09042fb9102012c1b7844f05f510ee106874107360e8444486131115102615f83d90bca2c621ffc29d08a90f9601682ca86ff0e8c1ff436f85d60ba41b089b085e30eac1ff427189ca0a94291420d84e20cb402186e70e8208341fc83fb11060bc444583a106fe221c3d183dd01120dbc0a785710a8e17241f28885069a220402584530ad90f9655882bd0b850dfe3a082f111160e8444180430dce0f643d1808901d2053c2b785a116320d9c15f84b71102220c138820d069a221418087410f4603a402186e701120f64178888b07f20cb458885050a2a11f40a7835d86320ce62e4857085e309c410683fb07f20134178888709fe13141b58031063f00d422e845b05950bc602186e711061e8c04483dd0e8203a417882fb0ade053a17dc741073216842a4836685e308343d1874101d20e6402186e711060224138832d009a113c22e888100960afc129856c85cf17742bd40b9813202e2138c741041a0f8412a888b0742010c37387a30bee0fbc44383ab07b603a4440804b08a615b443a85471085094e1ee85470b82051c1e083148477138411d835c841b010c0bc4115874e13fc26280e306d6048415e80f386fa0b9a055c10304ce049a053c43b09f5010e021832d041a1734441820d0f461d040b787f50202010c02686710cea0cf41998881110a0eac03582d70b1a117444583a1014e0f84129888706de121c091826710da134442280f3022a0664055803e814f029c2364255875a0fba129c741074208340b787f502021e8c021832d06fe03a42438120841b2bdc4448043009a0d1c19c8881110a01ac1d8845d0b19018e15f8b190626017e2e485e6808f0f6410640438086017c023888306a622041a888850e820e7c031888b08a6095416887a307ba094c106c2bf041a2c6212ac0e307c211bc3d14253910e03661d18aac814b0b94178831280c7017c021861280bf2224298874111120e6c0238043009a19c433a80a50bea17f44d280d90082017c03180c3024203fc08087f5028221240b040d99112029406c88870812222a11cc239098a0f8c26c4239898a114206cc88b0f460f5c3a0839b0bea17ec55e804d06ce2c6425b82bd05f213a444040a591161d040718ad50f45020e15f8a62808f011c1f080430802011e06c8047110e1d04444839b0472010c0268a0f04a6222c133886d0f460e242fc85fd158e269405287f50202020c0208120814b03ec33886750149094e06c8043141e011c443874111120e6c02686710cea1e8c1c485fd134a094c4c8812100be03fc08087f5028203ca129c7411112010c11c8047110e1e8c1c485fd0b8e17e41cd83e5009a046c1f183a709960bec440897906d60af412985eb05ca134c22784fa84a7) (ReplayFast.packedGroup 6 0xb1a202c3af080911e6067809284cb099429985310a4a2502037c9bb03f62712003c00b000e01ba0c0c4b10301109e213817a82b309440ac446f84c617ca171c16f05c5101e1a9852687c705c44b543cd873e20f2179c3dd05ea06a407182bd0bae0512174c35105e507ee06e8361096203b40fd84c084cb0994296853712d10996132893e846b125c28d414d86320ce40a6417d82de119a0acc23504da05f42038180821304f4084829502b1046e1cf837d02360ba20ebc47903ad0dbe1108ac706dd06361808335013e06345848ae487930f8c2828514871711bc3bb42f3815a0f340b783c907960cac1c58160827f04fc292886a827f21842c384b50a0a0f8406c82e305e60e14200886510be146c196835108a60afc242886309c20b442b3405d95a604fc02e468981d2174a0abc13d050a055a1dfc52b12790eee1df83ba879b05bc1e64461872a118208ac3e3022904961cf812481df008c077411186b2044209dc3990275011e19980468cff0e9c26289b68cef14dc38646758a6e14ac3874153813a054c0c64673889a125a338c04105f109962958942824f0124132812689b30a64469430586b61362181c30306090ea609e83a886df02741b743a981360ea2337c48b0f8d0d9e0748366874b21141b983a50b1514fe1a38341124110ce29f8433154a145230fc28b0c3d0b3622282cc8ca30a2c14887b8877f0a441df464f89a20bd2314c4b5070a2612052c3010149054e2ef857f02a50ab619b82d101460ab2312c48509c10ab614c848d0559188e589814a8773022415f85ba825700740bd40f58772052a032c06501ea04aa310c3dd011a052a2f3c5e702ad187e14788a88c3b021c0a54363857e0d8c270c32f09c1175e18083390629146604e83010a32052a1aec08906ba1022266c2a109990d8e2eb83628c3715642f44363872e0f641b14619860217d2307ca9d0c1b10f416346098a0a0a9c28e4561899e1582302c33d15f917e61a2808b0bf217d222fc3ab08bd102e19a8ab0814b0b4405243118816125a17ac3a306210b5e1d582d7069a0bd2300c33f017d17e605d85590ba905961a282bf02c917d61a2808b09020c622f3cac90175179652f819114c90c861f5832086f7139428d43218602027419a832102a60dec2a2857688bf0d341f744338866117a02dc30100b51776148828b12010cee19980a302b20b9c19d45d78bba179a2e8c301044216f41bd85ec8637103c20a845e862f0c5c1dc831a8a43073c0e5844b1549066e176819a8933026c10a80ba83330e1c1c2825d030a0662237c781057e1dc2224c4e50a4106660cc80168173010405c42098136082405d441f8136055a13ec1d104f90efe145828511b10eee224841f10290cee246849886430c0404e815305ce0c82111c223043a0cea1c7c3bb077d0ae615c835b071d06261f8835907c6141403b41858312061412e441f850a107a02dc35707b2151202cc6510c9e005a000c0590002016a1fec10d08dd0a1e14382810f710f361a883fd07060e1c19583cd02c111861ec85e4883f0a04143880888130f7458b43d3872a17d2191c39508110bbe14682ee81570e8405541b387e206ca179c3a1064501f603e81d4858b0eb457f425b82260b120fcc02303f109561f08254837b0c042eb405d82d6042c098814100b906ce1ad82b9076a136c1c741a987460f7c1b5406b856e0ae420a840f07560d4c17982f500d611820c1c1c503050696246848b0cfd061e0d48187034a29b40d989a0834f0fc41ad82b90327139412d41878352269c53b81a7150d051e1e981930379048e20f82b700120054009800d00c6061c29b852b0d4a1a9c0d8898715e61a8413f863d07260f4c32b80fd01d2051c33282a50d0608f433d81d903421a4408181390292010c2b781d1134a285c50a82510245051e074813708aa051c34e45c5876a2c0a2aec1c700550f0e1da835b0572137c12dc10d071d061e20f825b030d09ee089825e84b7018c35d86a3002a14b435f898715e605d4152823d04b5061e20f80630d761a8c29686bf030e096e34a898704fe0adc0d886b10d46002400a86590cee087412d868915e6190c131857304d5096e2638987054a2c0c01a8387076a0ec412d80fd08c607041254187856e06c43588009002a004c0068695047a090432c8677030e157433e864303a203a450540638a6614c4351404785a20f741cf82bf01d22c6402385e10442018a13cc27b078609e22dcc3990ba10f061d684db0781161e1d784b48873250c2478934830f061c0ec8419002d01e603c81d4805710e40158182807700ec2c3459f827a11522b6c4390392009c0c145618986107a279c81d057e205a266c29d11a5092e12c824a897b11340ce4477886212c425e444985220a34143880285df0a8414b880a82fb00e40be41bd8726112201ec44d007906e6177858a836b01542d7854e83630e9c1f184c506d5017e1ca805e814f10cc05341ad87c606ea0d4c1a9036a06b40de8994835306c40dc81a9133906c60d88996888f022405f43bd8ada15da1b6c3e3099a2a7c1b5430f8ac6151c0a241939566052a040c08108ee064c1e842eb83ce284a0d8c1b114d5080e23b81d6822301dc088808e829f0f74046814c828b05141de814e805f00bc1b941658742114c025812715de0baa0b1c3a10245)) (q (ReplayFast.packedGroup 6 0x13bc08e80dd0619007e23d81bf038e1114095823f034609142528a1114ae264c52e8a33023a006c06480390a9601441a4805680070094251800703d2078c00e8027143e26f41588a290006282408e802b1436070c1b889fd003e289c067822c803f00dc00f842b05c20b0405a84508057282408e81e9137a078c50f801f085600e40d78479144e0b840fc82c08007007401382b1000e009412082491456078c50f81e9137a00a403a89fd006e000c51084b1012600a400f842b0166033c51382e1058216fc2d781db0a9e014c02a811904de04cc07e400f82fe01cc01b807a8007007c21582b502fe003c06d808f0182033c4fe8a2700e600dc00182c0804f00942518027048a091c5348a5d003e284408e802b047e295a015c42b03f5009e012801f0856001c0f481e3048a009c4e389bb023a091c11f806f139d009e122801f085600ac12381c7047e29245068a53148e04740fd40258946001c0f481e3004a009c4c789810aba264a013c56d149e025c4e54025803a262c00e800703c6287c0f480971379008e04989bc800f009c51e842b000e0b6400e8a1d004609140128a0a804f007450e8445004e26342b6812b00e1009e51c801d143a11ec0138a2d037e0704038ca35094e2902013c01d143a11ec0d1800705b200e40388a0b0036047402b854b004e032606e815880e300741228a1c804709141238a0b148a01c41238a4506c20322003c01d143a091400e8a1d000e263450580230b1628f2064ca3903fa009e11f8a368047006c00e8a1d048e29142148a39047e04740fd8a36800f007450e856d1482001c2538a34800f007450e856d1482108c013812b038a110c2228a45147a001c4e0823f048a008a003c0c9000e023a00ec1ed03ce28d40f889c1003a263404bc0c9012500760f381f1138207b451a842d08fa062c00e809703a60ac40db8479147e0b8404980b30182033c4ff8a3f006e06d4160409788fa079c167809701be060c08e8a3881bf07b40f381f113820b3c04b802d003a28d4216818b02f616042c181db0562037c1248a4481bf09b408c8241146e0bac1af80fd001e036c07080df011e06041e0824d049e0a9c51d42eb89620bf204bc1e703e227040f68a35085a00b400e809702f50b3e0db8a38812f16142a68097059e014204bc03713fe01d603a8096859f02cc04941d383a62892158ca2303ce28e20fcc5af0a9e015a0e9ca6303ce28f20c1c2eb141504ce1af84be8047282c51b8a3906c2008c0fe81f88257009c0c1403b807604aa077c2cf010e022c3ed40b7848a0e92017c133012600840e980ef048a00cc01382b103c2282c51e898d016e14445228361005e0c2a167c713011a1b5a158c09302660ac428889ce8563024c01081d301de00cc09984b7056100be289802e83a7074c4e081df1379074e0f581e1143903be09980210126091c12280ef03a60ac64e7823f138a09144dd89c7139200941b0842f0a2607ec1b9811d09da0ac44c0893b0ada00d2077c23f048a091c01081e1148a28dc51c8a0b01de28f40e9c58b03a610ea010c093026628d428989c303ca287c288843f048a28341b7823f148e292401081bb0c0e162a010ca53141a00845258373059d0dbe529802f0066292c1b0830b010e022c3eb42cf86c210bc0fe830b01160b3a099c36f012604ca1b7c36f03de07a451a436f948607845284133938627340f189c081eb019c09940bb813a04dc043821b017615442a9836f0a8e03d2371cae7056505561d884df02a917862f08460805f00cc017425b84b60f3c234427184b60f3c138450787b603a414285d28477141c11d46e181d22c62162c4c705890a6e14d827c8bc3178411084e086cf0f6c1b346c5875a0f7c2fb85f3899621141b580fb0be51aee26881a88d47038c327463387622bfa318c4db0585187e578814488170f74044840a81ef0ebc1f083ef098a06c427f80f70be7066c01a45d782e2184a02ec3b500b910160b884048a3305b42c34335826e022419a85188b6f05c42c3457980ce04ba20fc28f083d14f6159853d0e6511d615f8a98860f11d4183422385160a1446b42198446010c10c821f0dc110c6218857910060a0c3fe457985020a243ff44518b5e153c029419387e2064a218c2850c3d0fe60f48a6e825710c40954327915e200414a88aa827f04fc193873a86ab0f841f74327845221ac0218af30a6621a2114c52d008504fe43387a1064621a41d68355008604fc193816f0fe60c8c43483ad026e098c14583b7045215e443289a50bee0f7c2658353108a217c071839f08dd0d56581885a864f0c8c4348255064621a409f811902e616dc1fc83ed00861b8c113822f10c20d5404980890a5a25bc43584db0bde261c282832708a116de02183ad0a5a21ac26d81550251169e26582f4864714cc021413f90c2169c39d861310d204fc371834507c20364178886510be114c025832301d21e822d3c3e112d5159e1d7817107f9149e0eb82030a350f0606580c102c10c3613985a703010c2e185870884fb04e413e430b861614dc38c430b861614b438e85330e36184c579817286170c2c299871a86170c2c296871c861718cc318830b054a0f02185c6f509b60eb428289870bde2bac12a83e104fe121436286ed065a098c10982b30b6e2b7c18542c1861a0b8416044c185da) (ReplayFast.packedGroup 6 0x1c09484190026105402c82d9063619ec0ec8497091a2a4c0e8804280b704f41564059800e1a9402c805b0c5d018e02c862f000e1a94229805b8d3601ac0314059800e04a402c805b015e1a9431e850507e20f8400e84690d06099c00a841b047a195c15d835b07a204d405983e70012004c34e8091060202244f68971019e271c0ad89ee819f0f7413b80ce815f0fc41f0850515d6007202dc00700c61a9202cc0070d4a14943534007800e044200fc50509b6106420a8234800f001c094801f00b2175c317405980b204fc332405987da0f0c34183e7056e054409e809d021215fc0d883e10cae0074350850106ae0f6c1e283010d39007e0038129003e199434e81330d4218f432b80e907b604e4180802b0c5e2b3c2b885c90bea010a015c16f0c25007e0038129056e007c0d883e104aa0cb431e86a1005618bc2038657008e1a6a015c2b703621a841ec8101060204f401581530a02140c24284870d4d00ae0808320803f1a74003c00702220eb400f802b160618e2015c01f02220fb4091812b02520adc0048015002600341e181b10bae0164343862d07b60cd4342401f8252001c091812b022200ac12683ed07c2175c00e850505560fb41f0801d0a0a003400980af002a050c142812905760d6c20a852d003e18dc04e81a5140d00ae12683ad07da04f41f382b7005606c426d86410c960134281857700b618fa091c537000e048c321852d022e192a091c4190836107420a840f027e048a060c16b018104fe0b68612825714dc33583ed07c20074282852d0cd903fe08581b2800f106c20e840f083210540038123026603fc09f83f50a5a045c32e8155025504fe29686b5022f136c09f811681ff0fd407f8103022e136c296812a800f14b4003811107da0f8400e850502ba141c32e4007825214b415b866d0a0a06c41f886690c9a007413583e10a8e19ac33385fb000d057615b81b10d69056615b815882571afc3468113025505660d886b0809f013c4d6415584c6014a09fc98702ba184a099c2b7099606a2095c4df022d04a634f84190836107420a840f0a66048c29686ab07da1ab41d686130a0a136c4c383e10572057400e41278a0a0072090c2b70d75045e1f683ad0571044620c841b083a1054207812281eb27544ee81e713e503b604680870e290386046814681bf033404940dd81ba13ac2768a9514f607ac4f840dd81ba037c2788a7f03d627d206fca8303d627ea06eca9b09e22a5a06dcaf1088d033e2de856b0811032609c839f057e022407485ba8183042c07a40b58a0a10ca04dc4c3047500a601489a301f9025e1f083e280230c8c008406f8c2e0c92008c011045201ba047c39f135d00460088229114d01ee152844880ef11ac18882748023010c28b806f002101d628a81850ac101ce1d18076805b0f740448137077a0eda008c505005a14cc3d380730ff22bac234874510e2098c03a83a30022227a03ac533005a01cc3fc8aeb0e8a1414234887104c61e9c1f083ed096a05bc374822700ea227c088822f044a279203ac02d15d61d14282846910e2098c08180e9157e158c2a38225028901ce29987a7005a054403a8077113e01cc13f828b158221c203bc3e107de12d4268803301f2193c07d836b02e60d4c1654073805a0f84299807507de0cb425a83f500361d1409f817100e501d6016838507460ebc4c2889f0e8a09fc00d4073912e00dc374406f805a0b143d4806f00e62262037c02d00de01cc375825507c204a42eb835106a61d1c44d8893008e16744504073858a00b2037c043005a089c1a282c500dd01c611789e480df00b41d6825507c204a4037874700e217cc4504071808601c4449845d02aa00d443984b704c60b7a038c0e90096118430d844680df04a405980930112010c0168aeb01ee22842e2820f0776116c22e82ab11260b1c15f89f6806f04dc04d803680af04dc2dc4039907e0482016c02d008600e429688a4805b010c29b802c807314dc021402d8646228c26d802d0646228c282803908d221bc021887b15e61d0c3d2805584c6040c029c26b107e2afa028c33b06660df429140398fee21ec01c84db130e2bcc263827f0e861e942388aff0b3e22741d8857701d2223c55e8461112900e619188a2806f085404485e6806713441e4402d89522272015c00d002a045c15c40278dc60f32012c37907ed008e08181268043067425e84e30bdd0076009801502860c1200dc3db0d1100661ee83348023040c55f85630a8e09ac43e400786620e22001c211091e0632000c01d000e07a400089bd000628940f18a1f08f2289c00c801b005a0adc4bb8975086e06b404a83e50376004403b84670312142422c8264803f0f442828472803712945144019803a001c00081e900450006001800703d2078c0008a4b1392006423c8a5e8033078c52581e9139215742528a608003001c0f1801d006611ec1228247034608fc00c8a4914a628345238429096203740008a4d094a293c0e481c1131e28bc08e801b019200e42a5855b00ae03b416c835f05990006019847b0346066c2c5843b0372008452782d906be263c05984ef097e0474000854d0c290066222823f08f6068c123824503d204ac0e381bf003e006423c8981138e272c4e789bb138a00944df401994ca296c52a8a670032283c518802584a2)))) (q (q (q (ReplayFast.packedGroup 6 0xb1406d807b0a6e1b1c11384af0e961d640bc822f01e3004410181d11469036e03d853701e2036c283801b051e22c206dc0db105103c60bc825b01d20e6429b8121130e09fc078826b027215bc2a385b90b8e26942d984b708de0acc37b8aff006a0ec422788e9011e0d2408d40f191aa098c371846e80f703c401580f10a6e01ea087c3b109e901ee03d874b042614142348751095e12144c3827f0eb2043c2b585470b3216b42d982b300220744100825104f1043e03d8759002207643b9407b8a6e136c0878113054a01ec23483cf0a1a05a412f80ad0ce5043e1cc83db130e09fc08788d502720d942dc84b715fe0ec447482bf11dd043e07483990206098c2378053134a22c42da81ee81e30b14078810f0a6e20a2087c98704fe006c29b877281e303c41628175130e14dc3ac810f054e0d7c2638b03076200d43b6844f057e0cf42f2801101fe054c0e88a3c821f14dc3a540f1858a036e4c3827f003603a41cc83db0a6e204409c83650b120afc25b86331045014605180508153040c131813b00a62032032c1d9067e036a01fc15f00ca24ec054803f0a32079a01fc8cb106624ec14783e107c600fc18540a980ca063449d40658a66066a01fc03701e9005e0b583fd070612cc033810d02820194078810f0332005c12c80a9007d079609c814a8337066c0af81e90b0e05b40b8881d061622ec07a817b1211066e292893c832f0acc2d9854703f105760ae82f082bf057c0f681e5032e057c131819b03e2232c10982890a5a259c48b8139056616c42d982210a8e07cc18581f9881203d20f9c3e102fa05bc1748947000e10044ae82d1090a0cb42f680f483e3066c0f2815f04c620cc09b83b705162b1c2d888cb03df084c15941e582be07940f6c5330efd07960af819b11f6245c0f288330aea079e296896683cb0794399419b8a66057a0cbc15f031b066c299896282bf03d449d8525127a07a40f388e10eca242409c815f0616065c0c68922832f0b6c2b185470811057e48480f50a0a0f841f6893b04ce135408183a1080e248c05a845303da05bc17484b50c52001c4998381070e09fc45d848507ce0b440a084e108060c1c2ed83d10b4a065c0af825712e607fc4bd41ed903a01342bb854703c507ae1c28608831b0c2c1f0845f126622ec10a818c83d324ec298893883cf24ec3b28525127a2b042ba827f121220742cf81e58aee151c07a81e383b200420e0c1c111f10786046848103a2082c0fa858f0b2a16b42b2838f0385077e151803683b704dc09c880e83b304e431041d5828a2bc405f41d38a1e0ea20e4c01100fa00060e88000838f04e430e41c583e608cc31341c3852609f20e0c53711c1066e29b819a837f06fc29783be837f14dc49e41bb810e05120cdc531127503d649580f50336254c296892a833714141f0892b0a662544053c3ad09b6121c2638515014e09d207ac537129d02560b683c7108d002e0cd8a8d01ea079453e4005800a002c04a41b9809a12743ae413587b204d20d7c0210245050e19e82bf062d00060008a4280ff050c0d7407d83aa01f403f8160835f06bc0dc81f107f106e64e981e713b506de2fd855e807700ec23b4007800e2ab201ec271007a059a0c6c48d031902f602080bc802b005424e41b587ba14ea0d9c0e9156e2afa0d7c14314f22a2c0f289ea835b188c15941a58ae618720d0c223100e0a044094115886204540d08293053e202a0d0c4d9100906760ce81a114e607a44eb41a183e2079c4ef419d93f22a040f28a8e833703d40f481f114e1063e0d4818f05e9062e55c84608313062445e8533119906262988537117d060e09c853907510606025844682ff10dc21a836a82f70a6401b415d880e05ca006c2c9001a0b1a0a9c4370981050e0a181eb03de078453a4143828627640ef89e28287078c0f689d0825704ac4984135872a2b3201bc345006d04ae2998958825300240bb4121844e084c37741178b1a12ba08ac431064d04461cc86e081ff139429340fd87320d9a058c39f022902be10f85f881230f9c2e8406387b213f200fc291099900562878408801b10342e6400987c210041aa83af02e5001e1c285ee800700240a88003000e1a44057869507da14a403186988013000c0038009001a005434a801f0a4a1a6200fc6530c760fcc15d835b07c2048428284690d260f4434083db01d204d442082fa802b002400680070d2a0ebc0b684b5000e1a6400185290d21004e26a81030bd5003600180070a6a1a42004c6650a66000e00180070cbe054c09581110b560024006852d0d19003600f812a8013001c33c800d082a0684009800301620a2c094841b002a028c11e82a7140628041288a04800702bc09581290286054c08b86350012190c07f86bf0cb21aa4001867c801302bc0a18117025604640bc8659023218d40048015002605641af80e901fa1aa40488368822f04ac0a98007022e14b434c4153800e1a420a1c12b0286184c088414382de044209fc069158504ce074846e8257001c34b412787ae2b42091c195040a2a12084c16b02160182057c3f50221016622b82e4800f04440038059021202bc29983ed056e196c32383e10a0a0074234868b04c6040c02986bb0d65042602c8007021214b436041098a660162067c2bf06c901ae1ee835c80c70f84093405980c6) (ReplayFast.packedGroup 6 0xec00b83e115d614b43c3872311a203a41cc812b005a025404f845f12c101ee03082e905c601ea04ac03b002e0f6c48f87870256033c4a6407b80c200ec00b8aeb0a5a1e1c0958961008e253203cc3e709d101a60ec895480c3005c01d826480ab03a40504053811201460c581448077015400b803b00c214b42d585d707b6014c02887010aee151c00880ed03c9014e113805280c3184c0b984c70b5614b4034403b80aa005c29685ab00562bac01d807a80ab14dc02a801707b6018429684c7119e20e448e809515ba02cc0c1817701c625b2030c055002e14b41da86bd119e1afc109805d0e422c0c4808289002208bc043891d055207444f380791511015600b80550a5a01841ed83990a6e240448e8b0306ca0ec44a582bf12ad015600b852d0a6e1e1402a891c80c314dc3c240538022131c56e8aeb0b560eec1078255065a0f6c04380530272071c0d6856b0ade15c456385a10aae02fc020842101c60184404861101760de447b834d11e60ee4476406187b614ec13087f108ba209c230882c80a7018440a8577026e151c30e403b8b56131c12a832d044e0f6c008808700761d5446c80e907320d940ea82bd00820124025884d05f223b201dc011010e131c1f083ad044e0f6c01d864b0c921d7409c81c7050215c40d285c904c213e401a873909ba116c22e85090ee214543bb847d028500ee074803b107e014a050c13707b605242b789a50732174c1578af8812b2b5c2e2891d0e421af435f890100ba0a0441c8011154214ec56380e30b62050406d885880f71c0437d80550d9501a612a832d07c20f6c1af835700560d4c1a883bb00d204e403d83eb0a0e1ddc3aa838b0ef606e418085770a8a1704280846d062501ee398882d01522022034c75d00362052030c81515422362029c1bb0021014637d8aa10dbd00f62b4846080770e64099402d8112187c551401780a601ec1ed802d021a139400b83af012a26142c3827f02e204a419680df007600f409c805100c2060c20f80e30af604bc2ab80bc80c301ec029802d021a005c2c3817109ca0ebc04a812901be00ec4c2827f065a00f4028813907c2231420480190ad615c44638ac70aae117c308844711860de402084fb0771014603d8053005a005c04a84e5130a09fc2c3817101be00ec01e813907c20f6c0aa882a807b204c4598037122500ee272810d030a0ebc0d380950b0e05c409485050a360f841af803b0de21b7409c871300a21c5c22f83290922124c3888561057e1454117860d092900ee1d7810d0dfe159c0b88913109e04b4098806101c60104488845707a5005e016807b002e1414234803d024214dc09b8955119a074c204401780f6005c33b871e802f14dc01684e50a0a147403d818900a6000c01e83db024204e413f810d049a046435c86b712aa084c028895f03c615ac2b78547158e171c2d085b30c22055c159837906fa041408380a1002e038c075813f0a8225242d482bf067a00ea00bc4611632005c4a440598c420042028c51d04fe014201ec07b02d100ee02c8272802f0af41d98069069e178a001c10d09ca0614152813b02d6059c01e80ad0006005a016c05300f600ec2c3816d02e200b446b88070df223c403d817b115900b601d80530b0e05b403d83db01aa057c550802d0aee244c2a381c70021057e1f083db102620ac09c8155811210242b885c9002212042fa81430602209422f882e81ab00ec029858702da01ec0b883db0dba04dc55085770a8e052c0778010818705c41d7810b02c2030c1bf400f801e1604213403b8a6e01ec01d805307b623fc41b8137154215dc56385470b62246c42180e30a0a255420480d50e3d036e10b80da81ab233415380d50a3a215c0a0c385071a15e2033c3430112051a01dc05300f60f6c29b801111fe23341448207123604e40e8803b0e3e021c0e381a50ad615c42cc85ad0b2609e40fa82510936080201dc01103a2042c0b5807d039228d4288822b148a068c03384b3131a09141208a1d007628da08dc6f905021bfa06fc213044e1bc2029c07b02aa014c272811b02821cbc1f0809b02ba1dbc2f783e10a0a1d343ad81390c8a191c05187790b1a133c28a843d08261d143ba81d1067a023415f8a91147a037c4f040a381460b4419b852282ab0e64029811b00f60f6c0a083e11582057413f801b102620941b282bf105505062ba805280b705bc12d405380f6014c3a9811b0eb6050439785fd07c205743b782a70e9a2614314805b070a05cc3bc835106a9050603d80530ea61d6c08d83db0e9a05043648775068a07843a2414187c205bc174817d028212d420087790ede1dd42ec85db07220cb41688301057e17042e382e509460c4a0a0c3e102de0ba40be80070ef21dbc312877480a7014c03d83750342006c0a04053823601ec0aa805311ae04e42dc850507c212dc28a822f02de0ba403b800682ab046c03d850507c2014c46b88ad027209ac10985b90ae212dc2c98515082611f443881d1146a07d40b780870df1014e07483990206098c2378053134a22cc2da821315c5050640381551025046e0af807b0236050413f801b02d10506560814082d314dc41b415f8aea050603d81210282015408d41418a6e23fa09dc4e5054a09ea090c5371235046e29b878282271d44130873681b70984159407b95e6)) (q (ReplayFast.packedGroup 6 0x4dc2ec85470c42010a01ec017080e24941f18767125e03a400b803d05d224d407685e0807b00f409b881e80af032400b814100ae00fc2fb83510166149409d893680af0f840a0840707c6032400b80b30a4a249c3b48047126e0ba441080570221052e09b803c8283032400b80590a4a1c3a09dc5f7065a1344008808d05e504d609c812f857e04ae074802d1572053a087c521021d03ae24080e785a206f2064c0c90fda14b43e640c98a66050202cc0590192039c49789430f9a2bac40f81df117d039e09780c980b20ebc299852512621f3c0448aeb06aa20841968137081215c42ab8499118102e6229839d01120f7415f80530c0a04d40a1831501d6039c16982d5097612e423f830280f30d340514069826e005202cc14b0256250c48685030ece24bc3e68139081215ac2b78571094216842ab8069124a032402c80f080d31f341ee83e90ece01e407885f7065a0d34034407981120f741ab802d078a01e415e8309126a2abc05c82d68257052c09585250ed104ae059814b0086022c09585f70c9e134419680e303520af40a081450ae2172424083168257010c04580f107b205040748053028a15c42e4813b07c2117c2928619126d02ce292812a80b317dc19680b3008601ec32784d101c606a40a282bd00b105560258600829714cc097c017025d050629287ce827f0db40c7412587ce049202bc4ed00ad04ee49385251249009e13181030502009a099c5330e5104c629987d2825f14b43f6412d820600e61cc80e900720512094c0e301d2169c49e4121857e1f0a08fc81d002e1e4208ec6fd002e1b4208dc6db002e1b3208cc817002e1e2a08bc703002e1b52089c9b5023a2862083c1070295016602c856e820f05141ed8106820b0b941688762803f007c08241118ed20434410410f8352073c0e582ed08962b12086c101026e0f6c0748841157d041e351803e820b0bbc40240fb81d20c3c55f402f845e00ba079c25d047e0732078c03f0f9103b621c88be80d704e403540df802e14cc29b87e881b7036c298867681b71c2c299871e81ab136c08740cf8cea1c2c2968720818722f400b87ac817b075c28d40bb8a661eda05bc52b0f9d02b629887cc81531f0c3e687c50f920d8c3e340a38cde1f3a050c0a1050e1f0414687b081431eec3e782970f65027e04f87ab044e1b3a04fc21504261b4a04ec78d0f160afc3c8409b8fba0afc3ea4097812e1eec14e87ce81331b4c04e87c6812f0a4414287c08123091c05b408f89e6206202cc04b073e171c4d2805880f7005c043808d0e090126387804910a901a649a848b01210166079808e80ab03a4029403b811a12040fa40178a66005a01bc3db00f500c61f184050796030a016c3db0221004e1d08012802f005c018803f01f200b405980550bee0cb406c83df006205cc268864f0352038c15e80370136094c2a9803b08be01a404c403b8a5a00ea01bc0d900670f7c1d1835907da1414019836d090609d40ee815b0a3d00b607c803700aa0364016803100b205bc37f811b0d921c4c13183dd01be0acc2d985470d46210a02cc03700aa00c4327809701c6026c0da80a0806f01542fb832d01b200b401888d700b204e405186f9044e23c404484090ae2155c55180bf013e05b401b409f8df20f7c3a9804b11d622b422f809f11e9028e02a80d907be05bc1f18096814314b441d40598a5a240a01bc02d006223c4456880700b200da04dc52d12b101a6044805507460f7c1f7832d00d102662968960807700c44a68787044e0d140c0402d8062005c01f802d0a5a03e402a80310c9e038c04b883b12b20f743c3803b11a1025e26881a90c9e03ec1f0803302ba0b2a016c52d006215d44ac83dd006214b402a857511a203e43c383a307c2134432781a9123e038c15e88430ae2155c2e4821307de2ab4196816f0e4600b4223840b0132012c4b08aaf129901a626882f280b30a24147880680ab005c018803f01f214dc01880550f0620dc48d87330aee151c034801080ab14dc0188265006201542ba88fe80ab00c448d88cd0506084c3c18017007e098c15984d10b6216cc2d685470b2200cc23e88a30386074457481c504f100ee14785d2806300ec362803b0b5600ec018801701ea015409b852d058a23f455085770a8e0162030c2e709c10156162852d106900ee00b80310a6e00ec33f80610076026c26f8159098e12bc2828af315fe19fc01a81750762232441886af03b624544a282130146256c078811708b608aa01dc055012e03e40ba80a10bba0aac11c803b14b102862968838812f0154030c52d12c9015627b8af3106223e43be8aa104c62b1c2d8898704fe0acc10e889c807700ec0894031802e015401886c50b562bac162830b0a5a23f43c08919044e0a040304095891205fc01a407b87ba03d2018c52d0061018609c8263032d0156296802b0063005c02a853712ca247407c895707ba13fc07188430a8e16cc2b789a50ad6168c0d88031098a0e9c3c28b03120211bc140826306ee0acc08f81ab063e216202ac01709ee03d44c382a50a6e2bcc1ee81c1130e09fc48a88c90efa04e41098263035a0234008403b84c609a442540178a5a018403d80170076015404b883b0e462344147803712b101562968054807b0f6c01e405580f600ec00b883b00aa1e1a03dc07b00c2) (ReplayFast.packedGroup 6 0x1f0a002c019001a0f842828011001205c420382c5004e02d400287250f9a1f243e1848107420f6419e8453057e002c1a880a50f8d002e229833d0c1e266a002c00d07c2002420382c5001e05c4282802700220064002800b06a2120400984850bde134c29983eb0fca1ca43ef87d306ae0f641cc8101057e0162009c5330e521efc3ef87d300c21cca005c15103d60d52002c00d0012004428283e101fe0dec00280cd01ae0d4403b8012800b00340078151001205c4282837b158213941f08407058a02d401383ed003a0d541c380050922124c03a851104ea002c21f80c7019600a40e7824b0045002e0048355070600141c38011001a14141bd8ac109ca0f8420382c5016a009c00c847d0a22183413a843f00160344062822b065603cc17f824b01c614cc3f287d3067a018a005c21d01ba1f943e9833d08e900161aa8387001a14141bd80ff09ca0f840048407058a05c405a8011003201dc28a8243048e092412e844d0016031c0658005039e067a005c481001601fc29980d10e521f7c199811280130044007815100320034004817301260fec57980f9003e00ac10e822f054e04544f3853301dd00ae19686d30f761ecc3e4808b043e120409e8295009a179c2bb80990b820d340a187c28047061c299879c803f0034579800f02a20024008850507c203fc04f822f00260034282837b0022144403b8275087e109419480dd032603bc4b7400f8032003400780d907c2001c178840100221214196801f06a2008c3c8878b013a1e3c1ec80ea80470034007861307c20bc4200801f06a22ab42828007090a0e1c06c80770a2a12dc05485330f7e07243d7401f801e2ab41c0800d0a0a0fb41f08007010200bc0084013803e1452007c00d001e05bc3c482c50025003e00683e10a0a029c0078789002714cc3ca400f80220f8400c800d02da15d401587cd0caa1b4c39287b304ce040c01987c9001e1f1c22f81650f85003e1ec83570902087c1a281030116099c1d083e7060202bc2fa85cb0b9e17542e08013134a165c305831d0156058c01181f503ee12b402280e5001d00ae0b68093005614cc36b402b8266004410d8019011600342ba80bb04c601c2013c3a309a204fa00fc24700fd006600682c50fb614cc3e2401587ba0234025400d807a009c00b83e104aa0034498801506a60f8c1a889270ed224dc0238079127900560138017001a00544108137126200f430983e10e1e05cc0448019081203dc49b8571127a117c2e48927028612040214015804e005c0068931007a00ac387808915d61da41ee85ab098e1b14094890f11ce24f4029813902060e642dd89270092170a006c03d04aa184c00a80cd07c20f8c01c802d004e005c2d586c50556007c021800d006e02344fb808f026e18842b58ac7093a11543a74037802e1d8404a80f4802b00f4013802d007200dc00b85ab0d8a083c155801f00d2024c021819100f627dc04782bf026e045c00a88da806f184c0b980170e0a206407b8037002e16ac48388dd0086071c287849c809712040a64039804e00b41f08407002e00f42d5820f0556007c049804308ba01ec10c823113cd00b601e8027005a00ac57580170b561b14021807b0072012c361830b023a04d408b404b95d600ac2d5807b007200dc12a832d002e01443b289231212087c025806480a3005c03580e900a201be48288db03c222d2035c0170ebe1d5c24081c70672050a01cc0170e0a1d8407a892111ba012c096402d807a009c1f0845f00562bac12a832d002e16ac26386c5008600dc03d806f005a0c2c499890909020c04035402d87d2005c1ab802d0e0e047418081390a06142c0ec402d86ae005c04d80e9073205142b78571134a16842e4802d057a186446f8103004600e4338885281370fa400b87630eae0c0409c85030a16071a037c0170e0a24a448388dd0916140c14b81c709ae01bc2b54049808208340244079899601e204bc017100a052c46d4095802e237440c82a1003501a600b811f061603d403488e080f30eb41ef809480db03f42f484a101d2005c0a2807b0085009e01e80270056175c03687970e561f3c2d580a10f821ee43d4873304c608742be406d804e00f412a83510056175c1f084070a5a1f1439287890f86028c3e384e10bbe15fc03687ba80b30c04168832f0bd6172c189400d8c1a150c006819c804f00f412a805900f21b643e78227004e2bac07b87970fce025c3dc86510f820aac0268ac70b62083c15980930022054c130808b0f3e27dc22e809a812f16ac01e402780f21f3c36c8227007a095439585ab0f72025c3f0834d0faa009c3e0409780b20c0403c87cf0e5600f402c85ab0f72098c36c822704aa0cb405080110566022c24085b30b8217d418b83d9057a06c43f340798a5a00f405880f70f92184c11b8aeb0da6095402c85ab041e2b5c3dd80970556024c008815309a6140c04589f700f20482058c52d007a01643dd85030e4a1b4c12a832d0b561ecc050801109ae022c10f848100f21f0c02581550aa615542e085c7134a050c05887c880f312040458255065a0d3403c87c7064a0c0431585c10bea0c5c1ec82bd03621f2201ac441032200d202cc7c50a5a1f7202bc139025500f602b80c9002e0164386892f12860f842038925007a24ec2fb80d906a205bc49a881f05ee))) (q (q (ReplayFast.packedGroup 5 0x11a413f820101aa23740ca845d10a1002e09c83d703b20524582800a8013007c3b4850508d214c43b384af0406002200fc0430a06007c2b585ad05361d2200fc1d90ec100761a08906801b14ac10786a70019006600e804311ca0064497401d800a062200cc34103c100263ab80430e9207443a78725098e006400481e10ec100663a787490086008411581230e69005647180170f69004e347869100b9004626483fe801f0a1410b82690a790036060805d0212104420b8462801703d409c81268013136c16183470ebd001e101807d071a02f2002c005002e003400383e10a0a0044005892f121a002409c83e3080e1d9c0138925025e00fa005c2c500190026008800d0a0a001c0028017125e1c34004890d068a207c23488e503c222fa004c137002e24bc3868089068a10242b88557093222fa003c005001a139c0038151001201cc01f4009800a001c09b84e7002e0f6c00483af07c20d541f18011065a01ec08385710aae1724005848102860c64180800f08be1c0c10488b4801f1c1c10488b880171c1424c88b680130e5c1af8005000e05442738017001a003c1f0815d002202d4004808d0902004c3af833d057e114c0a1800b0b9e0d442e3810480270544074810d0036099c13f8ac1012d002600b8761021a006c1338008801f00141ed800702a2005c006817307c218a4178801104fe01ec00d876100d61b0a003c4e7000a005c003803f07be024400780f907be03642fb84e702e61cb40ae80d301ae046408784530fde1194137804e801f0364019800c800f003400785b7000a005c007800710320d7c39683e102ba202c008808f00ad001e01882e3001a016c0b782e9000a005c1f08505000e10040088077065a145425b8013011a120402f806e8027005c3b088dd1252248407484d504ce040c092400f800a0f6c00b80131032198c330811b068a0f844058011038e15bc2b885c70b42172405c85f502320c04007401395d6001400b800d0aea004403d80150d86004c3794015802200342ba83e1003a001400b801508be006400f4015802200342ba801d000a005c00a801f8e9e1d243ab834503c10056002801100f6003428283e107b603a400c806d028a0eac25b857106aa14542e4832d08fa0214310856f134a005c07482fb11be0c0400a401d800a005c00687610aea004446e807b0025006600b8055120a236c09c810304ce06ca009c10304ce03ea007c45f103500262f888dc800b006400683ed000a03641f086130a0a2ab400382f108020e04008848501020cb4017835109020024009800f0fca14cc07840138f8e14cc3ef400f857e0f6407340098262) (ReplayFast.packedGroup 4 0x1448580c303a2082c49681d90076164c2b840018a6e0004001800715e602b2003c001016d000e00087c50e4a14ac3e783d5073600041a083f70bfe2b7c0218481015a010c26384af090a1eac105801e8003000c000880b07ae14ac298890f121a261c579827f0eae174c00d80e309fe2422001c139000603e4021852b00122bcc01f800700410026498893d000f0d0407040038002000c0108023000d000e1eb80430006261c13f80090ad6151c56385fb00160b742af83411031002e1eb872d0ec215241a0802480130764005876080070f5c001800b0a8e17ec2af852b068224c2003c5310ecd000e29587688003002407c800112120e4c08583d70086001c08e80870696087c1fb85fb0c06151c2ac8145017e038c02084210005001e00980038a622432000c139001203e4002800100062bcc01f80db00ce0082001c0f90086001406781bf010e0d2c0a340018012010c002810902d6003457980030312001c0e880010a26144405a8a45148213ac00c400d800a0034132400980121d5c00e83d70086157c2fd85470b82241c04686210902021200fc59b09590026004801f0042008e1eb804303b2151c1a081b6804314c4497401f8a5600241eb8043098e002c2b585470b3217ec2af8341008624c445b8505130e127c255853f03a2)) (q (ReplayFast.packedGroup 2 0x3c3cd8175000e1f6424085330fd2131c25784f70c62004401a87e30fa209d404140098006001400087270f96037c001800500021f643d284810f96001c28287bd095e11a410180c3002a07441318009002209d45464009802a030c3d2879b045606ba003c0050002000c3e5852d0fd5000e00b80430002) (ReplayFast.packedGroup 1 0x3000a0004004800715e6037c3e540098006001400087270f961ef400487930f4a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16561 : (runProg 6 (evenMask 217) (s16561,get4 s16561 0) p16561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5225 u87 87) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1170,Z7087,Z1170,Z1170⟩,(R Z2484 u128 128),Z3763⟩,⟨⟨(R u65 Z239 65),(R (R Z5464 u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1573,Z7464,Z1573,Z1573⟩,(R u56 Z2750 56),(R Z4472 u93 93)⟩,⟨⟨(R u43 Z519 43),Z5701,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u45 Z1892 45),Z3105,(R Z4858 u93 93)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6715 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2226 107),Z3488,Z5046⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5276 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1218,(R Z7296 u16 16),Z1218,Z1218⟩,Z2522,Z3864⟩,⟨⟨Z314,(R Z5498 u86 86),Z314,Z314⟩,Z1591,(R u64 (R u56 Z2849 56) 64),(R Z4568 u96 96)⟩,⟨⟨(R Z587 u16 16),(R (R Z5753 u96 96) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2018,(R Z3262 u128 128),Z4897⟩,⟨⟨(R Z988 u87 87),Z6801,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2252 43),Z3555,(R (R (R Z5088 u78 78) u86 86) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5319 u86 86) u102 102),Z141,Z141⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z7327 u16 16),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u113 Z2556 113),Z4100⟩,⟨⟨Z382,(R (R Z5550 u87 87) u96 96),Z382,Z382⟩,Z1754,(R (R Z2971 u26 26) u62 62),Z4728⟩,⟨⟨(R u109 Z659 109),(R Z5782 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u56 Z2063 56),Z3325,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨Z1019,(R Z6919 u16 16),Z1019,Z1019⟩,(R u45 Z2310 45),Z3641,(R (R Z5147 u78 78) u93 93)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5423 u86 86) u87 87) u102 102),Z178,Z178⟩,⟨Z1418,(R Z7378 u16 16),Z1418,Z1418⟩,(R Z2676 u120 120),(R Z4213 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z5666 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1850,(R u107 Z3041 107),(R Z4789 u96 96)⟩,⟨⟨Z772,Z5851,Z772,Z772⟩,Z2175,Z3432,(R (R Z5013 u96 96) u102 102)⟩,⟨⟨Z1098,Z6964,Z1098,Z1098⟩,(R u126 (R u109 Z2358 109) 126),Z3707,(R Z5177 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5257,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1204,(R Z7173 u16 16),Z1204,Z1204⟩,(R u49 Z2505 49),Z3823⟩,⟨⟨Z262,(R (R Z5468 u86 86) u96 96),Z262,Z262⟩,⟨Z1577,Z7570,Z1577,Z1577⟩,(R u56 Z2793 56),Z4496⟩,⟨⟨(R u43 Z531 43),(R (R Z5711 u93 93) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1944,(R u126 (R u109 Z3139 109) 126),(R Z4862 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6758,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2238 107),Z3498,(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5287 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R Z7302 u16 16),Z1222,Z1222⟩,(R u49 Z2527 49),Z3881⟩,⟨⟨Z331,(R (R Z5521 u87 87) u93 93),Z331,Z331⟩,(R (R (R Z1620 u87 87) u93 93) u96 96),(R u64 (R u56 Z2858 56) 64),(R Z4632 u102 102)⟩,⟨⟨(R Z591 u16 16),(R (R Z5761 u96 96) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2028,(R u64 Z3271 64),(R Z4918 u78 78)⟩,⟨⟨Z993,Z6833,Z993,Z993⟩,(R u107 Z2272 107),Z3586,(R (R Z5101 u78 78) u86 86)⟩⟩,⟨⟨⟨Z158,(R Z5326 u86 86),Z158,Z158⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z7333 u16 16) u92 92),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u113 Z2602 113),Z4118⟩,⟨⟨Z391,(R Z5572 u87 87),Z391,Z391⟩,(R Z1779 u102 102),(R u90 Z2987 90),Z4748⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5808,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u56 Z2068 56),Z3339,(R (R Z4969 u87 87) u96 96)⟩,⟨⟨Z1031,(R Z6925 u16 16),Z1031,Z1031⟩,(R u109 Z2315 109),Z3656,(R (R Z5151 u78 78) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z5428 u86 86) u87 87),Z185,Z185⟩,⟨Z1430,(R Z7390 u16 16),Z1430,Z1430⟩,(R u49 Z2694 49),Z4232⟩,⟨⟨Z472,Z5675,Z472,Z472⟩,Z1862,Z3056,(R Z4810 u86 86)⟩,⟨⟨Z776,Z5867,Z776,Z776⟩,Z2179,Z3439,(R Z5020 u96 96)⟩,⟨⟨Z1105,Z6977,Z1105,Z1105⟩,(R u45 (R u43 Z2394 43) 45),Z3715,(R Z5184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5263 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1209,(R Z7183 u16 16),Z1209,Z1209⟩,(R u113 Z2510 113),Z3842⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5478 u86 86),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1582,Z7612,Z1582,Z1582⟩,Z2827,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u107 Z556 107),(R Z5722 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1962,(R u126 (R u94 Z3202 94) 126),Z4873⟩,⟨⟨(R u90 Z924 90),(R Z6773 u16 16),(R u90 Z924 90),(R u90 Z924 90)⟩,Z2242,Z3528,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5298,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z7314 u16 16),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,(R u49 Z2531 49),Z4026⟩,⟨⟨(R Z352 u87 87),(R (R Z5537 u87 87) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u64 Z1643 64),(R u49 Z2902 49),Z4676⟩,⟨⟨(R Z616 u92 92),(R (R Z5767 u96 96) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2051,(R u64 (R u56 Z3281 56) 64),Z4936⟩,⟨⟨Z999,Z6863,Z999,Z999⟩,(R u107 Z2276 107),Z3614,(R (R Z5127 u78 78) u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z5374 u96 96) u102 102),Z162,Z162⟩,⟨Z1362,(R Z7339 u16 16),Z1362,Z1362⟩,(R u56 Z2640 56),(R Z4144 u78 78)⟩,⟨⟨Z396,(R Z5585 u87 87),Z396,Z396⟩,(R u43 Z1789 43),(R u126 (R u90 Z2991 90) 126),(R (R Z4757 u78 78) u93 93)⟩,⟨⟨Z724,(R Z5825 u102 102),Z724,Z724⟩,Z2084,Z3392,Z4997⟩,⟨⟨Z1044,Z6933,Z1044,Z1044⟩,(R u109 Z2328 109),Z3675,(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5451 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1435 u26 26),(R Z7413 u92 92),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u113 Z2714 113),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨(R u90 Z488 90),(R Z5684 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1882,(R u64 Z3070 64),(R Z4823 u87 87)⟩,⟨⟨Z821,(R Z6061 u92 92),Z821,Z821⟩,Z2205,Z3455,Z5028⟩,⟨⟨Z1114,(R Z6996 u92 92),Z1114,Z1114⟩,(R u109 (R u107 Z2420 107) 109),Z3733,Z5207⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5269 u96 96) u102 102),Z35,Z35⟩,⟨(R u56 Z1214 56),Z7279,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u113 Z2516 113),Z3855⟩,⟨⟨Z300,(R (R Z5487 u86 86) u102 102),Z300,Z300⟩,⟨Z1586,Z7667,Z1586,Z1586⟩,(R u56 Z2841 56),(R Z4552 u93 93)⟩,⟨⟨Z565,(R Z5742 u93 93),Z565,Z565⟩,Z1967,Z3237,Z4889⟩,⟨⟨Z970,Z6787,Z970,Z970⟩,(R u43 Z2246 43),Z3536,(R (R Z5073 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5306,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1283 90),(R (R Z7322 u16 16) u92 92),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2552 113),Z4076⟩,⟨⟨(R Z375 u16 16),(R (R Z5544 u87 87) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),Z2949,Z4699⟩,⟨⟨(R u45 Z628 45),(R Z5774 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u56 Z2057 56),Z3317,Z4951⟩,⟨⟨Z1005,Z6872,Z1005,Z1005⟩,(R u45 Z2299 45),Z3618,(R Z5137 u78 78)⟩⟩,⟨⟨⟨Z166,Z5411,Z166,Z166⟩,⟨Z1397,(R (R Z7354 u16 16) u92 92),Z1397,Z1397⟩,Z2662,(R Z4172 u78 78)⟩,⟨⟨Z401,(R Z5662 u93 93),Z401,Z401⟩,Z1837,Z3021,(R Z4767 u78 78)⟩,⟨⟨Z750,(R Z5836 u102 102),Z750,Z750⟩,(R u109 (R u107 Z2129 107) 109),Z3399,(R Z5007 u93 93)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6942,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u45 Z2334 45),Z3682,(R (R Z5167 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5458 u86 86) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1487 u30 30),Z7430,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2725 113),(R (R Z4380 u87 87) u93 93)⟩,⟨⟨(R u90 Z501 90),Z5693,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1887,(R (R Z3101 u92 92) u128 128),Z4846⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z6269 u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,(R u43 Z2214 43),Z3463,Z5039⟩,⟨⟨Z1149,Z7012,Z1149,Z1149⟩,Z2476,Z3758,(R Z5219 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5247 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1173,Z7120,Z1173,Z1173⟩,(R Z2485 u128 128),Z3764⟩,⟨⟨Z247,(R (R (R Z5465 u86 86) u96 96) u102 102),Z247,Z247⟩,⟨Z1574,Z7481,Z1574,Z1574⟩,(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z4476 u96 96)⟩,⟨⟨(R u43 Z522 43),Z5706,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u45 Z1899 45),(R u45 Z3121 45),(R Z4859 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6719,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2228 107),Z3493,Z5048⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1219 56),(R (R Z7297 u16 16) u92 92),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u49 Z2523 49),Z3866⟩,⟨⟨Z320,(R Z5500 u86 86),Z320,Z320⟩,Z1592,(R u64 (R u56 Z2851 56) 64),(R Z4572 u96 96)⟩,⟨⟨(R Z588 u16 16),(R Z5755 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2020,Z3263,Z4902⟩,⟨⟨Z989,Z6812,Z989,Z989⟩,(R u107 Z2269 107),Z3572,(R (R (R Z5092 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨Z150,(R Z5321 u86 86),Z150,Z150⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z7328 u16 16),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u113 Z2557 113),Z4104⟩,⟨⟨Z386,(R Z5556 u87 87),Z386,Z386⟩,Z1755,(R u126 (R u90 Z2979 90) 126),(R Z4741 u96 96)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5787 u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z2064,Z3326,(R Z4961 u86 86)⟩,⟨⟨Z1022,(R Z6920 u16 16),Z1022,Z1022⟩,(R u45 Z2311 45),Z3652,(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5424 u86 86) u87 87),Z179,Z179⟩,⟨Z1419,(R Z7379 u16 16),Z1419,Z1419⟩,(R Z2677 u120 120),(R Z4215 u96 96)⟩,⟨⟨Z459,(R Z5667 u96 96),Z459,Z459⟩,Z1853,(R u107 Z3042 107),(R (R Z4799 u86 86) u87 87)⟩,⟨⟨Z773,Z5854,Z773,Z773⟩,Z2176,Z3433,(R Z5014 u96 96)⟩,⟨⟨Z1099,Z6967,Z1099,Z1099⟩,(R u126 (R u109 Z2361 109) 126),Z3708,(R Z5178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5258 u93 93) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1205 56),(R Z7175 u16 16),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2506 113),Z3827⟩,⟨⟨Z263,(R (R Z5470 u86 86) u96 96),Z263,Z263⟩,⟨Z1578,Z7574,Z1578,Z1578⟩,(R u56 Z2795 56),Z4504⟩,⟨⟨(R u107 Z545 107),(R (R Z5712 u93 93) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1950,(R u109 Z3143 109),(R Z4863 u96 96)⟩,⟨⟨Z883,(R Z6764 u16 16),Z883,Z883⟩,(R u107 Z2239 107),Z3500,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5289 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R Z7305 u16 16),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩,(R u49 Z2528 49),Z3882⟩,⟨⟨Z333,(R (R Z5522 u87 87) u96 96),Z333,Z333⟩,(R (R Z1621 u93 93) u96 96),(R u64 (R u56 Z2860 56) 64),Z4664⟩,⟨⟨(R Z612 u92 92),(R (R Z5762 u96 96) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,Z2044,(R u64 (R u56 Z3272 56) 64),(R Z4920 u78 78)⟩,⟨⟨Z995,(R Z6842 u92 92),Z995,Z995⟩,(R u107 Z2273 107),Z3587,(R (R (R Z5105 u78 78) u87 87) u96 96)⟩⟩,⟨⟨⟨Z159,Z5358,Z159,Z159⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z7336 u16 16),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u113 Z2605 113),Z4120⟩,⟨⟨Z393,(R Z5574 u87 87),Z393,Z393⟩,(R Z1780 u102 102),(R u90 Z2988 90),Z4750⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5810,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u56 Z2069 56),Z3351,(R Z4974 u87 87)⟩,⟨⟨(R Z1036 u92 92),(R Z6927 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 Z2317 109),Z3671,(R (R Z5152 u78 78) u96 96)⟩⟩,⟨⟨⟨Z186,(R (R Z5430 u86 86) u87 87),Z186,Z186⟩,⟨Z1431,Z7399,Z1431,Z1431⟩,(R u113 Z2708 113),Z4236⟩,⟨⟨Z477,Z5677,Z477,Z477⟩,Z1863,(R u64 Z3063 64),(R Z4812 u86 86)⟩,⟨⟨Z808,Z6006,Z808,Z808⟩,Z2202,Z3451,Z5023⟩,⟨⟨Z1107,Z6978,Z1107,Z1107⟩,(R u45 (R u43 Z2395 43) 45),Z3716,(R Z5186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5265 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u56 Z1210 56),(R Z7184 u16 16),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2511 113),Z3847⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z5480 u86 86),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1583,Z7624,Z1583,Z1583⟩,Z2830,(R Z4532 u93 93)⟩,⟨⟨(R u107 Z557 107),(R (R Z5729 u93 93) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1964,(R u126 (R u94 Z3204 94) 126),(R Z4880 u102 102)⟩,⟨⟨(R Z932 u86 86),(R Z6774 u16 16),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u43 Z2243 43),Z3531,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5300,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z7315 u16 16),Z1254,Z1254⟩,(R u113 Z2549 113),Z4028⟩,⟨⟨Z353,(R (R Z5539 u87 87) u93 93),Z353,Z353⟩,(R (R Z1646 u16 16) u30 30),(R u49 Z2904 49),Z4684⟩,⟨⟨(R Z617 u92 92),(R Z5768 u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u56 Z2052 56),(R u64 (R u56 Z3282 56) 64),(R Z4937 u86 86)⟩,⟨⟨Z1001,Z6869,Z1001,Z1001⟩,(R u107 Z2277 107),Z3615,(R (R Z5128 u78 78) u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5375 u96 96),Z163,Z163⟩,⟨Z1364,(R Z7341 u16 16),Z1364,Z1364⟩,(R u56 Z2645 56),(R (R Z4148 u78 78) u93 93)⟩,⟨⟨Z397,(R (R Z5653 u93 93) u96 96),Z397,Z397⟩,(R u43 Z1792 43),Z2999,(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z5827 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2093,Z3393,Z4999⟩,⟨⟨Z1065,Z6934,Z1065,Z1065⟩,(R u45 Z2330 45),Z3677,(R Z5162 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5453 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1437 u26 26),Z7415,(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u113 Z2718 113),(R (R Z4331 u86 86) u96 96)⟩,⟨⟨(R u90 Z495 90),(R Z5686 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,Z1884,Z3076,(R Z4839 u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6149,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z2206,Z3458,(R Z5031 u102 102)⟩,⟨⟨(R Z1117 u30 30),(R Z6997 u92 92),(R Z1117 u30 30),(R Z1117 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3735,(R (R Z5208 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5270 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1215,(R Z7293 u16 16),Z1215,Z1215⟩,(R u113 Z2518 113),Z3858⟩,⟨⟨Z308,(R Z5493 u86 86),Z308,Z308⟩,⟨Z1587,Z7680,Z1587,Z1587⟩,(R u64 (R u56 Z2842 56) 64),(R Z4556 u96 96)⟩,⟨⟨Z573,(R Z5744 u93 93),Z573,Z573⟩,Z1969,(R Z3258 u128 128),Z4891⟩,⟨⟨(R Z983 u87 87),Z6788,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u43 Z2249 43),Z3540,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5311,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1284 90),(R Z7324 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u113 Z2553 113),(R Z4080 u93 93)⟩,⟨⟨(R Z377 u16 16),(R (R Z5545 u87 87) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),Z2960,Z4700⟩,⟨⟨(R u45 Z631 45),(R Z5776 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,Z2060,Z3318,(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z1007,(R Z6901 u16 16),Z1007,Z1007⟩,(R u45 Z2300 45),Z3620,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R Z5419 u86 86) u87 87),Z167,Z167⟩,⟨(R Z1407 u92 92),(R (R Z7356 u16 16) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2669,(R Z4180 u78 78)⟩,⟨⟨Z406,(R Z5663 u96 96),Z406,Z406⟩,Z1840,(R u107 Z3031 107),(R Z4774 u96 96)⟩,⟨⟨Z753,Z5838,Z753,Z753⟩,(R u109 (R u107 Z2139 107) 109),Z3412,(R Z5009 u93 93)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z6959,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u45 Z2336 45),Z3683,(R (R Z5169 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5459 u86 86) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1488 u30 30),(R Z7448 u92 92),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2726 113),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R u90 Z505 90),Z5695,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1888,(R Z3102 u92 92),Z4848⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6429,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2216 43),Z3464,Z5041⟩,⟨⟨Z1151,Z7029,Z1151,Z1151⟩,Z2479,Z3759,(R Z5221 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5248 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,(R Z7129 u92 92),Z1202,Z1202⟩,(R Z2486 u128 128),Z3771⟩,⟨⟨Z256,(R (R Z5466 u86 86) u96 96),Z256,Z256⟩,⟨Z1575,Z7489,Z1575,Z1575⟩,Z2787,(R Z4484 u102 102)⟩,⟨⟨(R u43 Z525 43),(R (R Z5708 u93 93) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u109 Z1931 109),(R u126 (R u109 Z3134 109) 126),(R (R Z4860 u96 96) u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6725,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2229 107),Z3495,Z5050⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5282,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1220 56),(R Z7300 u16 16),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z328,(R Z5502 u86 86),Z328,Z328⟩,Z1617,(R u56 Z2852 56),(R Z4580 u96 96)⟩,⟨⟨Z589,(R Z5758 u96 96),Z589,Z589⟩,Z2021,(R u64 (R u56 Z3269 56) 64),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z990,Z6823,Z990,Z990⟩,(R u107 Z2270 107),Z3575,(R (R Z5097 u78 78) u86 86)⟩⟩,⟨⟨⟨Z152,(R Z5322 u86 86),Z152,Z152⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z7330 u16 16),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u113 Z2558 113),Z4110⟩,⟨⟨Z387,(R (R Z5563 u87 87) u102 102),Z387,Z387⟩,Z1756,(R u126 Z2984 126),Z4745⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5802,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u56 Z2065 56),Z3327,(R Z4963 u86 86)⟩,⟨⟨Z1027,(R Z6921 u16 16),Z1027,Z1027⟩,(R u45 Z2312 45),Z3653,(R (R (R Z5149 u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨Z181,(R (R Z5425 u86 86) u87 87),Z181,Z181⟩,⟨Z1421,(R Z7383 u16 16),Z1421,Z1421⟩,(R Z2679 u120 120),(R Z4216 u96 96)⟩,⟨⟨Z463,(R Z5669 u96 96),Z463,Z463⟩,Z1858,(R u107 Z3044 107),(R (R Z4802 u86 86) u93 93)⟩,⟨⟨Z774,Z5856,Z774,Z774⟩,Z2177,Z3434,(R Z5015 u96 96)⟩,⟨⟨Z1101,(R Z6972 u92 92),Z1101,Z1101⟩,(R u45 (R u43 Z2383 43) 45),Z3710,(R Z5180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5259 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z7176 u16 16),Z1206,Z1206⟩,(R u113 Z2507 113),Z3829⟩,⟨⟨Z267,(R (R Z5472 u86 86) u96 96),Z267,Z267⟩,⟨Z1579,(R Z7593 u92 92),Z1579,Z1579⟩,(R u56 Z2797 56),Z4512⟩,⟨⟨(R u107 Z548 107),(R (R Z5714 u93 93) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1955,(R u109 Z3145 109),(R Z4865 u96 96)⟩,⟨⟨(R Z907 u26 26),(R Z6766 u16 16),(R Z907 u26 26),(R Z907 u26 26)⟩,(R u107 Z2240 107),Z3517,(R (R Z5065 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5291 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R Z7307 u16 16),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,(R u49 Z2529 49),Z4004⟩,⟨⟨Z335,(R Z5529 u87 87),Z335,Z335⟩,(R (R (R Z1622 u87 87) u93 93) u96 96),(R u56 Z2863 56),Z4672⟩,⟨⟨(R Z614 u92 92),(R (R Z5763 u96 96) u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2049,(R u64 (R u56 Z3273 56) 64),(R Z4927 u96 96)⟩,⟨⟨Z996,(R Z6843 u92 92),Z996,Z996⟩,(R u107 Z2274 107),Z3589,(R (R Z5110 u78 78) u87 87)⟩⟩,⟨⟨⟨Z160,Z5362,Z160,Z160⟩,⟨Z1360,(R Z7337 u16 16),Z1360,Z1360⟩,(R u113 Z2614 113),(R Z4124 u78 78)⟩,⟨⟨Z394,(R Z5578 u87 87),Z394,Z394⟩,Z1781,(R u126 Z2989 126),(R Z4751 u78 78)⟩,⟨⟨(R Z696 u30 30),Z5815,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2080,Z3357,(R Z4976 u87 87)⟩,⟨⟨(R Z1039 u92 92),(R Z6928 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2326 109),Z3672,(R (R Z5154 u78 78) u96 96)⟩⟩,⟨⟨⟨Z187,(R (R Z5444 u86 86) u96 96),Z187,Z187⟩,⟨Z1432,Z7406,Z1432,Z1432⟩,(R u113 Z2712 113),Z4252⟩,⟨⟨(R Z483 u26 26),Z5679,(R Z483 u26 26),(R Z483 u26 26)⟩,Z1875,(R u64 Z3065 64),(R Z4820 u87 87)⟩,⟨⟨Z810,Z6008,Z810,Z810⟩,Z2203,Z3452,Z5024⟩,⟨⟨Z1108,(R Z6982 u92 92),Z1108,Z1108⟩,(R u109 (R u107 Z2409 107) 109),Z3719,(R Z5191 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5267 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1211 56),Z7202,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u113 Z2513 113),Z3848⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z5483 u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1584,(R Z7647 u92 92),Z1584,Z1584⟩,(R Z2834 u120 120),(R Z4536 u93 93)⟩,⟨⟨(R u107 Z558 107),(R Z5738 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1965,(R (R u126 Z3205 126) u128 128),(R Z4882 u102 102)⟩,⟨⟨Z941,Z6779,Z941,Z941⟩,(R u43 Z2244 43),Z3533,(R Z5070 u78 78)⟩⟩,⟨⟨⟨Z88,Z5302,Z88,Z88⟩,⟨(R Z1275 u26 26),(R Z7320 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u113 Z2550 113),Z4032⟩,⟨⟨Z360,(R (R Z5542 u87 87) u96 96),Z360,Z360⟩,(R u49 (R u1 Z1688 1) 49),Z2942,Z4692⟩,⟨⟨Z618,(R Z5771 u96 96),Z618,Z618⟩,Z2053,(R u64 Z3283 64),(R Z4942 u96 96)⟩,⟨⟨Z1002,Z6870,Z1002,Z1002⟩,(R u107 Z2278 107),Z3616,(R Z5133 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5381 u96 96),Z164,Z164⟩,⟨Z1367,(R Z7347 u16 16),Z1367,Z1367⟩,(R u56 Z2646 56),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨Z398,(R Z5658 u93 93),Z398,Z398⟩,(R u43 Z1793 43),(R u43 Z3009 43),(R Z4759 u78 78)⟩,⟨⟨(R Z747 u16 16),(R Z5829 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z2098 u102 102) u120 120),Z3394,Z5001⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z6936 u92 92),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,(R u45 Z2331 45),Z3679,(R Z5164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1477,Z7419,Z1477,Z1477⟩,(R u113 Z2719 113),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R u90 Z499 90),Z5690,(R u90 Z499 90),(R u90 Z499 90)⟩,Z1885,(R Z3099 u128 128),Z4843⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z6234 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u43 Z2211 43),Z3460,(R Z5033 u102 102)⟩,⟨⟨(R Z1119 u30 30),(R Z6999 u92 92),(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2435,Z3741,(R (R Z5212 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5271 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1216 56),(R Z7294 u16 16),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u113 Z2520 113),Z3859⟩,⟨⟨Z309,(R Z5494 u86 86),Z309,Z309⟩,⟨Z1588,Z7818,Z1588,Z1588⟩,(R u56 Z2844 56),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨Z579,(R Z5746 u93 93),Z579,Z579⟩,Z2015,(R Z3260 u128 128),Z4893⟩,⟨⟨(R Z984 u87 87),Z6794,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2250 43),Z3545,(R Z5085 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5317 u86 86) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1306 u93 93),(R Z7325 u16 16),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u113 Z2554 113),(R Z4084 u96 96)⟩,⟨⟨(R Z378 u16 16),(R (R Z5546 u87 87) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1731,(R (R Z2968 u26 26) u62 62),Z4706⟩,⟨⟨(R u45 Z634 45),(R Z5778 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u56 Z2061 56),Z3320,(R Z4954 u86 86)⟩,⟨⟨Z1008,(R Z6917 u16 16),Z1008,Z1008⟩,(R u45 Z2301 45),Z3632,(R (R Z5143 u78 78) u93 93)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5421 u86 86) u87 87) u96 96),Z172,Z172⟩,⟨(R Z1410 u92 92),(R (R Z7357 u16 16) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2674,(R Z4188 u78 78)⟩,⟨⟨(R u1 Z414 1),(R (R Z5664 u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1841,(R u107 Z3033 107),Z4781⟩,⟨⟨Z756,Z5840,Z756,Z756⟩,(R u109 (R u107 Z2140 107) 109),Z3417,(R Z5011 u93 93)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z6961 u92 92),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u45 Z2338 45),Z3684,(R (R Z5171 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5461 u86 86) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1490 u30 30),(R Z7449 u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2734,(R Z4404 u87 87)⟩,⟨⟨(R Z507 u78 78),Z5697,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1889,(R (R Z3103 u92 92) u128 128),(R (R Z4849 u93 93) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2223 43),Z3465,Z5042⟩,⟨⟨Z1152,(R Z7053 u16 16),Z1152,Z1152⟩,(R Z2482 u128 128),Z3760,(R Z5223 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5255,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,Z7149,Z1203,Z1203⟩,(R u49 Z2496 49),Z3773⟩,⟨⟨Z261,(R (R Z5467 u86 86) u96 96),Z261,Z261⟩,⟨Z1576,Z7507,Z1576,Z1576⟩,(R u56 Z2790 56),Z4492⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5709 u93 93) u96 96) u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,(R Z1939 u102 102),(R u126 (R u109 Z3137 109) 126),(R Z4861 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6742,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2230 107),Z3496,Z5055⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1221 56),(R Z7301 u16 16),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u49 Z2526 49),Z3880⟩,⟨⟨Z330,(R Z5507 u86 86),Z330,Z330⟩,(R (R (R Z1619 u87 87) u93 93) u96 96),(R u56 Z2853 56),(R Z4588 u96 96)⟩,⟨⟨(R Z590 u16 16),(R Z5760 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2025,(R u64 Z3270 64),(R Z4916 u78 78)⟩,⟨⟨Z992,Z6824,Z992,Z992⟩,(R u107 Z2271 107),Z3581,(R (R Z5099 u78 78) u86 86)⟩⟩,⟨⟨⟨Z156,(R Z5324 u86 86),Z156,Z156⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z7332 u16 16),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u49 Z2579 49),Z4112⟩,⟨⟨Z390,(R Z5569 u87 87),Z390,Z390⟩,(R Z1778 u102 102),(R u126 (R u90 Z2985 90) 126),Z4746⟩,⟨⟨(R Z693 u16 16),Z5804,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u56 Z2066 56),Z3328,(R Z4965 u86 86)⟩,⟨⟨Z1028,(R (R Z6922 u16 16) u92 92),Z1028,Z1028⟩,(R u109 Z2313 109),Z3654,(R (R Z5150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z184,(R (R Z5426 u86 86) u87 87),Z184,Z184⟩,⟨Z1423,(R Z7386 u16 16),Z1423,Z1423⟩,(R Z2680 u120 120),(R Z4224 u102 102)⟩,⟨⟨Z466,(R Z5671 u96 96),Z466,Z466⟩,Z1859,Z3052,(R (R Z4803 u86 86) u96 96)⟩,⟨⟨Z775,Z5861,Z775,Z775⟩,Z2178,Z3436,(R Z5018 u96 96)⟩,⟨⟨Z1102,Z6974,Z1102,Z1102⟩,(R u45 (R u43 Z2393 43) 45),Z3712,(R Z5182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5262 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1208 56),(R Z7182 u16 16),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u113 Z2509 113),Z3830⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5476 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1580,Z7608,Z1580,Z1580⟩,Z2807,(R (R Z4514 u93 93) u96 96)⟩,⟨⟨(R u107 Z551 107),(R (R Z5716 u93 93) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1956,(R u126 (R u94 Z3193 94) 126),(R Z4867 u96 96)⟩,⟨⟨(R u90 Z923 90),(R Z6767 u16 16),(R u90 Z923 90),(R u90 Z923 90)⟩,(R u107 Z2241 107),Z3527,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R Z7308 u16 16),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩,(R u49 Z2530 49),(R Z4012 u96 96)⟩,⟨⟨Z348,(R (R (R Z5532 u87 87) u93 93) u96 96),Z348,Z348⟩,(R u64 Z1632 64),(R u49 Z2895 49),Z4674⟩,⟨⟨(R Z615 u92 92),(R (R Z5765 u96 96) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2050,(R u64 Z3274 64),Z4934⟩,⟨⟨Z997,Z6857,Z997,Z997⟩,(R u107 Z2275 107),Z3613,(R (R Z5112 u78 78) u87 87)⟩⟩,⟨⟨⟨Z161,(R Z5370 u93 93),Z161,Z161⟩,⟨Z1361,(R Z7338 u16 16),Z1361,Z1361⟩,Z2628,(R Z4142 u78 78)⟩,⟨⟨Z395,(R Z5580 u87 87),Z395,Z395⟩,(R Z1782 u102 102),(R u126 (R u90 Z2990 90) 126),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5823 u102 102),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2082,Z3359,(R Z4992 u96 96)⟩,⟨⟨(R Z1041 u92 92),(R Z6930 u16 16),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 Z2327 109),Z3674,(R (R Z5156 u78 78) u96 96)⟩⟩,⟨⟨⟨Z190,(R Z5449 u86 86),Z190,Z190⟩,⟨Z1433,Z7411,Z1433,Z1433⟩,(R u113 Z2713 113),(R (R Z4329 u86 86) u96 96)⟩,⟨⟨(R Z484 u26 26),(R Z5682 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1876,Z3067,(R Z4821 u87 87)⟩,⟨⟨Z812,Z6054,Z812,Z812⟩,Z2204,Z3454,Z5026⟩,⟨⟨Z1111,(R Z6993 u92 92),Z1111,Z1111⟩,(R u109 (R u107 Z2419 107) 109),Z3724,(R Z5198 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5268 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,Z7216,Z1212,Z1212⟩,(R u113 Z2514 113),Z3849⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z5485 u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1585,(R Z7650 u92 92),Z1585,Z1585⟩,(R (R Z2836 u87 87) u120 120),(R Z4544 u93 93)⟩,⟨⟨Z559,(R Z5740 u93 93),Z559,Z559⟩,Z1966,Z3211,Z4886⟩,⟨⟨Z960,Z6781,Z960,Z960⟩,(R u43 Z2245 43),Z3534,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5304,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1278 u26 26),(R Z7321 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2551 113),Z4048⟩,⟨⟨Z365,(R (R (R Z5543 u87 87) u96 96) u102 102),Z365,Z365⟩,(R u113 (R u65 Z1714 65) 113),Z2946,Z4697⟩,⟨⟨(R u45 Z622 45),(R Z5773 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u56 Z2055 56),(R u64 (R u56 Z3284 56) 64),Z4947⟩,⟨⟨Z1003,Z6871,Z1003,Z1003⟩,(R u45 Z2297 45),Z3617,(R Z5135 u78 78)⟩⟩,⟨⟨⟨Z165,Z5409,Z165,Z165⟩,⟨Z1385,(R Z7348 u16 16),Z1385,Z1385⟩,(R u56 Z2647 56),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z399,(R Z5660 u93 93),Z399,Z399⟩,(R u107 Z1815 107),(R u43 Z3018 43),(R Z4765 u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z5831 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u45 (R u43 Z2103 43) 45),Z3395,(R (R Z5002 u93 93) u96 96)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z6938,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,(R u45 Z2333 45),Z3680,(R (R Z5166 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5455 u86 86) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1479,Z7429,Z1479,Z1479⟩,(R u113 Z2720 113),(R Z4352 u86 86)⟩,⟨⟨Z500,Z5692,Z500,Z500⟩,Z1886,(R (R Z3100 u92 92) u128 128),Z4844⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6236 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u43 Z2213 43),Z3462,(R Z5035 u102 102)⟩,⟨⟨(R Z1121 u30 30),Z7009,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R Z2457 u16 16),Z3756,(R Z5217 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5274 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1217 56),(R Z7295 u16 16),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨Z310,(R Z5496 u86 86),Z310,Z310⟩,⟨Z1589,Z7833,Z1589,Z1589⟩,(R u64 (R u56 Z2848 56) 64),(R Z4564 u96 96)⟩,⟨⟨(R Z586 u16 16),(R Z5751 u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2017,(R Z3261 u128 128),Z4895⟩,⟨⟨(R Z985 u87 87),Z6800,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2251 43),Z3553,(R Z5087 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5318 u86 86),Z139,Z139⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z7326 u16 16),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u113 Z2555 113),(R Z4092 u102 102)⟩,⟨⟨(R Z379 u16 16),(R (R Z5548 u87 87) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1742,(R Z2970 u26 26),Z4708⟩,⟨⟨(R u109 Z657 109),(R Z5780 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2062,Z3324,(R (R Z4955 u86 86) u93 93)⟩,⟨⟨Z1016,(R Z6918 u16 16),Z1016,Z1016⟩,(R u45 Z2309 45),Z3637,(R (R Z5145 u78 78) u93 93)⟩⟩,⟨⟨⟨Z173,(R (R Z5422 u86 86) u87 87),Z173,Z173⟩,⟨(R Z1411 u92 92),(R Z7377 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2675 u120 120),(R Z4212 u93 93)⟩,⟨⟨(R u65 Z434 65),(R Z5665 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1847,(R u107 Z3035 107),Z4783⟩,⟨⟨Z764,Z5844,Z764,Z764⟩,Z2155,Z3418,(R Z5012 u96 96)⟩,⟨⟨Z1096,Z6963,Z1096,Z1096⟩,(R u109 Z2356 109),Z3688,(R Z5175 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5463 u86 86) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1572,(R Z7451 u92 92),Z1572,Z1572⟩,(R u56 Z2737 56),(R Z4420 u87 87)⟩,⟨⟨Z512,Z5699,Z512,Z512⟩,Z1890,(R (R Z3104 u92 92) u128 128),(R Z4856 u93 93)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2225 43),Z3467,Z5044⟩,⟨⟨Z1160,(R Z7055 u16 16),Z1160,Z1160⟩,Z2483,Z3761,(R (R Z5224 u87 87) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16561 ok16561)
