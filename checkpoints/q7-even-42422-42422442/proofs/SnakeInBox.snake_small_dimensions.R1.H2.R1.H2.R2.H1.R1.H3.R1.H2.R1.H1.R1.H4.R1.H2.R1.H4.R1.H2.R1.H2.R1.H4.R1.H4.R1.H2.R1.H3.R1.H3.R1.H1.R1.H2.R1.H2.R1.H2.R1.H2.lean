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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072827) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 136352529055840) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 819754094670823476) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1098959680723943444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294652477572) (lf 3227941) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 34637904994343) (lf 1116976278524887064) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 1071972719723921428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 855775192826642470) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361898509) (lf 3424597) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 131952938975260) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 116011227922488) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291503) (lf 1071971067906097200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302683) (lf 79169333723152) (lf 1302683) (lf 1302683)) (node (lf 12819341491) (lf 756691605259616286) (lf 12819341491) (lf 12819341491)) (node (lf 5973385241) (lf 936825693676109836) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867061) (lf 8781713133058793504830) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 873778601320824964) (lf 16980484285) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339370061861) (lf 927820693310242832) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 1117002666804510792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 9002758795676143108132) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746027) (lf 9150404799263056248856) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629901) (lf 1044957720103157796) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 8560226090190170095654) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 900818886352863260) (lf 134702859460787) (lf 134702859460787)) (node (lf 1745107) (lf 1071972722408276028) (lf 1745107) (lf 1745107)) (node (lf 131407143362735) (lf 8781496953679609561138) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 999903581552427150) (lf 92363473354780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004373065187482) (lf 1080950779504492574) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1007699) (lf 9003056020057410568204) (lf 1007699) (lf 1007699)) (lf 136905641205973))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 1116987275252531216) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12101532535098593321030) (lf 1117024657037197408) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9003074085041038983332) (lf 1098968476816900132) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3473719) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688721) (lf 810734797835190300) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 1071972720931880998) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314408036) (lf 97860293378096) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 99516071190661) (lf 3342703) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 927851479636181020) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1098994321514725456) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 1062952873400696888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 139651063988252) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 918826689403387944) (lf 4228309039) (lf 4228309039)) (node (lf 2056347) (lf 936826793187803150) (lf 2056347) (lf 2056347)) (lf 16712130803))) (node (node (node (lf 11342651527) (lf 3350935) (lf 11342651527) (lf 11342651527)) (node (lf 130303739125901) (lf 1116971880478933008) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 950363984509779982) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 7674692301558441803812) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198713999) (lf 3260741) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 918826688060915740) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 130856044576816) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 855787287454646320) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 1117005965339246620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 738667308461096972) (lf 2023641) (lf 2023641)) (node (lf 16175177937) (lf 1071984262045827128) (lf 16175177937) (lf 16175177937))) (node (node (lf 125906229502117) (lf 107214598307894) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 1080976072298594380) (lf 140200551833759) (lf 140200551833759)) (node (lf 138553297895628) (lf 81367618945044) (lf 138553297895628) (lf 138553297895628)) (lf 13872496543863466033208)))) (node (node (node (node (lf 548883) (lf 2056435) (lf 548883) (lf 548883)) (node (lf 819750800968704134) (lf 1144052856904466556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 97926681079912863791333380) (lf 954862083492184116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9002947938064399990804) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3162407) (lf 1006739467) (lf 1006739467)) (node (lf 61027123601455) (lf 6641584554839210524696) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 1004396186398179364) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 1071947978161651750) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 3424599) (lf 3288473613) (lf 3288473613)) (node (lf 64325524332597) (lf 810743593928343580) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858284177) (lf 122609505796152) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192090831) (lf 1099005860212703280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4093878293) (lf 79171280199696) (lf 4093878293) (lf 4093878293)) (node (lf 12685041835) (lf 1144008873956327454) (lf 12685041835) (lf 12685041835)) (node (lf 8120901705) (lf 8560090967907697573900) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 9003056057440805912656) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 1116971880478375952) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302198343) (lf 1080976068271931468) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 7674611236765148987428) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797112474236461066) (lf 3178801) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 131403384938639) (lf 7600977376260437671960) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1098994318561935396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 7231925411090868355114) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1080962874132037660) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1044951124778221630) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 9002893911361545863218) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 253977) (lf 109964249595932) (lf 253977) (lf 253977)) (node (lf 1548349) (lf 9298275992726942973982) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 747675606690611214) (lf 1810643) (lf 1810643)) (lf 139104664461493))) (node (node (node (lf 1171591) (lf 16980582641) (lf 1171591) (lf 1171591)) (node (lf 129204361732267) (lf 9150395787665754980368) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399367) (lf 950340894631034892) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 7231925407792333471780) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 3326269) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 927828389891653660) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 116010422517808) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314358860) (lf 1044932977064558640) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1117002666804314140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1071986467847127148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 936853181466918968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1351717) (lf 107213658783784) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8855392010868080934952) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 8781695092272004923406) (lf 6510321741) (lf 6510321741)) (lf 17114783987))) (node (node (node (lf 11342585989) (lf 3244301) (lf 11342585989) (lf 11342585989)) (node (lf 130304812884109) (lf 711652306021744664) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772278987) (lf 950349691261059092) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 7674728330355460833316) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 3424585) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 1080956277062172700) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 950362887414054962) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127393965) (lf 1062952873400696880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 3825655833) (lf 1080980466318344220) (lf 3825655833) (lf 3825655833)) (node (lf 1728663) (lf 8560027917512914272268) (lf 1728663) (lf 1728663)) (node (lf 7986896947) (lf 1099009158747635768) (lf 7986896947) (lf 7986896947))) (node (node (lf 1026919682362613892) (lf 927851487487967304) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228358193) (lf 1117009267364134996) (lf 4228358193) (lf 4228358193)) (node (lf 778271) (lf 1062930883168043028) (lf 778271) (lf 778271)) (lf 16712130793)))) (node (node (node (node (lf 1204357) (lf 14020088513050675347516) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 711647907975233552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 1144013269855109172) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 8781713109969049321492) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3457321) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 94568201322520) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 116009483042852) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 855775192826708006) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 33538661720085) (lf 927837185984806940) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 130856044576824) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058031) (lf 855781789896474674) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 878301993096364056) (lf 1302559) (lf 1302559)) (node (lf 12819259547) (lf 900806793335734302) (lf 12819259547) (lf 12819259547)) (node (lf 14564368537) (lf 936825693676175372) (lf 14564368537) (lf 14564368537)) (lf 136905641320661))) (node (node (node (lf 1155205) (lf 115457101795695841518534718) (lf 1155205) (lf 1155205)) (node (lf 128104447402149) (lf 7526983229984559317008) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 1080977167783559246) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 801730896981262372) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3162419) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 9150539907251877609496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 116009617260582) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 882798990016839722) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 846776247694688404) (lf 927841584031383580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762089264516544363790356) (lf 950373883738456132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 8781695112063214223410) (lf 1974385) (lf 1974385))) (node (node (lf 237593) (lf 113262784528412) (lf 237593) (lf 237593)) (node (lf 68723570810909) (lf 810740298346299432) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827019) (lf 78069084061710) (lf 1827019) (lf 1827019)) (lf 9298276040563618382004))) (node (node (node (lf 10134610055) (lf 17047683312) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 7600977371862391160848) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 950362884863918092) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 846766893926121508) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3440961) (lf 87420906365067) (lf 87420906365067)) (node (lf 63225610018867) (lf 1116979577059786780) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092566125297806) (lf 122608163455024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 103358120001584) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 3277173) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 954875276826345500) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 639588116658765836) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 1062957271447273528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414891845003001860) (lf 878301994572759086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 1134999473396383784) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 6936714443421567451156) (lf 8389369941) (lf 8389369941)) (lf 16577781943))) (node (node (node (lf 13490266245) (lf 3293455) (lf 13490266245) (lf 13490266245)) (node (lf 1062952877763674252) (lf 810731499300290584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 116008409301012) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 8781587017975575740452) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6420178585566483398790) (lf 3391821) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286643) (lf 95669054717980) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535388905489) (lf 1004417078058942514) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368015970476) (lf 1062953972912341040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 136347495694364) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 7231871351402665394188) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 7674728343549600366652) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628540203047) (lf 927853686511222860) (lf 56628540203047) (lf 56628540203047)) (node (lf 516145) (lf 810743596881182766) (lf 516145) (lf 516145)) (node (lf 12986944728738600517712) (lf 6936777493816350752788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1121531563521933528)))) (node (node (node (node (lf 1597575) (lf 16980599029) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 810727101253779472) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 1116992771199860790) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 747687701855387684) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3260715) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 6715425574329711493144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 950367284521107492) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 1098969576328593446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 1116988373152940060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118928) (lf 950367286131720252) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773485263) (lf 1062947375842525234) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 105014031999119) (lf 1080971123154092056) (lf 105014031999119) (lf 105014031999119)) (node (lf 12013887643) (lf 927828391100006430) (lf 12013887643) (lf 12013887643)) (node (lf 1117012018828214424) (lf 8560172032700990390284) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 134706483601589))) (node (node (node (lf 10000375941) (lf 17114783983) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 756683908678221840) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1080980466318442580) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 936838887815643172) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3309875) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189333009) (lf 1143997876692320280) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929432590) (lf 950367284655325222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 8781496949281563050026) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 1116992771199516700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1098994320709419076) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913489) (lf 855787287454646328) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 794653) (lf 13087014940) (lf 794653) (lf 794653)) (node (lf 16980091053) (lf 819747497601056808) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 1044913185855242254) (lf 2056403) (lf 2056403)) (lf 2023543))) (node (node (node (lf 13356032135) (lf 3227907) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 8855364976076177129488) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 950349690858405902) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 1044925280483213348) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3547567) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920812058490978322) (lf 783718697226534940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535523156041) (lf 122609505796144) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 127550328602672) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 3424633) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161190) (lf 1144026463994478620) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 666609713886167052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 1062963868517138488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125905692598437) (lf 1080971124630487086) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 98967590010932) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 9002749779680795328532) (lf 8389369885) (lf 8389369885)) (lf 66528306077753))) (node (node (node (lf 13490266265) (lf 3424537) (lf 13490266265) (lf 13490266265)) (node (lf 26941189349415) (lf 927825091356753944) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 950373880517230612) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 9003083054849314373668) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842271574581174406) (lf 3490127) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661834789) (lf 112161729380380) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192777) (lf 1098994319501459506) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 1062957271447273520) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14563877013) (lf 3506559) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119913) (lf 1144046255204073500) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 76969572433932) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8781695117560772362300) (lf 2007157) (lf 2007157))) (node (node (lf 100617059377319) (lf 1144026468625399884) (lf 100617059377319) (lf 100617059377319)) (node (lf 466993) (lf 1080959575597514798) (lf 466993) (lf 466993)) (node (lf 876647) (lf 846758097833099284) (lf 876647) (lf 876647)) (lf 8523833451))))) (node (node (node (node (node (lf 90117) (lf 17114816755) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 138551552344160) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 9150404814656219037748) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7010609506107596963860) (lf 1892581) (lf 1892581))) (node (node (lf 900812294652559494) (lf 3260709) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 26941189316623) (lf 1134990677302804504) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 1098994317488193556) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 882796790993518630) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473615) (lf 3473749) (lf 3288473615) (lf 3288473615)) (node (lf 64324987412501) (lf 136350985551900) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 122608297689144) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438094895) (lf 1098992666072973360) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269907) (lf 107212047613968) (lf 1269907) (lf 1269907)) (node (lf 12819341483) (lf 783720903766032414) (lf 12819341483) (lf 12819341483)) (node (lf 6510288969) (lf 801717703244398604) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 8707800059272789360708) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1089541) (lf 139104664527037) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 954842291477118992) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 1135017065582428232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 6567806592340562624548) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 7527172385566955733016) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1062965521542905892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 8781587019075087368230) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 918833285130780700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 1098994320172548156) (lf 1728707) (lf 1728707)) (node (lf 140203773255855) (lf 9002857882564526833714) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8191210140077751713934) (lf 13087637532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065121946) (lf 1116979577060327454) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1007691) (lf 738668407435853838) (lf 1007691) (lf 1007691)) (lf 136905641205941))) (node (node (node (lf 13221798021) (lf 17114833145) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 6715398548333900709904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12101532535098593321028) (lf 1144046255204073568) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892455) (lf 801730897383931940) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 819741997224149020) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 1098994318696153126) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144652) (lf 846774590507466800) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108257235077) (lf 3375473) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 954873077803057180) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 1062977069569114216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 1071960072789655608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 319523) (lf 86867861331998) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 8855355982071061905448) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 7674692289463813898254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114800375))) (node (node (node (lf 13490135175) (lf 3514795) (lf 13490135175) (lf 13490135175)) (node (lf 103915460010125) (lf 1134986279256850448) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 950367283044712462) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 8560136017098110894116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911371) (lf 3293509) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 927833887449874460) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434569) (lf 134154579509296) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 882808885621522480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 3825655861) (lf 1135020364117164060) (lf 3825655861) (lf 3825655861)) (node (lf 1777815) (lf 6936714439023520940044) (lf 1777815) (lf 1777815)) (node (lf 16175145169) (lf 1099005860212703288) (lf 16175145169) (lf 16175145169))) (node (node (lf 125905692565637) (lf 1135014320695902262) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200551768223) (lf 1117004869317623884) (lf 140200551768223) (lf 140200551768223)) (node (lf 794719) (lf 846758097833033748) (lf 794719) (lf 794719)) (lf 13872496543862660726840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531660455) (lf 684626310076760080) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 97926681115941660810297348) (lf 1080962874132398132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8707908119275567382548) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3211559) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060943) (lf 6715371531134182948888) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 122606552743972) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 801731996895559718) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 819750793317302300) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 127557509644344) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090799) (lf 1071986461069115440) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4093878285) (lf 107212048171024) (lf 4093878285) (lf 4093878285)) (node (lf 12685041819) (lf 783713203023888414) (lf 12685041819) (lf 12685041819)) (node (lf 8120901657) (lf 9002812825677532119052) (lf 8120901657) (lf 8120901657)) (node (lf 112434528969722038816768052) (lf 8781713142954398154832) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2483200005) (lf 14093884496544902398014) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 1134986279256293392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13893181639) (lf 1117004865827766348) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 8560054952304818077732) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 3211569) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131404458745999) (lf 918817893310365720) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1099000915631702052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 8560090984400371990570) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 1135006070465789980) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 1062965523287736382) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 8560226096787239862322) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 253969) (lf 112163272884252) (lf 253969) (lf 253969)) (node (lf 4094074909) (lf 94569275064360) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 6936723447322287325198) (lf 1810635) (lf 1810635)) (lf 139104664330421))) (node (node (node (lf 1237127) (lf 139654890193136) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 9297969740255699828752) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1004392886252634124) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 7674647265562168016932) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 3350935) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914795094032) (lf 954849988058529820) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131405532684431) (lf 14160429104) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 1062947375842476080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954846693886673028) (lf 3482023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 1135017065582231580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1099008065611399276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 1062953972912341048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10773132748219717271556) (lf 1144021519011135528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341855) (lf 9150539916047970631720) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 738671705970737172) (lf 8389402717) (lf 8389402717)) (lf 16577880247))) (node (node (node (lf 13490069637) (lf 3293453) (lf 13490069637) (lf 13490069637)) (node (lf 846771849111306380) (lf 756688302966538264) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893197963) (lf 950350790772703252) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820872) (lf 8781532974780047196196) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 113810124955783) (lf 3457353) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308920467) (lf 1116985074618007580) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434513) (lf 950363986925699122) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167116) (lf 1071960072789655600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282224791) (lf 3441021) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 1135023662652096540) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 8781388846397831544844) (lf 1827015) (lf 1827015)) (node (lf 8255332403) (lf 7674701321951836094524) (lf 8255332403) (lf 8255332403))) (node (node (lf 1026919682631049348) (lf 954873085252239432) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 516157) (lf 136350985551968) (lf 516157) (lf 516157)) (node (lf 1827023) (lf 1071938082557001748) (lf 1827023) (lf 1827023)) (lf 16712114409)))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 756683904920027152) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 927841585239539766) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 9003074038853966594068) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3162411) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 1080958478770372632) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 122606552809508) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 936839987327336486) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956877) (lf 3440993) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299813) (lf 954858784151683100) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178546321) (lf 134154579509304) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 882803388063350834) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86441664369572064459407374) (lf 900827138058944536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845889715) (lf 8855337962174994251806) (lf 16845889715) (lf 16845889715)) (node (lf 16711885001) (lf 1044912086343680012) (lf 16711885001) (lf 16711885001)) (lf 136905641320629))) (node (node (node (lf 1220741) (lf 17114816759) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 711647912404434960) (lf 15637749927) (lf 15637749927)) (node (lf 13893165191) (lf 1117005965339394126) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 90163711967268) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3195187) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 1080947480969609240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 122606687027238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 1044928579018096682) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3195245) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 954863182198259740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632852) (lf 1044951125180874820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 9003056040948131495986) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6509797401) (lf 116561319460892) (lf 6509797401) (lf 6509797401)) (node (lf 1423205656064065564) (lf 9150395800859894513704) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 2056415) (lf 846754799298150414) (lf 2056415) (lf 2056415)) (lf 9150688575524852891828))) (node (node (node (lf 11208351879) (lf 16913465584) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 918813495263854608) (lf 15771984011) (lf 15771984011)) (node (lf 14564270277) (lf 950367282910494732) (lf 14564270277) (lf 14564270277)) (node (lf 16577847527) (lf 855774093315080228) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 3473729) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289650596080848748562) (lf 1134993975837704220) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 8781650092566125265038) (lf 116011227922480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 104457765847088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250813060) (lf 3252619) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322675) (lf 112156629106716) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 8781289767206029213708) (lf 974919) (lf 974919)) (node (lf 16175194349) (lf 1071964470836232248) (lf 16175194349) (lf 16175194349))) (node (node (lf 10773348927598900822020) (lf 900827139535339566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 1144006672785342504) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7010501419716539875348) (lf 6241820701) (lf 6241820701)) (lf 9372063017957968363702))) (node (node (node (lf 11342651537) (lf 3457297) (lf 11342651537) (lf 11342651537)) (node (lf 8707709974640019669132) (lf 819738698689249304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 950362885400789012) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 9002947946860493013028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638579237) (lf 98967589650460) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1044951123972915250) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1071961172301299760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410069) (lf 3408255) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 138546787385372) (lf 3825639465) (lf 3825639465)) (node (lf 1630359) (lf 8781397853597086302220) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 8560226102284798001212) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120685952419553314) (lf 112163273048140) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094107697) (lf 819750796135940142) (lf 4094107697) (lf 4094107697)) (node (lf 843877) (lf 7010564470111323176980) (lf 843877) (lf 843877)) (lf 2056315)))) (node (node (node (node (lf 1204363) (lf 16980599021) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 819734300642738192) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840311429) (lf 1135007169977778230) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 6936723459416915230756) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3309867) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 810731502253277208) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 950373881590972452) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 8560136018197622521894) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114358941237388) (lf 3539297) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593222676) (lf 1135002771930857500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080978823360086160) (lf 950373883201585212) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203773485231) (lf 1071954575231483954) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999886538786652302) (lf 1135014318682636312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16845791403) (lf 954849988864278558) (lf 16845791403) (lf 16845791403)) (node (lf 761931) (lf 8560226075896518934540) (lf 761931) (lf 761931)) (lf 139104933028069))) (node (node (node (lf 11074117765) (lf 17114783935) (lf 11074117765) (lf 11074117765)) (node (lf 1342097980609806346) (lf 9297915697060171284496) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 57729796874309) (lf 1117009263874277460) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1044925280483147812) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3391797) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688745) (lf 756691601501437980) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644899552838074382) (lf 950373881725190182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 8560172049193664806954) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319459988) (lf 1135007169977434140) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 1044951125986181200) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 882808885621522488) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 204817) (lf 131954482479132) (lf 204817) (lf 204817)) (node (lf 139100905971885) (lf 9150404808059149271080) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728667) (lf 1062927584633159694) (lf 1728667) (lf 1728667)) (lf 8523817079))) (node (node (node (lf 10268844167) (lf 3252619) (lf 10268844167) (lf 10268844167)) (node (lf 130303739125925) (lf 954842292282884112) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143177) (lf 1004392886386851854) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 1062939679261130788) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3178821) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282405043) (lf 810740295393411100) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 127557509644336) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 129749620293680) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175943) (lf 3449251) (lf 3691175943) (lf 3691175943)) (node (lf 1107989974220161174) (lf 954876376337989660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 6272631652368769122316) (lf 1777875) (lf 1777875)) (node (lf 16175194321) (lf 1071971067906097208) (lf 16175194321) (lf 16175194321))) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 100067101638710) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 6936723450620822208532) (lf 14832804045) (lf 14832804045)) (lf 66527500640313))) (node (node (node (lf 756688309946728580) (lf 3359007) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 34637904994347) (lf 954846689523630104) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551661581) (lf 1004417076045676564) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 6936741474914936373286) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574514024582) (lf 3539279) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834773) (lf 113261241024540) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 1099000916571226162) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574767) (lf 1071964470836232240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118757524684948) (lf 3539327) (lf 118757524684948) (lf 118757524684948)) (node (lf 3825541145) (lf 1135043453861691420) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 846753699786522636) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 9003056046445689634876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 127005338443943) (lf 113262784675918) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441185969646010416) (lf 1116988373153349678) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 942183) (lf 855765297222058004) (lf 942183) (lf 942183)) (lf 17114833147))))) (node (node (node (node (node (lf 90119) (lf 17114816747) (lf 90119) (lf 90119)) (node (lf 127005338427527) (lf 139651063988320) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 918833286473154612) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8560136008302017871892) (lf 1925349) (lf 1925349))) (node (node (lf 900812294652559492) (lf 3309861) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 61026184060967) (lf 1143997876691763224) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 950350791846445092) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 936839987327270950) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957263) (lf 3490133) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 138550008840220) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 116011630624824) (lf 114912858316945) (lf 114912858316945)) (node (lf 110621361578709332567834670) (lf 1062977062656868400) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269899) (lf 878288798419763216) (lf 1269899) (lf 1269899)) (node (lf 12819341467) (lf 819749700785061918) (lf 12819341467) (lf 12819341467)) (node (lf 8120967257) (lf 7231925394598193938444) (lf 8120967257) (lf 8120967257)) (node (lf 66528305913909) (lf 8707908152260916215888) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1409392645) (lf 9335178535360133824700) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 79171279880208) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 927853679867445324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 765702100364902436) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3506479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015105872015) (lf 7600959361861928157208) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 1071972720797663268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960491) (lf 846770192460939306) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 927840484519739420) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 950367286265937982) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 8560172053591711318066) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 253981) (lf 107214061027356) (lf 253981) (lf 253981)) (node (lf 1126003272882405530) (lf 1134993975838244894) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1007643) (lf 6567779558648170446862) (lf 1007643) (lf 1007643)) (lf 136905641074869))) (node (node (node (lf 1105927) (lf 17114833137) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 783705506442493968) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1135043453861691488) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 6936777502612443775012) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 3244349) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 900806791724777500) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 116009885630506) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408012) (lf 882803388063301680) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 109957605818396) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 1071984268823871592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 1098981670956531768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 352291) (lf 86867861594142) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 8560136005003482988558) (lf 1810525) (lf 1810525)) (lf 16712130791))) (node (node (node (lf 13490266247) (lf 3178765) (lf 13490266247) (lf 13490266247)) (node (lf 130304812884133) (lf 1143993478645809168) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1004417075643023374) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 8781496945983028166692) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955787) (lf 3342661) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602810945683) (lf 954855485616750620) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523123217) (lf 116010422566962) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 936852081955274800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136309) (lf 1144027563506122780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728711) (lf 7231862344203410636812) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587536) (lf 1071986461069115448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810742502202318980) (lf 1144021519950659638) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1144019320927797406) (lf 113261241172046) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 778319) (lf 936830091722620948) (lf 778319) (lf 778319)) (lf 13872496542763149099064)))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 5829855753602429288464) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115943859833552900) (lf 1116991671688233012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 8781695095570539806740) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3227943) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743847) (lf 756688306724732952) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 950357388916310052) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 8560090982201348735014) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 900815587817930780) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 127558314950712) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 1099008059235991600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6241624093) (lf 107212584484888) (lf 6241624093) (lf 6241624093)) (node (lf 16845873331) (lf 810734800788160542) (lf 16845873331) (lf 16845873331)) (node (lf 14564368585) (lf 855760899175546892) (lf 14564368585) (lf 14564368585)) (node (lf 112434676557187076642734132) (lf 9003083079038570184784) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 4630683653) (lf 14093884496544365527102) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786848227366) (lf 1143993478645252112) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15503794375) (lf 1135019264605683788) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 8781415881189735350308) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474236461060) (lf 3244337) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 855780147877691534) (lf 927825092565123096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 122606686961702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9002812842170206535722) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 1144013269854748700) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1071972722542493758) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 8781587025672157134898) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6509813777) (lf 113254932439068) (lf 6509813777) (lf 6509813777)) (node (lf 8389107765) (lf 783718700582027304) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 765690005200125966) (lf 2056413) (lf 2056413)) (lf 9298276040563618513108))) (node (node (node (lf 1368199) (lf 17047716088) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 819734303461523472) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 116007872364556) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8781451909986754379812) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3375425) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 86867861291036) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 14965735472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 1071954575231434800) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087250813074) (lf 3506545) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 1144024264971190300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 1099009165123027054) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 936856480001851448) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10773348927599102173218) (lf 100067101401142) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 69823216672815) (lf 1080956277062631464) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321693) (lf 6567779561946705330196) (lf 6510321693) (lf 6510321693)) (lf 17114783975))) (node (node (node (lf 11342651525) (lf 3326221) (lf 11342651525) (lf 11342651525)) (node (lf 1062952877763674276) (lf 94568200765464) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 116008409235476) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820840) (lf 8560226089090658467876) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113811198697607) (lf 3490121) (lf 113811198697607) (lf 113811198697607)) (node (lf 1089971177462849682) (lf 1134999473395925020) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750395977) (lf 950367285460631602) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 936853181466918960) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282159239) (lf 3506557) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1144030862041055260) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 9002749775282748817420) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 8560145037491505184828) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 109964249792584) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 138550008840288) (lf 4228325425) (lf 4228325425)) (node (lf 2089183) (lf 1098959680723877908) (lf 2089183) (lf 2089183)) (lf 16712114393)))) (node (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 94567663894544) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 954863183003811894) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 747687701318516772) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3195179) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 950362886474530852) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063144) (lf 1044926379994841126) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059469) (lf 3473761) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 95663954444316) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 134155384815672) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203907735727) (lf 936846584397103154) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421577519247) (lf 918841536568459288) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819194011) (lf 918821191845249054) (lf 12819194011) (lf 12819194011)) (node (lf 14564270233) (lf 1062926485121597452) (lf 14564270233) (lf 14564270233)) (lf 139104664576213))) (node (node (node (lf 1351813) (lf 17114816751) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 8855148803294062952464) (lf 15637749925) (lf 15637749925)) (node (lf 15503777927) (lf 1135020364117311566) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 846766893926055972) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3227955) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 1116976278525444120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 950362886608748582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 1098971775351849002) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 100062001020956) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762974726246480931749908) (lf 1062965523690389572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 8781713126461723738162) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 237585) (lf 6442737692) (lf 237585) (lf 237585)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 882783596853985294) (lf 1826971) (lf 1826971)) (lf 9298262528114529304756))) (node (node (node (lf 13355835527) (lf 3162371) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 8855355968876922372112) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15638012101) (lf 1098994316951322636) (lf 15638012101) (lf 15638012101)) (node (lf 16040911047) (lf 882795691481956388) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431691) (lf 3506497) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854242) (lf 1144001175226662940) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8781650092016033906830) (lf 116011630624816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 107756703383600) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1080976068271767580) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 6051198665889813790732) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 1098986069003108408) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99517413531813) (lf 918841538044854318) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 95669055127598) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7674584206371291693076) (lf 8389369933) (lf 8389369933)) (lf 2039929))) (node (node (node (lf 13490135185) (lf 3227925) (lf 13490135185) (lf 13490135185)) (node (lf 1062952877763625100) (lf 900803493189877784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 950363984912433172) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 8781695104366632828964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 100067101294620) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 1062965522482430002) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 936856480001851440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330573028832560988180) (lf 3441023) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 139646433230876) (lf 3825639449) (lf 3825639449)) (node (lf 2023575) (lf 7231889365801174908940) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 8781587031169715273788) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811084653856798556166) (lf 1080976073842098252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499769) (lf 927837187193028654) (lf 499769) (lf 499769)) (node (lf 876645) (lf 7674647256766074994708) (lf 876645) (lf 876645)) (lf 8523849851)))) (node (node (node (node (lf 1597579) (lf 16980549869) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 900799095143366672) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 1144014369366736950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 7674593222366639472676) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3326251) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 9150395792063801491480) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1004417077119418404) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 8781496947082539794470) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 1144009971319816220) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823225868432) (lf 1044951124644003900) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203773452495) (lf 1098976173398360114) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552459926) (lf 1144021517937393688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855787295240175770) (lf 9150539910550412492830) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007709) (lf 9002947933666353479692) (lf 1007709) (lf 1007709)) (lf 139104933028053))) (node (node (node (lf 13221601413) (lf 17114718399) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160039970) (lf 94567664451600) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 99135754527527676485877828) (lf 1135023662652194900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1062939679261065252) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3359031) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 94568603435036) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 1044951123167608870) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930661) (lf 8560226092389193351210) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235091) (lf 3211631) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1144014369366392860) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1062965524495695952) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856716849) (lf 936852081955274808) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 794649) (lf 136352529055772) (lf 794649) (lf 794649)) (node (lf 138551150149804) (lf 7527172394363048755240) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056395) (lf 1071934784022118414) (lf 2056395) (lf 2056395)) (lf 8121147447))) (node (node (node (lf 11342585991) (lf 3285391) (lf 11342585991) (lf 11342585991)) (node (lf 103915460059277) (lf 9150539902853831098384) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 116008006647822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1071946878650089508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 3195205) (lf 96217938927759) (lf 96217938927759)) (node (lf 100617462112403) (lf 819747494782369820) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434573) (lf 127558314950704) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 130849266139184) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268893331) (lf 3473785) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 113256140750876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 738667307924226060) (lf 1827033) (lf 1827033)) (node (lf 16175177961) (lf 1098992666072973368) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015642808479) (lf 1144014372453990454) (lf 105015642808479) (lf 105015642808479)) (node (lf 16980353237) (lf 8707610881700160389140) (lf 16980353237) (lf 16980353237)) (lf 13872496543863466164312))) (node (node (node (lf 900803498022584452) (lf 3178789) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 26941189349391) (lf 83569326391320) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 1044951121959649300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 91263223595046) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 116559775957020) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843385361) (lf 116011093688376) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856700463) (lf 1044949469739221040) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579283) (lf 878285499884830736) (lf 10671579283) (lf 10671579283)) (node (lf 8120639529) (lf 1144050653250650140) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 855760899175481356) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415221) (lf 8707908142365311565886) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100616656707719) (lf 116561319559252) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 1135002771931267118) (lf 565315) (lf 565315)) (node (lf 942187) (lf 936830091722686484) (lf 942187) (lf 942187)) (lf 16980599027))))) (node (node (node (node (node (lf 155655) (lf 2089211) (lf 155655) (lf 155655)) (node (lf 127005875298439) (lf 1144046259834699888) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 927840485727911988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9002857866071852417044) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 711652310450946072) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 1004393987374891044) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1044926379994775590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398543) (lf 3359063) (lf 44533509398543) (lf 44533509398543)) (node (lf 33538930286613) (lf 139649520484380) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 116012436029496) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 1071984262045827120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1946329101) (lf 79171279937552) (lf 1946329101) (lf 1946329101)) (node (lf 16845889725) (lf 94568603975710) (lf 16845889725) (lf 16845889725)) (node (lf 6510288921) (lf 7674647252368028483596) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300533) (lf 8781695128555888640080) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 1080943082922541072) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7231889378995314442276) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3522863) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458746023) (lf 900803494800850968) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1071979317867429924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 801734195918815274) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 98962489376796) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 950373883335802942) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017710) (lf 8781532982476628590642) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509813789) (lf 107214597963804) (lf 6509813789) (lf 6509813789)) (node (lf 1126004372394033306) (lf 1144001175227203614) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827037) (lf 6936714440123032567822) (lf 1827037) (lf 1827037)) (lf 139104664461525))) (node (node (node (lf 2617368583) (lf 17114800369) (lf 2617368583) (lf 2617368583)) (node (lf 96218878664843) (lf 810727104206766096) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512069) (lf 1144050653250650208) (lf 13490512069) (lf 13490512069)) (node (lf 7047274535) (lf 7010564478907416199204) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3277117) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 918821190502694940) (lf 62125695639569) (lf 62125695639569)) (node (lf 113813078204559) (lf 116009885696042) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590604) (lf 936846584397054000) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136283269) (lf 3441009) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 1080973869248479260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 1099005866588143720) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 882809985133166648) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 417827) (lf 107212987695134) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 954855486422417448) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 8781496933888400261134) (lf 6510321749) (lf 6510321749)) (lf 16712130743))) (node (node (node (lf 10268844165) (lf 3195149) (lf 10268844165) (lf 10268844165)) (node (lf 130303739076749) (lf 9298275985030361579536) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1071972719321268238) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 9002857874867945439268) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198697611) (lf 3375433) (lf 113811198697611) (lf 113811198697611)) (node (lf 12282388627) (lf 92365419511836) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 122607492333618) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 1044938474622779440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 116554675683356) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 7674584201973245181964) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 1099008059235991608) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026915284316102788) (lf 918844288233209928) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228358201) (lf 1080980470345105492) (lf 4228358201) (lf 4228358201)) (node (lf 1040479) (lf 1044916484390125588) (lf 1040479) (lf 1040479)) (lf 16712130805)))) (node (node (node (node (lf 1138821) (lf 68727329366077) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 684626314640162832) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 1135006070466150452) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 9003056024455457079316) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3424553) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 9150341748868272947224) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1004400584444756004) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789159081) (lf 846767993437749286) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 64325255864341) (lf 918829986595848220) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 129756532932664) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 846774590507515954) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537050976269) (lf 878297595049787416) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819259563) (lf 819742000042917918) (lf 12819259563) (lf 12819259563)) (node (lf 16711885013) (lf 882782497342423052) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028083) (lf 8781713156148537688168) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630814725) (lf 14093884494345342271550) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 7379409277394614468624) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 1144026463994642508) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 9002776810074652622884) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3326257) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 954846690329395224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1695823) (lf 950357389050527782) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 855777391849963562) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3342697) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 900819985864507420) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1098994320306765886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 8707908135768241799218) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 794655) (lf 113254932701212) (lf 794655) (lf 794655)) (node (lf 8389107741) (lf 9297942731852075089960) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 6936741461720796839950) (lf 1810587) (lf 1810587)) (lf 9298276040563618513076))) (node (node (node (lf 1630343) (lf 17047716080) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 900799096754339856) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 116007872430092) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 9002812838871671652388) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723237347941498886) (lf 3408193) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 30240126951443) (lf 1080950779503951900) (lf 30240126951443) (lf 30240126951443)) (node (lf 8191291231262545068174) (lf 116011093688368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 1098976173398310960) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230218758660702340) (lf 3228021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 927853678659469340) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 639588116121894924) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 1044942872669356088) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10773348921001831055364) (lf 136350985551939) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 1116985074618466344) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 738671706507608084) (lf 6241820749) (lf 6241820749)) (lf 17114783927))) (node (node (node (lf 13490135173) (lf 3162383) (lf 13490135173) (lf 13490135173)) (node (lf 1062944631225090188) (lf 783709901133414424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 950357387842568212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 8707800041680603316260) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198828687) (lf 3375437) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 1144006672784883740) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 950373882530496562) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 1044939574134423600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6715326495144419672198) (lf 3359103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 131948912312348) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826967) (lf 6936723446222775697420) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 8707718990081450033212) (lf 16846332147) (lf 16846332147))) (node (node (lf 30239724216359) (lf 1135017070347386952) (lf 30239724216359) (lf 30239724216359)) (node (lf 516153) (lf 139649520484448) (lf 516153) (lf 516153)) (node (lf 1826975) (lf 801722101290909716) (lf 1826975) (lf 1826975)) (lf 16712016089)))) (node (node (node (node (lf 1204359) (lf 14020088509751603462204) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 783705503086903312) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 1080963973644025910) (lf 125908377247941) (lf 125908377247941)) (node (lf 1089999768121016514) (lf 6567788577942053109796) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10403045515) (lf 3244331) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 783709904489005080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 950363985986175012) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 1071947978161717286) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940559) (lf 3490145) (lf 14026940559) (lf 14026940559)) (node (lf 64324987297813) (lf 1080959575597105180) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 950363987596787772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507191861423) (lf 1044932977064607794) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014032031887) (lf 107212585041944) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845889707) (lf 8855355976573503766558) (lf 16845889707) (lf 16845889707)) (node (lf 16711884953) (lf 1098955282677432332) (lf 16711884953) (lf 16711884953)) (lf 139104664576181))) (node (node (node (lf 1613957) (lf 17114816703) (lf 1613957) (lf 1613957)) (node (lf 127554691580068) (lf 7527028265980833103888) (lf 127554691580068) (lf 127554691580068)) (node (lf 8486430125394151096454) (lf 1144027563506270286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 882795691481890852) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3277107) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719401) (lf 1134990677303361560) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 950363986120392742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 8560136020396645777450) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 3260781) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 1080963973643681820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 1071972722945146948) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946225) (lf 9003083062545895768114) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6509797393) (lf 6442999836) (lf 6509797393) (lf 6509797393)) (node (lf 16980091061) (lf 7822239234749645635624) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 936826793187737614) (lf 1728715) (lf 1728715)) (lf 9298276040562678857908))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059301) (lf 927820694518611984) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 950340894765252622) (lf 14564335817) (lf 14564335817)) (node (lf 16040911015) (lf 936838887815708708) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3522881) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 94569274605596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 116012436029488) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 114354578456624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691192343) (lf 3408249) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 1135019264605519900) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 6124985642184786214924) (lf 974871) (lf 974871)) (node (lf 16175194345) (lf 1044949469739221048) (lf 16175194345) (lf 16175194345))) (node (node (lf 95119098552453) (lf 107214061436974) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1116988376643207214) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 8560027921910960783380) (lf 6241755165) (lf 6241755165)) (lf 66528440295481))) (node (node (node (lf 13490266257) (lf 3277077) (lf 13490266257) (lf 13490266257)) (node (lf 1433647) (lf 918817891967795224) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 950367283447365652) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 9003056033251550101540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581174410) (lf 3457359) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325255864371) (lf 109962706092060) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418129) (lf 1071972721737187378) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 1044942872669356080) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 1135039055815114780) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002143725928598) (lf 8560054939110678544396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 9002947960054632546364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120682653817520134) (lf 1135019269370642508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499761) (lf 954858784957300782) (lf 499761) (lf 499761)) (node (lf 942181) (lf 9002812830075578630164) (lf 942181) (lf 942181)) (lf 8523833459)))) (node (node (node (node (lf 1597587) (lf 16980549821) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 918813493921284112) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 954873078608461896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3359023) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 819738701508034584) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1044951123033391140) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 8781532975879558823974) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 3195235) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995733) (lf 819754091852234780) (lf 103915996995733) (lf 103915996995733)) (node (lf 696403) (lf 1062965523153518652) (lf 696403) (lf 696403)) (node (lf 140203773452463) (lf 7674692309255023198258) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459918) (lf 107212987154460) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004373065187498) (lf 9298113863140357341214) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 680011) (lf 8781695091172493295628) (lf 680011) (lf 680011)) (lf 139104933028021))) (node (node (node (lf 11074183301) (lf 140204310388927) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 1080958478233501712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12101460473106039095364) (lf 1144030862041153620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369543845) (lf 1071946878650023972) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3424567) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703087) (lf 783713199668314140) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 1062965521677123622) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 9003056036550084984874) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930803) (lf 918844280247222300) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007206549) (lf 1071972723750453328) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 1044938474622779448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 794641) (lf 138551552344092) (lf 794641) (lf 794641)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 846754799298215950) (lf 1663131) (lf 1663131)) (lf 8523800631))) (node (node (node (lf 13490069639) (lf 3293443) (lf 13490069639) (lf 13490069639)) (node (lf 130304812884139) (lf 1080943082923098128) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 950362884998135822) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1098968476816965668) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3227973) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945179827) (lf 900812289282998300) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 129756532932656) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 134148203675696) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220062870) (lf 1080977167783411740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 6567779557548658819084) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 1062977062656868408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99517413499013) (lf 918841538581725238) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833775) (lf 954875282731991116) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353229) (lf 801722100888240148) (lf 16980353229) (lf 16980353229)) (lf 13872496543863466164280))) (node (node (node (lf 900812294115606660) (lf 3195173) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 61026184060971) (lf 1080947480969052184) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 1062965520469164052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608430249) (lf 846767993437683750) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854093) (lf 3391829) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 11543511068) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 122608163455032) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324271) (lf 1062963868517138480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671579275) (lf 79167186239504) (lf 10671579275) (lf 10671579275)) (node (lf 8120639513) (lf 1144052852273938460) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 882782497342357516) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 8781695118660283990078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127005875314855) (lf 131954482479200) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 1144009971320225838) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1044916484390191124) (lf 942147) (lf 942147)) (lf 16980599019))))))
set_option maxRecDepth 524288 in
private def p32455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41340cd8bdb077e0f5c06180df17aa2f9415b81ef0e0620bc877c29921db25dc451c94b114543ae36e85df1049259e11c83a486b30d644b350e9a0c6233a702c3ad1da11cae40383d50302438c1d1872b1c09439e86487e0a1cb051c09f8020a1c717bc0b58181034543862ee8824a1bf118c2e150dd8b7e12aa86dc13d0041436638a8852a1af11242bb435992d2255a1abc3570aea0d6286ad0a10fb9434e0b190d18b2205ea867c5ad0b5e0e82866c51f0efe14ca865c3d520d943263398956a18f019c02d8020a18b0ddc3c287e0a0c317bc83050c38f76417a860c59502f542fe28f84070a5d41a63fa9068917b25c445e50bda0e62552483c971120e156285dc7c90f9a185a2a3c5910a8d235e46c88d6a17325dc47bc94b11ed42de3c087e0823f0d241a6811f05b142d62f783db1f2942ce0a28546a1631624857c6630fc542b616d8334a157160c27c85f0a153037c7d550a78a4a170a852c0950041428e28584d2a143154c22044a78a3e15ec2f8853109ae1014253509f8bba151a84ec34b2137256c45f487992b621e284cc7c50f82185a829d05312dd253e4a9894e900720144018616a12f1494401877691671484459509585263baa849c5ed100e0f6c42050918a42176c2a3508f8a42151a846c40f0a85422e28284630949422622f84aaa10f14842a149179232245a042c169085e15da041c083001a021280dc64b0c5a406a842c71b0e3e185a841c7930f46185a840c2db073941fe16d83a0a0fb165c0bd507b8b2e416283cc17f01a2066a461c8d9118541761d6904e91ff417447f50778d5a095283ac90f20e725c44b75071875e413a837c7c702d641b616d835aa0d7179c3df83c510552eae0c085ef1f2a0e840b2816b05d92b5e56b8baaa0d3179c3df83cf1055419e1288616a0cb1efc1e2905ea0c725a44b3496b92d6418c29949019202204c4ad896aa0c7256c480506187a605ac7ca505f8bce1fd4827882b12ce41764b4897295af06e456b505b82be05ea82cc16302f5415e3c7879b0c2d415648b891912bd414e4b888cca0a3058c3e7835aa09f1fd4409504d82be3e520e7c02f039d412e2ed840f0a89412632d86590aed411e3598726a033196c80c50458492185a821c245077941063178694a07f18b43774fdd8cae1acc7ee8210a07b165c81dc7c30fe140e60288576918f24fc46350378c961c9a11fc08d051e08fa81ac5930d221fc2819c3fd08f61032818c471014d238e449887c89432434471448d891a12842e1502f824a40b601c8148a0571a8c36350298c9a185a811c73320452476399891ca04f0ff4296840aa04b14f40a850238d421b02810c08901fe029280fc7310dd540762c68576a0371d4434b501980b2083a7dbc0411f6d24b64a9892ca02f06140c18020a02b0b8c30b486792ca219a11dc1c50475404e308872690ab21540055011853a014c12a860b0421403e0c183a0a01b070c1a082d4a01718e437650098c8a401e39d866c884b0ffc24f8424a00b0ff4313852d0819400e2c68546a003126c24485c29163258c4584fff8b7a12a248ec6a10c8a1b04300893112c624724a8c109014924ee1ff842490bb01642bb48578c961a5a3c5c93b126504de08e8767038e236c470885710ba22c443b895105ae1e2c1b881368deb1a8c0e2808b08f61bd27fec05304193fee433893b92ca22aa37ac6f5047d2186430893a9113258c4444ff9811611ec37a82409fef010c31f81e8911b192c3f5869490b7216c4464ff5913a249e3008861124d3fce20080550996195421b4ff18dd61aa635486ab0b853fbe444896311513fb630b8021040e185c01087d11fd705b41af4fe98ee21eba7f3c81f0fd61eba7f2c08b047522564b2889485a7047416948b790ba22da7f1c3ff008618fc2104fe1907a21427efc3ff008618fc21148b38b1e1522449c963112507de44589651165001e0e3821f068207dc00382d69fbb005412a44ad895a16ac2534fdb88ce12a27ecc93910d724344354fd790d2237e4a988de9fab010c31f81e69fa724d4440c953110100ae312802b03a5248642d89210c01381604c86b304a91bd6361889312c624c2378c6f10c0a1bd2545c1c5008e0a3c0fa487b92e221ea07cc6310d2503de07b801501f1299e3b883250f6529761be836b06fe2a2a524ca4914ba1e245334dd79c0a375c18a8e629c0b0c4c18b8e049fa3027c2e14fcf8cae1a9c3974fcd92b2256c46848eb92ba1a764a588ea8d371a74301869a9f9717ac7d24fc9853e3f127e3c451088a15da7e2c6b30e513f0e7e187450e863d7a7e1ced90e7e3b6a7e0cfb30e493efe1d28fbd9016202430b4fbb9f3e068c7dcc17f004107de32381f69f6f0ffc2a0863b08493ed641d88509f671ac435785c29f632444339c96911fd19c633985f30ce13ebe0bf80a088ff118423f48338bda15dc41985c290c7218c47c4fad87ae0f4c5f94fab8bd610ac2318501099d3ea612282b29f4f200412283b907453e9621584d29f472004412472d88c6128a395c5ed0f9e201c42082a307450e7e396860b0e550e761cf85c107393e8635186c09f3f05940be81a29f3b1c6438d80f49f370aa41084f998da21b8c30b4f978da61b9430b4f9583020672601cc0315420d8c54e4c0386ea0da46014095812202542e14f93824a0bb27c8c1c1039d) (ReplayFast.packedGroup 6 0xf84420518f802e05228c6c7ff0b852f663bc8bd8a3171bec4165189806e00c4256518788ca185a8c2c46509450b7e3e582df0eed460e2d18828a303093c1d1517f88d21c24266517d924624aa8bdc8f7096d45e6019807ca2ef006c0a4515d8c1a1eb20b3c16722b913267d984c908dd442e1b8910aa2eb10a425a49098cda24244955173806e107a8b8c6350dd945be23285c292a705b44a94fb19f6214ba8b6d0b9096545ae25c90b9105945a62988673122217c28b3c863129945960b28020a2c71eec8b0c7f50bcd457e0c0819aa2bb0b74095515b8c7610828acd0c90a5d455e23184cca2ab10a425c47b78dfa12e23d8c7b70c0e1ec28a9c165025545467d98728a29f18c4210514d83f20d7a7f5c1fd1fd5452e04980c0887b10f43ee5149808618fc0f5443d8aa610f28a3c5530fc544be23084b2a25b0c8c118835ca1470b6c1ab5089a10e41c60208420a067037c811c463099d3fe637d83cd105d3f9624285c29f771be425949718f8e1fc24b4c049009e133a4b2c033006e15124b1c16d12b7013c2bb4959882e421a4a9c167004123be26e86bf08fa12cc47a88ee8bc7179484444a78bc6129a4a5c591225925063118ff8826f0bdc09b493f8bde3eea221c57d088522fe3df88be92670c54897492f8bd6428a0e7c62b039d24962ec9070810b17bc04249198c32408a11fc1c3047d20ae311903285a7071c1694533838a3f92015c1c100550b5e0e382d685ab071c16a42d9838e0b620fac1c303e907ce0e181f284830714120423d838a08f2121c1c5048510261fe840888170ff4205440d87fa10320e6c1c10399074e0e081d2896b179425a451f8a3e14ca297c51f0a5d14d628f85348be3178c2f845e78bce20aa0c9c5e9032520b62f3882c9053179c41448318bce20c225dc5e5097512e62f284b88967179425944b78bca12da0e8c1c103a1072e0e081ca90b3246442c48ed923223b2005c953001521d64a988749213259448448dd92ca237243fc96510fd248e4b2893291e7252c4794873929621ca448c94b112115664ad8558911f256c447491f92b62562478c96911e122ee4b488ba913f25c444f48cb91962502486c8cb125d239646588e490e324344384877927e21da42ac96310a921be4b1886e8c03248c300490b924a1802484c91f0c011566484855890b3242c2ac400b90b2002a855c5e321553f9e3178fe6a11b16342ed908ca28b057c0ce482f8bce20ba2a1c5dd0a85445e2839116a00b00b48024a678c7a299a7e4c6571f9110761ff841c88470ffc21147778a4a1dda095c5270255152e290854a8a8b14842a245498a421522237c40308dd107e1ff841e88430ffc21044cf8bd6133a21bc401086d13462f584d0899b17ac26644d38bd6134a26ac5eb09a921062f68840834317bc0d0419b8bde066a0cec5ef0339438e1e990e2a12f1f2484b4f9f8bde3e7a221c4f10885450e2c9868b0fe1068e2f781a2a28310b42bb513f880e10fa89ec017029d44ee23184a8a273037489bc18107ae067e2f7819ea26b42f43f045438a421e9c2a151338aea05ea898c5eb085615da897c30f062e3942896c17b225704f486350798bde41e2894c44b0aed449e1e9816b06b525ae2968ce287631e2428f85d9076225aa892c90512d9434e319869692d7204c099896a97cf034406b802095270514869412f952604bc5f351239f9a0fea890c4f90e99447e0f78e7ea23b04b40bd511ba0a60fea3ffc7ff0ffa185a88cc5af0b822092474c95b11d11b2e36b86cb0c2d445e38b8fa4a1f7069487d511583de39f2889c7e312aa25be4b885e712de20aa45ac953116944460af85ef01ba066c887c05b00ce05f47dc50898e8e12cc35c9088a21b0dbc885c7bd0fc5442637e81ef1d11110e3348407088541362c8904c91cf23d44734fa58bde3e92883c0b700413e960778fa48a63147c29850fd88521102879c74f12b2256c4a3509f8b1e427a878c40708792a461998a9106691cae0d2872a90bf002c486885ea1670f5487e507f87a223640c18185218d41363d590b297cb18b430b45478a4217742a34bdb830a119c2e14bd98a3e04b42994a91807e079a482c919120923d64b888f491f3192c39248d990020edc83f48a78bce1eec45348bf879a43ca453c6fb0e9a20bc83989428e5743ec39583b717b206e454885ef209a057c0dc8ad706e60f4c5ed83d717aa07bc15b83db17de1efc2f383bf030217bc0da819b147a030c06f8be50e060a6445288a1114e24644ad88d911f222fc4bd90f1106215542d184baa13f148484f51058aa2153c1a651038a3e15fc09987850ba614ca846c5212119412e290904aa20319a42c4842909ca110287fc1b9152143c61df83d7069a07bc5ea4bd983722f624a4c94b12911cae878872b21f543f616d90508e5717b440083db03020e8c39581b921fa3e542ba90930546067a87ecad717b60d9c87e8bd48a87104c2a150fd856e0f0476950038a4217743d590028e571f3c3959092a1eb0f6c2f6904ca1e343d487890fb83722e1a84fc79d213d43c687881b9152243e62f7904c9f2b17bc7ca50f187a606e48784a9183622a42878cad717b61efc87850b38a42177485950f782be17bc0cd817b01a204ec86350f583722fba879c1ef069943c62f381b5037206c45c38a3d152217bc0c0906102be)) (q (ReplayFast.packedGroup 6 0x321e9938c87044232ca993c21b042a324a37ac6230de94c963289323809a083a990c6a304854c7e32b820a82cf04ec0b3531d80a6082298dc2e30eed4c66019807ea5f3194497c53178aae4c6c98c931719994c6e2ab82131916324c10d9311190d4c66109821504424c446595317842e084c2ab931119594c56026820ca62701341045311809a4c3e328820ca61b0c8c1d2530b8fd61eb2984c4390a294c1e122826aa60717bc97f9303260b06e40da8a32a6074bfc2f79301959a06fc50852ff835606940d78a24a5fb4bdc55d522da45a029297dc5ed103a213a97cc20d0032185a103c20706b92aee55d81b917014bde0d281af15cd4bd657381af15754bce02692f18cae083219fc33f05a94bbe1a181f2a5db06d40df8acca5d70264974c04901f54b9e3528242a5cb03f405f521f8a82487a96dc047052a4b6a971c04d0041002616c8009124d4b861fa8ccca5bf192c2f585ed0d4e1d4439252dd90b607d296dc64903e94b661da826ca5af1cc495752d58daa185a969c17314d54b4632b8ffca59f042496252cd804e072a2abc5571a1a33341118c9299430c1c1858e668aaf155c66e82251915155e110822719410d2672f8f6304463b7a1a3c3490aae0d1a965c5930b2e0202913c177244d4b2604c829d04a94b1e02c8053099d3f4e31292c31fa61b0a962c08b23f94b0e0138f90a583113c7f151fd8d4a09fc16591fd04854af602392bca57f0a8c12a4ffb85963fec05352bd8c8e3fbe14182cb1fde07d22f9c5f30bf21b0a95dc08b04f2090a6f7d2bb1bde0c4472152bb85f60be46e752b98e0620b295bc42909c212d295ac4e7096d4ace3b882ec9beb37d46fe8e5705fe3c52938c031022649c2958c30b05ea38c26fad2b11bea0c2c72552b185e60bd46ea52af8d4e1baa956c04b02ee4a1a955c58f0bba1e7484352a98e1e10c426652a78bb6118c28186d9082e128a8c6c5df23194a9622a8631006e108a951c58309c217c2950c123012e008294fc28b052a3a1294ec5830b9617c248ec61912394a6e2858764a533014c933529792ee25e447b8917096615342f8519d8df23eec3df919ca52b1a243f8500d8ece4032949c0370c62115421052919eb23b5c3a08f568183096401d80c0a51f07bc1e68e90a51b252448a528b8bba177c49d528988721a4a943c03301014a1610c821d1c694a0e01a92818c72079a93fc29f0415415682a87e2a4fb006c0a84df7a4fa37dc727830f1b9937de186830b1bed49f678e8def062e390a93dc03902a13e6e32b8f9aa4f319343e952778b9217c293ac5c909da17c2939c0eb01ca0082938c08f017d49be04980bea3ff16bc8ff8548a4db00fc0218544a4d7183c3098728a4d31814394526784221f3432b8840a4cb168c25947af8c6a1eba930d08724c2423a931d08f210e0494930c0410291497e2d685af07454976122826ca4b7412410852598ae605a4267925788d6008292ac4d309a215cc2df81a2a097163482552538d5611ba928c039007a15128b6c703085211848b6883097cf490c5f38fb9a48606840cf81691f71036606980d90041493e034805d0041493604780f4a49716f425152498302067a923c43301b6133a922c6110f65490e0be8165033949063df834aa3b34764204515382fa454a91fc7e106b2205a91ec24504e148ee0be85c2a47300c405f523788c212da91ac245073948ce40083a0a463060c176516582d245927ddc4ef08c210a47dd485990b21f8a917c805108148b64408868a4571e043bf8c08a4531b7c13a5227824205ba912c60d0f6544f6006913c83d718f40f548a78cc6229a911c00f0036053a90cc5852431488636f826ca43f010449d521d905e42f43f1521b905e41d42f852198afe162c55752178c9e19342bb52158b8e147a558cab10b0e30ea909c1c5039d25be4b785f0a423037c0cd520f8b8e466a906c4070a614496892904e94971e14525520b8f0244d63fa91350bcd48263f09055a0aa17c2903c7bb0f7a3072902c7731f25480e046827d047541de1309076a403093430b48c3918625ea8ffc563033942763df909d12e947f644a88aaa3f71b74396496f92de243a0a9c5df0dba128a0a6c153002205328fcd1a7097147de3bf87e0a3eb164c345845ca3e71bec41751f181320082808c099202147be07784d487631fd41d8500b8d5a402a8f6c4030b8547ae38984cca3d3118c25551e78c9618bc30b48d9830223628f2c7bb0fc107e60fc8236a3c718d48f0c6a70c2d242e48584a10811477e40383a0a3bb3f5c20451db83a6476647288868e331c7438c8616a3af18dc21051d582fe03940cd495f886e15da42cc85912bd474e30687aea3a3119c25551cf811e02f28e6c3650fc1472e4038840a39310ac26651c7a0f2252a8e2c2a31f89470e3e08776a38300f431d8422a37f10a489751698b8e15ec276840722d146f606d8020a377108c31b84a8a373068c8dbc0e301d200827cdc0531f3546d6334910ca367465441251b190020edc412472d8a061cb286ac66921a946be1748776a2c31efc8b051ad8d12185a8d5c46309a946a631f893aa34f23dc48a51a5809a08da8d1c3e10339468636e850d0946467e2de8824a33b23dc4bb882ea337439c28f5199807a10828bdd17b12ed465e2ba819ca32b16f4255519383fe1f4432e51918f9e) (ReplayFast.packedGroup 6 0x2dca92fc24524bd2a661b5837706fe2a62a1ec753239550ee389942ea873101c2bf85cf0a5d4fb60b093eca85750ac389871517e950ae618872317f148aea15922b181d50de3e89140a86b0b0c5e6543386fa0dac5dc5431909a1d6ca17c7cf07aa472aa16c637083910f62c4843ca8570bbc9158785187950a63d487970c2d509e876829691e723cc23e542589de43c2a11c71709a1506e7f1941b084110f629789030ce61a744ab843ca84319943ef46b58d6a11baa0fc3cb22c5442e331910aa83b0784136541b8c6e09b2a0cc7cf07be2102a0bc7170ec950563de836b0fc1504e1e583c318395046a088bf9058a2eb2a08c2b7057e2f329bbc33b0c6a4dda9a3c3a5268e0e8aa07c7cd108150363d487972109436686c8840a8171f3c9cb54098f4e1b9441246d78f4e1b5c4124fcb8a123f2aa03c03b2795474e30191d2a80b3d141888e5e9bdf37bc7288f0f05fe37e29efd049041d384e30193de9bdb37b470987411c1d500e30786150fa64eaaa00cd3908f6352a9b1c60f0802184c2019362a33715fc8cd53ff811e012407851a9808646a29fec6fb0cca48729fdc6050c161a529fcc03f03d14fde22c869aa7eb075419d53f38fa21f2c7cb53f18412082c02b9048a7df1cdc7ad53ed885e40727f6c2e71fd94fae76882fb1d814fa62b0856306b94f8e9f186370b86202c375514f889a453a9f3c125074143362bf90cca7cb3b6c7b2873d1eb112f625e85c2a7c718dc35586eaa7c318e40f453df8c161baa9eec5610ac60d6a9edc0c709694f66024807a9ebf08041af43539db63d7c39d8f6486a30d4c1a88576a7af15742e14c1f8afe162460f53d588c2136c38193d3a52e20ba9e8c4db24ed46f606a91bca79f038408d53cd84960e8a9e5c63d03d1482e3dd920aa79317ac215901ca78f091415751598cd2173c2039158a78b03b401053c38b7e133a9e0c5850b921e147d853bf83be09d29dec6cf0c2d46968d2807ca7771fd44b753b988564d428e6c7bd23994ede026807e9f6313b42038fb10be14ece31a922fa55e48bc37552458c0a491251dc2c5059228ea874c3ad0f024ecc1ac87de90270eb43c0881290230fec8748810a76b1bf491b50f3a1e61f8a9d9c78127631afc40853af8b160dfc3f153ad99be350c39d8d48a75710042918576a74b4e9426d8b40a753267c0d789b8a74f02bc05a8020a74b13642768b5ca2b315fc8ac5301a5fe4c029d1c7630ec23c129d0c2e127354e7e76b8db109623b729cec6050c161a629cdc15d025544ce2ad856902f50fc62b0913287df0fc41fa83ef07f23b821f8c3f11da60fdc79c43f187e20fac7685399809200c403f539787b243648e5539589ee13cc26e8a56936726cc01049a7934e00823f2d23722ce1d323efc7df0a9e1f929c9c7bb0baa1e041d6905ea72320bc85c9236a2b345643f2514d87be1f3c0b1914ca1cf16242e784070f0a439a9c7c3d71f294e363dd83cb20bd4e2e3e787c905d94e260b583dd03414e1e070872309a54e162df819aa41b173c9064a87837606f451241b7836e06ac0d78a0e836f06dc54352bd843a4af2948cfc3252142be2c190aea343177c8d0488d8c5e2232806c2f720193fe63df8ff8a70705940cd4ca1861e3282558d2191561442e2c5910aa6df17b49b7534f8b8e4d3a8d6c63b235949fe3fa906aa44f195c93f51a38096489a060c093018123660b591a2839f0f4c46c41c18382073a415c02910553f7614f8fdc8eeb1dcc308860d0e521dd442045438b1a150a9c0c2e3212d499637c926510594dfe3dd85e6a4af134c268843324ad4df685584f9122a25243a7501d8a4240729bdc77f21cf439c297537989c210a425944c98b86026c26450cb8f9e432a477c4610baa23ba9bbc33b06621dc43d65375830217bc40085df0b854dce0af9079218d4dc623092b6a6df148c200859726db1f0c2bb536b80e61a5a480c7891202147a9b4c1770aed4d9e3fa85cb0b0a1eec4b74f859f0a3bf439b8f86a6cb37dc70082f31bb14d8e39384d4a6c31bf437c89dca6bf069c4c1535d872a170a9adc1311c014d562f68523080227c63e7935482a7140c0a949e993e2136c27689e893e327c427089e682a70ffc2018152a3eb0ffc20091f4a6b3163c2a253578b2e148c20087c726ab058c2bb534982d60d7a7a1c997036226e2790d349137139967908e651cba0be47a14e6585e60bc47324f219c9a3c6c1828f20a6a70ed40ea8332a6a3035423584cea69f15ec2f8534d9c763b641828ee6a35b150421148178cfa46b2408c8110b3a205a95fc0990d664afa83ac5f120ea20b2212c03d0c6e1092506c7110e16185a4edc9db0c2d06de50681b714d141de0499076a6971adc30b5349834a271a7f7c0471fdd4d1e16d83e4a68b013403d528180764a029a1c60503cd4d060d28ba6a67f06c40dc8a8699a333442f790fb267b2af40d78afe8adb15b42f6855d10422134427875d0fe14cee328820aa6731d9c16c533784462b5a99ac5ed109a1a3442753338c6608d401a81e6a64b08cc992533188ee2be2997c1a915794cb60c7852d15f94cae32b820ea653116403f5327918a22d416a52e18b6616c438586b6a45b48b40e94cff8ca2083a668c3b5196732cc1fb92e0996733441fc8cfe995b013402482b09917061c8104c87990e333464582171959))) (q (q (ReplayFast.packedGroup 6 0x2a1a90ac57b2429526e0c1949aa35f1f2c8d74c1f8b0a307a906c57d24194e660899398911b1d5c446538382fa4e0a253c5c7094d00260e38008a2db13648b6525982ca4962907c57f241d25060e28940a9a3119435b54ab864a52363b887b4a90b118c40086dd0a0652aca4688250c765212a67c6810fe153369528037084618ec3f854cb8ec61d7425654c98b6215daa63c6e10a1a12a2a62c67b085a1172390c72109a9530e1ec91caa98318f43da54bf8cce4df2a5ec27127c209aaa5dc4d7095952e631a87b49fdb0ba47f648158fea2052a5bc5270a4a0bb2a5ac723293152ce3fa882ca963093c050436d86da22faa57c58f212152b634387f0a957202c38490e98bd6118c28190e922ad4e1e2849386a95318e40ea86eea77314249dc54a78d06529a457c8af0595529e33b8616a94b119c05051ed8a4647b2a51c37d2841528632a8728a93f182430a87b2a93b14943d9549b85ce4e6aa4cc0e10a0a525e23184d0a92b1ba4412519f895a12a42a0919ea92721dc47050b786ee42daa48c4630a0612a2a47c203055d437e2f590dea91b17ac231850325521cb436c86cd214d46ae37b842723554f160fd823681cf039c9e2548b8cde102446ec8dd125552262318501239152162f592a9214f185c7de90a6a3d7118c28191eaa20710c449750c98f0a440c86487dea14b15a40b090a4a90710c42bb547d8cd20de43f153d58b924f52a09d1a70be1460680b918100414c9e332910ca5ef0eec9fa51f78ef247928d6d08f0a9616347f151798c6e24ea8acc125007e05420c9c1a50325073631281cca2570dac1bf8a9ea2430f641dc9234a22701048d64fa9a74e09c24b0c36b06fe29ca0c9c19300e645e243dc2a30ec9216633191208bd315148ad908e83274bdc0d281928b4b0f447d44193a8fa5214a3e837d290619a42c485e912c244ac0d78b75240e444c3f185a50b42255443d9073105e1bdc59a815910b2064c2138429018624bc5ae512b835e504a4b0d1f728fa0df4a41866928ba16240c881af16ea1eec1e591130fc61fdc4b088d7275252241fd83a9101a2bfc36f932722562d4c28880b9095a3fdc13a512b8dbe20045939159104a10e423890e716ce164403393cb22b609d42a280af22554c9e19e82ef05b60ecc9938ec0a9130adc58a8aff07a20ee41f751138f76444aa3ec1a523ee06bca41837d108a51f433484390faa1a6c76c54698bbe02e43749468a2b317742ef8b6716a61e148ac54879f322092544c37706fa0dfc54454858faa21429d0c13b2741520ea2e807529054d5612282ac898b058c3e783d5239617b440085210bba16449aa8577202e195421b84c50b85520e0d29481835e2d12946d28d0e99518616d9460a8ff1e548d7547d96de0b14573538788564e1a870c7ab21c151ee3708274a8f317ac23192a725523ef42e19247202d10fe21484d9087d51de1598053041d51d631b8635210d459e271842901961bf48b352d983aa091496c50238a0a408aa39d3a704d551c64ba891f0fb9482e1bc920a92031744480544f8dfa0a5a3dbc4290f6d50fe20c84a4a073015481c541f809200828fbc417287d43362bf91f6882f4bfca38941f12e619cc0d481af034a105c53e944f028a4332a27d41f12ea247c3dd807315ce0df4a39944f166951ce549905916ce15e48fb5471a8ba51c40d781a5166a2dd40ac83c306d61ef40d28191260206bc20b807315ce2bfca3988bd12aa513e8da944ea8e70d341a581ef059a513458a51b58b1246d2a38d45d035e06945ba90b3082d4e860c193a0a37746ec2524baf857e0b145d753438076024c12c934304a951be02d93a70235433609690cd16cd51b628884ac9fb33f64361525f87b2497a86cc7cf07be436292fc3b524bd51ae288811aa8d3118c28284a8a8cf187c0e9544d87b25132a32ca6d03aa29aaa31c62b03a551861e8944d876a48d2a22d251017d4e3615b8ae8a37f13648df537ba10a506220bc417271943362e890cc882f105ca1f520b8cd21f7a20bd45d034a06bc20b920b25fe1624a274417835e069420b8b74a2f306bca22513da27a45e2905c3770796482a20bd38d035e069420b8b72a47f138c3a64417882e4bfa874c5650b85105ea2f90e90a22105ca2683ad0f020ddc0d781a516ce2cd42bf85d10f7a4dec91f84050d722bfc05c84aca1d306bc0d290e916a5105e97f90e9034a06bc5a9945f0faa06444dc8aff0a22176c37080b90952046c256846508ce118c024841701f642ec9cb545f8faa214aa26c3770faa06bca26545d8352516e0d781a514f9178e21485e2a8b33fdc1375457a02e170aa2ac46504a21adaa29c5cb241316149045431a862214aa28c7152831459e3a69167097112fe25f8576a8571c8ca0c50e9a1d24e360d281af164d43a6a1f85d50f020eb49c690e9034a06bc5ba50e9835e50fc1bb87d5032206940d4930114fa513459a90e9289e05641e187bd075a1e041bb85d50bd21624a0a895512ae258443d88bd20c6235c1a6881307f607b42d285a10326241c061828308522c54a1583d9056943a61bb90e90cc6513e03a8b44a89b06940d48a7d03224c041ea87cf00e64e5c97b8b15078e0adc769544b848a09baa24cad90586285aa1fc1af287d511e7f98576a88b06a453e5443834a064403a9300a8831afc5b7543f834a) (ReplayFast.packedGroup 6 0x268c819894b15f940ce8198af310922c0c58385df0f0a171c4d1911115e21eec2c2837707921f844aa807520e62bdc417937f23061bdc3f98afb030243a2819cb0710922c0c3dd8511134606f4536904d22222bf457885c7134643dc03a855f15ee460c8198afaab2b057c46e559395fe2be4ac98b07037a29b40af87bf2272457c7ca8af101be0efc9ea8afaab27418457a559192ee23dc8df54d5885253525eec3c307962f72ac7c2171db10b7e3cb82de914f0f24453558d8b7e128aac5c7cb05d20d6aac4c1450a91483ea9782e72a650d963c287bd06ca483a5f6c7bf2a9d2c1658281b917d9443e1f180dd221d561e0a2955aa2db057c9c74c038f7e0f348b6437186e22bd20f5d26d03d5217642e8c02ab0b0d9c73e523b8a4e48ea119c233262147ee2ef91fa9d173a6470c83011d1555ee2e8957aaa0b1dc4a8255838b5a1adaac0d5811dae3a4c10a8e56ab03560471c821b1c39560610b82211d090db60ab836ca0cf419c159557f8e0e1adaabece95044639f2abdc57d0a3d55e615b8e7c851f39fc6d9828f1d4955de153931e91bb06f4536466b8a1646f492b44b18c1a1a62149c61d08761ce420488dd0cd5033e04682930962033c12150278b22421a016c02d204d524e802802d0a5a524a99cc11d267155d62f68850aae700dc8eb55718c221ed2a49d493027101f621c807caadf24b444b556d865607aaab5cb59037230ba47ec8fd241955a646c85c12321559e8b28576aacb10a427284b8a2d71c0c8b55519aa324d3aa92c5a32a49558e3df9182a56f16142709563256e23d447b890f12ee17c42ce937eaac716143dd85a30b3625ba114c1ef045144d63bf87bb2269558639b87411a89557e667880f19c50b7e3fe82dea3074a8c381890f11ea41cc8c1937891fb23f447a91beaabb42e4897496592ca2f9aaadc7a5295d55661eb81a0aaaf00c403e8015017d40d63e19034aaab439484755538bba170a60bc59721ed2cde59b81b9182d55463c887a12109553e1e493d4aa4f172426d9526aa9b057483e51b38bbe1ba48d9526789860e7a545c63d24cd17e60c0880707b60e8a002c6490d4a0a44002423f9112224c54585f9047d552e3dd882eaa930df433487bb20a948761e487030f764872a07c20b263e503aaa3c62d0dd555161f180ef108216f42e084d50ae6068aaa1c7852335430e2e8877f2185105e4068416a633057409d907ca203013498c48eb91d644029edc15f0335167e2f287bd02b247344aa88f5120e167c9ed4ba9862a0fea5cfc09b01e92e765cf8ba90f122e725cfc7810f0a2e7a778ceef1de61ccc77855419fae02aa4f8c5ed13e148b60b0895a949718949164a499492292c511553f8892013c21b54a18aee3ecca5050a582ba4292525c77f149512f60cb84bcaa7b13f43318efca0df0f4c83754058c9a485c7e384230b1e1a6a8edc17f033537e601791db081124ce6fc8933280954ee1898e42aa730bf47334f0f9e1e0bdc1868e449e1f39441808f0eaa6f00849e6d01727993e0e38491c89cdf185c34a8fbd0f260b8c8e14e699f0639bc3118e689f0718ac3128f82aa6b23d4839912f0aa620a2a99c7c706b554c60b1835aaa5f41eca96c03302a154ae30186512a531ed43f8518b8fea462aa93c70308c24a5c95c551f8302547aa92c5530975548e0ea8817046d54868b78616aa3f0f5c7d3551d89922102453c2bf114d06760ce910ea0db1f1c8364a5b80b20832511ca5b0372288aa8dc5250aed5466a6c890eaa2f0eb41b183fa8db31b6430b551592ca17a27fec0b3017600827d4c2dd07763ea2485c3fd12150a7614e86511ff94d2e29185250b6e16e49a5550b81164c163518240a60319446bd4ddb8dc212b26bdd019041e015c2bb4d6f88aa542a05ed15f07c9024605e80910335358e97f93052601356600a800f00fd355e12d93329aab35546b18187031235bc10a8d7a9aab355c6aa818b1ba1355e6ab818b1bc608546ed4d579ab208546ab4d63830e06246b14871802a003c03d42d78ece0b5a067c0cf10e2226aa89c015001e083412381e6800b07d40028242aa1718c434c519d879e46725e7d50b179d5446024924caa1f057c9b981172a1b05f40cd550b83722baaa84c16101ae066a507c1b9036a283aa83c1b50372291a09ac11d026954161938f92aa07005c00d80f4a97b003ca5e55018df253625a8c5c70b9217345a854bd813252f282ac58520a9514e3c09452a9ff08dca7ec04d04214a8656b82b717a907969f0827103c906760ce817b009200cc95054fb806a53e631981e8a7f307bc5d852ef8a4e14840a852998b222592933c32f27f13d16933929902d2068a791c2530c2d3c7610d92ee9ccf399c7278f23060a3c72733d4f91cce0bcc7a254f985e20be472f54f781ba438aa6cc8f520e65362a7ac58b06fe1f82a79c1ef053153c6012818f014953be11192c2a9db011c14181f4a9d738cc72c821d1c31373e6e783031cbd300e824895e95332a6460154e98f7e0d32a73c3b9247953963df896ea9c7048c0a454e18a4214943da54df879247caa6ec15f22bd536e3e78840a9b312e425b85532305535e2b9819aa9ab20bc85c84baa21f057c0d04e01869e3e6a6fccdf91c020c4c6e750f7a21e43da82fc54f20bd534e0b6835a92b31e842c78958a76b13749da4a878362)) (q (ReplayFast.packedGroup 6 0x2a1c5078a7d037e282a503c18123bd275e3bf9438934b275c0dc89a4940714342878a3e93f71864322891922fa19ba4fcc027149527de0128c8a93eb023ca5e41538bbe054a4dfc02f137d26c615589b093e71764ae14805900a55fa4f7c5c91f61276631589d893db096c80549eb86064ce24f4c11327fd279e2348f82805b189c01649db9012276a4f2d3630025278e13392808d6b027c35a49598bb625624f0c5dd233d054e0a994848fcb13743f249df8b1251f24a0c6a31281277605c947a93b71f2ca3f46d78bba1b5a4ecc02f0819275685c956493a73e5c9f989d184060d7a4e5c031239d270640491ae937f18ac8ec81c0937b165c42949bb85524b42046c27d011a4c824d8c83d24cd26ae1c58fb2843326ac10c8e39043a39b210cc219042a3bf24d5cea11d0a088c70e499f9356267ca75821b043e38ea4d5c9ab2afa08841128e869357386470a82271c3d267e10a82192b1d267630295709337136c52c4999801e007404c8fb892a3061c4a8499595b607bc58f4993844e19b24c8c439086d263e5cd8ba50efe2e8a483d45d267e29a40de8acc8af30f248c545598e465512009c013032206949d440198326358a009c0191e86263c483815f003217bc00987d51362100c2918a050f7641848b690f913c2500c4eb83bf06d615e42c8859512fa1c0c4fe89ed12ee44d447b8a03237e15624c7d0f5120d006600c8906897317744fd40198032004c3ea84b9109925f638183c9105d12e6201852326ea12e400c95b31356004c3dd89b12a9e158c0dc938f134912e600c80130bde1f540dc90612806057cadd40198302004c3ea83ff0802007400c83db100e47b42e2897d216a067c2b185750186424c9cb88530dee1d6c07a87570ea6117425c811328d912e60098585097227a4a09498587b606048cb939692fb100c291937513560f6c92489b1002616149e8890f11ea136c06192370dee24964929092897326c44f49237097210a44f349258aea42d2483c99f0372271a414c3c92185184e3bf87bb219a24922f2c3af20c9168637c882e803f17441d695b68027004c790801f0b4256fc0da95ae8b4356fc4be81b1130515669ba89f2803f26c4009801f104e184c307801920c244e44f089d70e5e084438189b90362265c03985e51391007e00f85a11379007e5028013937a261400f80130ab2211cad945598b4226c4309860f140e1c94414916d0ab120a69b089dd0c1e006483089e5042206f44ce8073139617961b381ef1d2d168689c89be8ab337dc4ce4013937a004c4c2801f132a26c426d85c908c2266c4dd87bf27a61efc4cd882909b617242f286f90ab2161c0ab85f112de243c2d08907085244e44c84559933620a44c985830852136c2e485e50be225bc48789130b4223d49b8855901860554a6e81a107ae263a4c9c9c122da26648fa89929383263c03a89d2937720a4830913913a1266e1df882909b6172489c924921f2263c06185870be2243c47a94d926e21be44c8c99b13a520a626d85c90e0620a43fa89b327aa460c1df83cd2492030ca6c9519121e27ac9e885930b0e4eac87c89909367136c2e4854f0aa617c48d3912e932b26c44dd90612272277c4df89d513f21c0c1e687bf136620bc4bb897911ee245c2f8854d0b0e12e44ca80c329b926ee4d884e713d247d44fa49b38b8a16742e589fb13ed26a632f90fc9053172423092972a6a20a4487854f0be126160df81b91305004e4de81bf002626a49af89849353004c00e80192b7a56b24d3c3c524c9266e8fa89d88b9b176c9ac40138026007e0d789b2802726c489c89bf20c244e42e684030a464dd4009801f003a00644cd81b9137627044d389a5078a1efc3fa918329ca26a42c38075131926fe3e1884724d6424a4cdc5cd0c2618543078609137e278c4ed95ab133656c403a8a092ac627baae1c3af102926f64de81b91401570605c86e929cd56fe00e80192b7b53748b680f4aa4f24449e849f7940627dca938a08a19b0d6486655bb837a2632ad7d5af131956e606e93da935706e44d54ddb8a2202e46ed53658a4610042c889f09f6315ec7d84df7836627024ddc4e109ce26a48fa89ba9b9f4d946fb82f70602373aad6c97d0366260aa9dce672b5a54ec78755ad9cce0c2478745cd8b9a26e42ec85d32b5927ae1ff89eb255627ba2e6c5cb0b9956de3c49064ab6b0d9c16283fa936706e44cf45cd8b9a171c4d955b383722702ad8c15f26dd56be0dd8982a3eb144c8fa55ad87fe280c95589fc93670ffc009801f003a00644d992ab137d56ae0d98a0293f720048f649b1936227eaad4c7a52b1126c60dc89b0ab4f16442a251ed8bde06048f655898b2256229b2cdf726ca0bd417f8e5ea9f708d4a7d53ab8f8e17bc0b593aaab4b16e42d98576a5931ab496455a38bba421a9dec6db2779568631a8616ab3f1f1c3e78850a95710a420388ee91cf18f4a5544b58852101c230843f11ce12d2acec32b279543460a290d0ab371e2490a559992962fdaacbc1c30c92249aacac77505d9564e2ef90dea3f34a8c21491f8896f12dc5835033a2722bc225bc4b7078a0f2457a94f715e112de8198aff20c22bd489c8af11ff21bec4bb88f7037a29b4a6e80c301be2bec27384b9096e15342d1859b29c943a627386f92a3140ceac98b0515fe2c0446e959520f2) (q (ReplayFast.packedGroup 6 0x348c45a8d1d026e4a9468c424184760c94120808b10ea32d46918cfd043622d456b82351a3921d611d8325177e21d41f98d1090eb14840c78afd004a022c5db889b10d602ac23891a907e61e36689852d1a0908ee045823b18d2329416ac02505a908ee12082ef004e08ec43e81c50f1a072a11dc08b11262edc660827904750906004808b05de0fdc1208c7318de3204638831d176e232c634424180120fdc43a808b05de0904324894f0642353468988e51951253e0458d2119fa3254472cbb71197238c0e24649864a0c74691424180120fdc43a82390a4a148c290864904820c7468e8651046218cc09b934b0c2e34648d486d51fa9090600483f70c92009404582ef05aa022c29285231a2232946a281c50ca221f444982410d3e1a8c30b862d1a911926012887501160bbc45a831d119634443248ca49197186c5db8897110224b40e98899192122d630d8d2119fa2edcab7889890eb022c11c82ef19ee33a45db8897110224b467281c5191a0cac67c88b519e6191430d8874916b0cac67c8651046218cc09b934b19da09947ea48998c8a21d611387d9200d002611c85bb0b720b3400483a907491e3610a8cb08deb18a40e881d28c9307140e8c1d111090a9e32b82a7042117fe6968d2b0cae17f6292852323c517ee11793148bef086c1a081f38c9207ca23cc6a5176e1cec322889d11961c1216ac2d5176d0b663a9883d1042212a004c00918e2022c0128479023a009404582ef05b217f412082d583a2226a004c08b05de00242fb886505aa00944a842d585de022c00485f710fa0714292852318e631a419582d5116e22649828241047631fc34f82790c7231ac19fc6570c2d0b56641876705de022c2fb887d038a31a42b3855b201a0b5419f8c6b067a31d47cd9577054e315c11881d504fa1fc41b58bd68bef224c45882410476480c2fe827905aa0b6419e811d18ae3e6c63540098012022c1778c811a4204742fb8ca5038a21f444988b1048217f416c45f7804a022c1958d4d13d611e645c81d190d625420e2c0270442072a005ccb519860cac642400981162edc44b88b511022274352823905de002c63981c518fa089c32292cd18d20cac641861b0ece00220e2c2cd0a4201146418337026e4a9463b40458a4a148437a400b81162edc44b892d116a220416681c505de14942908025023a27ac16982d9067a0d041b3836b0bee17fc2fd81d1001601148038479193e325419b86f58c5e207c985447988f234741958d4688f311e411881d503b632d4ab68cc288f32b5c67f81df196a5674661432987e632d2152c3f318e504de3138cc501160bbc01a8235026e0ca466382a50a5a11e437a847108ea05cc6908d1b176e11643af93f72052225c3ea8e13129e20343c641738a5a00a4662808b0a42063c5da88e5005a10e465794f110d2219443a8893176e05cc6884caf95ca03f415c807f195a2c4a5dac08b10da254237ac0290116401446d88e5112621b45db80ab031e348223cc52d0052333c0c784792a82401223cc6b90cbe148423a847919ae11643af8b4316d24df45b342a58652331c09b82350c4e0ff4662808b038a1bd423a82a519c231b466b86a50646116466490290ece190c7fa8240854b08d4662808b038a2ed43528bb7112e0a946398d1b0646116467490290ece190c49042a5846a00d41528323177f0fcc63842a5998a022c05185bb0b6e148c29385670ad22efc328804d262a4c94010835b054a02825dfcbb7112e227435281c5177e1d9c1f98ce4977f2484acb8643197611648144bb5998e16ec2dc930d19011bd61948cc7046a00d43138cc50dea2ed25dbc27f25cd2ed6014808b190231b413f86a50486225c44d88df10d61024053843901fa03fc03f804918ad1bd609b9182865304dc99980a304e104de11a9333080a028c2db85210b520ca418e826509561bd409b8ce519ea31bc6578cc908f614b410d8bbe826f159c2b486f506ba028c2d484050b6e12ac11a81370a5a31c46368c7f08f631ac10d834117691bd611a86330ace15a43289315264a4d2c153835a826f028c2d484050b6e12ac11a8029198a022c2908bb7177e04dc6368c7f056e0b1437a4bb7846a14842b3856908ea11ec66f8d3d1a1e11648cb835d197e086c1a08bb6a32f08d431985250a46194498a86170d2e1c2c9a541378c4e14845df900511b604dc4498ccb1a1e0adc990518b88e246a28c1c5bb0b724c328bec64729d9433601b9178a17f10e404150298c5a1d7c34b4cc78c9640a2662ccc5198d42e6296847b17bd40a629285230c5a4782805c6a70e5133161fc8cc49f6300e49774e679046399a193c5210a4e00cc19381509f0716e42dd83a482e705cc0c3852d0271107e2db85210b52107a7a1c80f1609107e8dd841e9e4300c42918527011e507a787c55b27ad3a5e0f083329cdb15f42974e678c6a53825d9c37b1765385630186050e4d24062be83ad1201381e23b8d349bb324cc1c08dce9b2b15f485f44c78bd6159426385c29943364470a8d94926724cc6ec8ca11ba20c347034df79bee3c3c7334e1d82c60d7270ac4731b1d37dea9c953a9bb324cc650830506123762645c8610d8d2a1e3e387c307c90e5e1cb935c94b3214442787eb1049292e3e59028829704940a54a0f941e0af41648bf8941f291415f8a5e9413) (ReplayFast.packedGroup 6 0x7160e28009198a074412b838906564afc11f85670ad20d740048cc507060fb465b8c6118ea34bc67581c30112011c012900d0682047445c89cd10bd08fe2b38569047d07460e28009198a1acc292852303a2195c30b81dd0c7a42b491341d1838a002466286b30a4a148c152861703ba078431981d115ad0a96194864b03a2190c0e28009198a1acc15392bf15ae0a9401283f318be09ec04480ff29da1d4c44594a910ce40c2153c009198a148c293825b03be092c010804907e609ee62f8d1d04f6347a140cc5718fa09ec63f41d18436089c65e41c58012331435980a303a20a9c19d827502e617f43218657046e267c1988009198a0bbc16d838f0502071464a8c69190a325c0c7834315b90a0643e888906520a041f98d1685030a0478e42a7876a074213dc0ff0e824af2120cc7f08f631da0e8c009198a1acc2b3856904760e2419b81d1047f3f741c1835a8477002466286b306620cec16d8fdd03a304bc0b9c5250a46479a004c3f9001104be11b899f15ad02ae113913325a500260978009015608e40e88c7102e6009411d41738482028c67e8c91031e05cc292852303aa078413886a70eaa331c30b8ae91a16195c10e8cb0847700240e8824118e204bc0558239014614942918731047609ac0f082710d4e331c67e86171a160fa40c786571a0232c44d8821d18ba408411f886484830c74648423b8e6200240e88c71025e02ac2908cfd19220fa40c783251a022bf44d8878d18ba46a47ef80ff0a1e28520e8c12f015607441208c710e62009c04582ef19fa0fa40c78d011362317407f902113f221a4687888128ce08ea120c0270012022c177824083a3009c004808b05de0744120c32118e21bd468941d1839204bc0558239014609ac3ad8b0119fa063c63841738eb62c02097c009015608e405182ef0b6e16a4097831d064205cc254826f05b207441548241054e341c13d8d0e855316a405185b70952328c64d847704f71d0c3ab8be08483071443e8885112621ac04585212a1634f408680a7254a0b520e8c1d11a86327c6858d3b0d4611dc3a182211fa507462ad85670fe208e4051826f0b5216dc254808b0a4a148c154822704822b5c32082370cae0e0430b869f0c92519c43e8893048609dc13d81d11a561d1416a8fd28c930fb464b42d9804e009463442a9854e4a446878c910d46088c7e942418ab6159c3f88239014616ec2db85230a42149c1138ad7046e45cc1c0804d006e01dc01080a1055207440868a4107da1f6416c41d19a82349c3ec827b17ad05ce004812f06420c74055808b05de159c2ad8cc70fe20744012824102e634ea120ccc7011614840868241193e342c0e2888510d6029c2388475219a34ca120c241044617fe1138c9084831d1408682411922519c43f88ab059609ec1c08d00848309041f682d90fb217fca778381192d17fe3a2810d01161484442888710fe21ac48688ab014e19c433682cb08e211d421c864704fa50b46318d251c0232e216cc3811a5d090630f861b1951074663883ed05b231d2097c0ab0116028c2db85250a4616a40978c79021a07443538cc718fa1d141208471094a18dc30b86430cae31ac13c821d05963fec456800125b90906055812f03a231e411c80a30a42090423a90cd18ed090663c8cc718fa1d1429085650ab6090413581d5235231c463b845d044e10ec5de42418ea62f820e8cc7918e6028c2d482390b6e09c463f84a908ee062c57c412f8156022c11c80a30b6e16a4012812f04e212a40e8818f1a36347c08686a308ee1d0c0538be110da1d5c4308d1d0c321b0a0e8c5a9014616dc09784a9047209c457c81d11a3611dc68f41d1814616a411c812f04e216dc2548af903a2090216ac4751c0d0906290824108ea11dc69a92a51a8509062908d3b1a7a11ec9528d3083a30fa405185a9047204bc13885b709522be400481d104820a9e68784771a0d090632f800901561bdc113833b15ae08dc02682410bfe11dc6934241869e0a9a0e8c65f15f2148457e85650ace156c19291a90fe211743c68b0315ee1f642038d38825f0024055808b05de159c2ad8cc7025e346c69d818f03a20c9468387f11a82089c3ec8b0303aa2baa0e8c02502e7326c0e89466825f00240558cc7014608e4290810d02e6063c68e8745048209ac64a93370ea604bc0398a3e8483331c68e86a70a4a148c31c86490c2e33f430d87d90c86195c113866d196a243413c88ae82e7043466386a7004a022c17785250a4602944348881125a05cc68e874528ce325431c86490c2e33f430d87d90c86264a0b9c0a302e608ec3a28753160108ee663823a82e7331c35382390a4a148c13581d503c2185c32b817304770fcc68541738e8a05cc10e8227196105ce3a98ae8826f12a49984009801231bc09b83f719d104de012808b047204dc64681d105de071467241378a42159c2ad832b19ca33e40b98ced026e14b43f88cf3044e1f645e581d517d105ce012852123523f7c2388173014e21a449684390a424a942278cf319de089c3ec87450ce105ce086844f19dd02ae004808b047602ac18e81728157002404580ab02e733dc16a8c6e815708ec045823905de1484192824103aa077c43a88b518e234446898025031e2edc44d886b015611c40b991a91a0922d611d83f310eb0c9404582390a42))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7c46f84ab1a3220ac1fe847b0a5610ec48e8bc30ed621145e0956b07da25ba0fbc3f31a410776120800703ee07542dc85670ad216a40ee8b05104a0c94117835c83bb090400381dd0faa1494290880d0f5a42b2120c1db001233142918527054e07dc0e2802b019a09041178d1118ba343c6858cb10e6e191407f8fee8483076c0ee81c5019a002466285250a46149c2b285670482018411780210cba3c8a120c00703ee07540e2802b045e0ca4140827b031e0dc4a3241f783aa07743ea81c5019a002466285250a4215942b381f70cba464c9648241103a1eb2120c5bb000e07140668009198a16e42b38569066a0e3c42081a300160fcc6388d01031e0a92005cd1d19fa1f646914007838a03340048cc50aca159c195800b000e074c0fb82410639074e0e98d42863b095c94140078016156c0e2832b0ace1fc40048cc504ae00ac29080071faa2f2c94182d598fe352c2968d34800f002c1958009198a0e240e280cd05de0b546a18d4919ea352c68787670c36226449488891162001c1178cbe85ab07142b38009198a03342b282a983ee0906117865c83a7352c3ec8d0e801707140048cc504ae033405185b70a4216a435c800b23523f7c25495610212280a005c6b90ab6071419585670fe20024662838904ae0ea401580cd014616dc2d484ab0482002c23d85f71a6e34cc6768d391a0a1a843228619038e1d9c3ec89cf1211002e56b855b0ace1fc40e4852117be2f8c3c681d31a9a351c67c87370d4218643618931111208bc1a1800a83a71f640e94241814616a42db84ab0ab6159c3f88c7d0482320c63887d917c507160048cc5038a095c99941c58146071411d802b019a0aa418e832104820b540c783e90bee34d411a83408bef11ec39b8d3687d32ba40ea8b008643033401581c505520c8418ec0a30b5216dc11d84ab1a3e348468c873708f608d45e142a9814616a40e285b7047612ac015831d1a3e31cc68c847b030e0aa21a1c2850bed0c7611a80a3038a08ec015832104820b540c7831d06831484572847b080e34f422c8ade8643028c2d481c50b6e08ec255802b03160aa218ec7631a610aa657081d515f107160048d57198900ae0048cc504260714015825b250500ae01582150436324214dc62d0eba1bba0e2c02b042a086c648802b043a086c0668009198a028c2db85230a4e16a40e28c711a22343c6858025031e0a1401a9333047612ac682862308f605cc5878939048e21ac0109021009231720e2c02b043a086c0048cc519fa095c9998d0a8057071405185b70a4216a414d802b23523f7c14ec44f095100ae015829b197e07140e48c6b004a03346608cb90c4611ec0b989351272237c43590050016063c08480ac853707140158c6b042603340048cc50a4215942b3825b03ee3f5432e8cb90eba27b41db881d196a4cb466141c5805632141108cb082e71cdc350847b0d8500ae10980cd00123314177852102e600940e2829b05520a74328811d063a08849528d0f00560c844428c671a6e21ac04480ff08f6029a190c521254a0bbc312802b0e6e1a84442888710d62184361847b13ee318a18ec651023a084c14e8521194a316418e893919461cdc3508321067f4a9464c43218642188c361411d8a4a148c08e431d81fe0224012886b063a3264053832188e211d423d8c9b19461d7c356825f207d0c7629092a485530714154429b838a0a6c32882a9855217fc64f42a98442088c685429b84260a6c99142a595ea2c1c1e78abc8537071416d8330838b05cc1098009198a028c2db85210b5207140fb82a50bf60134154829b041e091ca898fd50c7a12ac18e8d1f1a4642e468c431d8ace15a416bc38906b50a960048cc5038a05cc10982a50c7a0b5a152c1f7054a0b5ea8982a98a46149c01a92e2854b16a42dc83a9104a063c05185b70a4218fc0f084ab15fa2c1457c94010a5a203c69a423f9a86203c6a3423b8b6e14842d491a91fbe113425441f78a4a148c35686390c2d074e2968d32838b084c0048cc50c0600d40f385230a4e0134125802082e705cc3288c7d044e31c20b9c2ef001233140b985230a4e00d42fd804d049e00820b9c2130a4a148c29082d918d2088c63e829d0ca24a9462b8c77011203fc31581d3110a21ac0538241023b1ab45f240cd819a071463840cd838a002466280cd257e0ed41fb8cfc819b07dc1d4818f019a05cc08e80a3047e09d411d423f998e0cec2fe8657190a088c65e4173823a0b640e282ef18ba40844348881259a3242066c1c5023a0b640048cc50d6605cc10a82ef03962214435887d10de033462e417381463164810886910b605cc64f821d22f905ce1d485b90b52331c0b98275104a328c7a18ca8819b022407f8283008e40840d280cc83ef07dc0e283b519f907de0e28009198a07dc67e8cb1071208fa0fbc11d038a002466281ed19fa0e240e8c12f008a0cda08ec009198a1acc0e881c505de31c468582a51a020aa467e825707120cac95f823f19ca344c62e8cb1023a0d1410e917d03ee0b5a154c1c5054a0fa468042a58012331435981d1038a342c63885250a46149c150838319fa063c15281d503c2077c30b86571962087456c828318ba0a9e04c941e854b0e0c15086b30a4a148c95f8af118ba0e3c1418335196218f419f41d18a4a148c32586330c2d) (ReplayFast.packedGroup 6 0x2976249827494830ed412285f8836706cc0dc8a7a947f1be495a4a0d87b6201c0c085730ae21594a8e81a0940f414c2d041e78f8e165c0b1880105b60edc3cf884906ba0cd419987f10ca20504319912d1cde079c369824d104a16bc9a344c780aa15942e184c7173d280e1358ad68e1f1c3c88149f7807653e24e5c9f71395273606f88ab0a1627344fdc031023524be98f9019125d11de23b8ca093f337ec72982ff1e2127de544837506e62a3a4f6c0df0a16134449789cf8b7e535a4e6c0df004249649c2924693972a245d98a9c93631ef482a49a1907e1f4e3b687d28963181c25849939d720a2c6d7495190020e92455c4031155253e2008403099a004a49cc429172124b658a8acd01962d72491c2e1201d24662e78d94819f1a9406748ab880222ac00948e58e2e004c50648cb8c7a07a4118949f248a299c4a98a4b06b922e646588b91bc1232e9f588b991720c1c17a8ec29173378c1788dde916b0a0c73d48af8a42554a455c50b099d0d561aa834f0eee4be244dc17925de4da244cc017001a0542445d1b71f7121d601c803b1b9d07ae2c881ea812300c44e580908be316142f8486f88c64aa20f5c5dd229207acad147518d4e1d4481b4699a42e1a62436c86d10de378417f8ec090df0c2c1798dde90db38cc9588dca90d3003c93e486785ee323242fc033029107de42f81f71be5217e17982f51ba520ae78c83011ecd208e301915c8fb71c7c3e694c28de31bc41ab47d9a14650bc16d86f18cae1bc23ebc7cf02d60d7c3d6d569137606823c7d04926291e3630690128ed720043b4c5df29291bd62c291cc8de3082c10687cf29a51bbe40083b723011bb62ed858f210d1b0e28786e909591a4e1e294e48c93201c1d343ed90ba0d720dbc1b703760fb230dc193159917fe0a6814b06650cfe19f8a5d0bfd186655a81b116e117fe1bd8367154117f60dc81bf142917ee37184aa8bef17dc2fd8ecf05e639022fdc30d05ee38c22fbcedf1c660c04760458186e614ae15b83fa8a4705ac1ee91b88813159c7d9909887db06dc0de81a914650fa61ed8a0686e30c949e543458c4600a42044341813203d219fc33f14ba2a3a19fc36914ba2eea19bca7d09e629fa195ca7f14de1bf453c432996a606f453b4321985206e45aa431d8bda17ac1cf42d98f1e1dda169c5df09510aa63188fc70aee1a4c153c58f08450a9617287768537176c86f42898b1e15da143c5db22750a1655892190af6160455a4281801a463a13dc6e104ab02e4254424183fe0d7a11fc00f22ed07ee0398d6283f318c4317908683ef0c2c72341f3802201fa0eec1af158107460f782b71cfd072e0dc81a51719071e56081b9171905ce0d281b9174504de20b8acc823b3fdc84340cd807e53e2053ce7f052a3baa043c1b9034a2e92022c3731c0900ae88d916080170f44836400987ae46e2003c1c7001233141c180cd0016071c177802b000e0b6408e81cb110e243443e88b1001233141c483b5010e159c2dc884105de16ec2b4833703a2011480881a3014e2f745c283c51711029e6958c751a5a34a46758d010c4a1914803836b05a5021e2b3856906b5002e0e382ef0056001c16c811d039621fc455887d111203340048cc50b72159c2ad86ad1042097c56b838310820e2400580992592095413b8087109605cc94a86ec810f1cc43b082cb021a349c69f8cbb19de0d1409b400b801233140e3825f0712001c16c82ef005604740e5888510d60e0c56b88210d5a21fc45580cd0a4a148c0438255056a07ec0054087810e093c0ee81f301fe029c23886f10e620b2c143828b1a5907ce2b485bb0346319c6308289034a2e0a0eed02115e2319c1448c60838f001c0048cc507de0e3c19841c58a4a14849854173904645c209bc28503e5047608e83b5000e04da08ec007023a04de1fb8c94823b00ac00380cd023a31a40048cc5030e2b5c65285b90ace0e0c4208c97160e0a241e28af103f22bd208ec00718d2061c003811d019a32946518737026e31a416c852102e62da40228ca90a5a0cfa0b9cca50d421cdc02287631952326c310810d08ee3f640564137994631a405185b70b5209d464a818f16021d8c09b8c9a823b001c0668ca518d200ac0048cc50d5a04743288c85050a05cc64a818f038a071c1228ad8838f31a465286ad023a07140b986510a4a148ca91852126ee207419d41c58c5a148456b829b15fa19e43768b01103a1cf46548c9b0a5a124464c4173823a18b4356825f15ae19e441086ec8017568419b4007838e002c00381c5005603340048cc50aca159c1fb82a902e5071e066802b038a001c0058009198a2b5c12d83f702e7148468f8d211a3a558435086450c3219b4495892302e61b0c8c58d1880170774003802b0012331456b825b0016347c055c3f31a1d002e01581dd15ae07840048cc504b61f5400381c50a4a14840e387ad001631f464187d918e1002e3ea85210a4a1eb4005818f15ca2bb43bf823f0156344a0e3c0cd038a55840048cc50056077456b825b0b52001c2dc8521101a20943bc832503ee31c46888cfd1a1633940c781c715ca2ba44d08765123a135c57387690b8e48220fbc5a90b72001c0048cc50056077456b825b104a0c9440680cd038a558405185b70a4207dc1f98c731a3a33a43eb89fb12321f6c0e38439126a)) (q (ReplayFast.packedGroup 6 0x30dc5e9931d2211079e2ff81cb0316061c0f381b902be2fc41d586d10f7e0f141b181b522be291406f807317ea504488d85a08da33eb487c41e783722ffa0e5c1b90bfe062c6938187036a069498c81cb0da2079c6b146e38f8e54c20f3ccd10b2e079c1f28073171e2e2c1e48b8106ce34049f8928e8da306d498c81a50396057c83e859700664c640e790f922be0efc06186e3057e1bec5da8a4d13163fe4630897714ae23dc45193b50532294c0f786d114712ed65da8c168dc7269460b8a4484671f1c0b182328da334fc3cf85df23621b8c7cc86d1213219f43f845ff920e17fc0c58187036206e48308ab9152e2a6c54f8a95196a0afc7fc83ab223517fe0c58d27030e06c40dc8ab9036206e454b86fb057e0f245048529076e073c54f8ff912ea25dc84d88a31a8e0fd487f85ff151a07bc45f829902aa030c8af4d47836206e454b8a9f1ff225ec46b83b70792282429495b5151a43fc2ffc79f03aa4bdc03485fe9a8b19547e04d43836a35120c5c18b1a8645b418d4d4594be27fc60b431b83720c6a6a1c18b156706c40dc8ab29a7b44e45044c438372310a0e5ca65140a4dcc5d3418b9a7234f41d5916d039634e469e916d274206e40d28d6307ea0fdc0c590fb138e34846bc4d3d9a7214a45808d3922da34f46b18187037206945c68b8f174e04cc3df83c500e62e04ada88cd119e41cc33985a1105e2e6437b80e129323f2c5ca920d172134f669c916d1ac6349c69c83b722da06e40d280731a7935060dc93409a7f20043e082e305b134f65c78b81058a0d9c7684d3b8bbe422a69cca092272241a69bc319245934ce8ed80209a6333cc25684a90822461a5eccbd90661002e0b1800a94b715dc8248a5a9a5f03bca4b4d2d836a06e45314d2b81de2f8a694ca47003e29325d9d2050aed0fb60af85970f8e2ecc83d952f00ea149c09283ec9a4f061c4274d25a0a61602690c0af218d0ec61d785d30f12417c1d84d1b97e6007c60b8bf09a2341844834a9587920f1454a4d0fa02e058c16d93a106ba008498a824b0cb656941d24d0ba24a147a4e9c1b514c1106e2ef8f990836128a1efc7891889080616f87fb02c61f3c1ef94190e4641441af89d31f9208047d447ad82c60f8466080730f5933ce37392d4830f061c67981729a0f1e5c9c04cffa8ee4f1a679d0f519e533de301868529fd032e27180ca99eb19cc9064cf3830e1862660c7cf07c24d22445c3e30ab2490c009888a8ab30f8c2ac80ef198133be410885299db1f3c1f08be09987330c8494be197c22102675cdb3212a3a92053c0a71b65330e1ed8cc18aea068265fc3db03020e9a30cc1b90c3132f60188d59017d32ee24384970b8532e613689f704e1257e00b815d12bd32de136940704e10a4e3228292996b2a6c1b18a9e830f211c0c34c97951a0d9c54f490b8c1a325a45dc7230026421238dc1b514bd07c61b383631761061e0f881870d7b43d46b146bb8d0e217218fc2c9058a28e20f8c1b903e2061c87a831b834a2e820f8c1b903e10c662dd819a83e30c7c0c38843196a1c6c0f842d1a7f230020f8cc7f0f86174c87a81a5010e2e345c589c3026607c45c7816307aa50bc03992f306bd07c63c483c106c60fec40888cd119e1afc35e86bb117a22ec33983190636147cabd853505a200bc88281f112151c6e421818719721c6c0c38cb5196d32e62cb95b121ed32de0d290f521662e3c87d83b500e63b441b38b80996b0c7c0c38cb180e65042657c1a517151c6e1d78086863f06e465781870a521c6c1ef905120f60494a97831f07dd1c6e0d2910f171e210c04387c30bda1f6c38d8b8d02660d8c3c4859719963b7c6f087eb00e62e046bd8a8b133d1c6e88787c329861c8c5cc871b0dee1f6c4e385972742420c9c087f1210a1a1c5c894ab172a1b648634caf830e0b1488781b9034a32960398b80830f061c5044c978c221ca20c3c1b9120e1f0c2f68529100e0f6c42190932272061c0c08f95033e15a464241878362325c54f8a9707822acc15f83db132e2f9c05b8ca5030e35f2652c1b107b606040cf80df1f2a158c64b8a9f152e0f044218ab7075e32bc65290fe995f14a40a68a9b06c637ea652c7c321260f6c1da83e90bf2380c7e295050c961fc2651c0df20453266333874c992f0f840b58f94990b17842644c818dfa4de263fc3ab075e303a63bd08313824a5430b4c75857e13cc3a64c6b8d7e1d22633c72329851b2e1db82df28521b2c7d14c61a3aa03ac0104c5d8e26142c06f925498b31b843b24be983de44149934be58f76537a5f1c15f2ab12f0612293a1076a2f025f0c7fb10a52f7e1dc8aa097bb0f6c9244bd781de3eaa0d9c1b303622aba234c4690d6d2a865508fa2979749bc1364bc38b7a16fc1d04bc183aa0174a3949d58e0603244ea4bbf8e723b9a5dec1bd14f52ed606f8012976717bc9ab8c168467165c3f8823306bd2e8e92191b703412e7e05d8b8983be48a25c2c5ad0b7a12925c1c07526d5032e06587b68db302c4233818501a652c2366c6cd0db12da605d93be96ab0ee43b54afd8dc22bf46ed80b907065162418c8310aaa168c25d4b0187a22be20f3c1e719a24d5a57ecddb1fee277257cc16320da483a560c7db25b2513437386d520292ac636a824904e12a86533826c953b1f0c4204a8f8162441a544c5730341) (q (ReplayFast.packedGroup 6 0x533a694c8e520cd09ee288827a99ff091467f4c9789b245d23b5c76b192d349e80b80210496192268dc39d24620e8a686c58f0a42058c3e185ed07aa50bc1ad835f05d234340398a5a9a1b1f0c2f6858f0a421c8caa888bb295a2172657c6fd247d31fe45d941898ef4e04623c8bb2985311614f872e9887540c7cf4c4187ae03bc54484ce8bcb17642f24c378b1e1e94aaa45239a56004c2c787c70a4530ce16494348a47057c1e9835b05ce0d7c29085ef030234ac291806f10b900260c08008985f425c45d4c2ba5261fc202ac05509960d02611c52112b2176c610cfbd2a41306609e8143236d301e3e290991f7a45ba5fed0df10163ef484c9482979f10542a444b989720edc5e74bfba6a227325e7c7a5030214842f78801179e177495590011f452fce4fe83ed155d2fae3819591257126ce38189b32a9d2f6629094751fe12f3e2f785dd0302148484f92ab00821e742c78d3f2362475c35494752132185c5e6c67b0fe12ee69ab894a971304f49cd4b01966e2fe40f78bcc93a7133c009476b86d20dec5dc44138826152229ac50f298912d605c80d108ce092c7d743b18832554437643558afa136425a418b802603620c3d50d1399002e0dc800b02e6002c0c58c0d030e311c58083c9076231141d5813304ee174c0da861913a64184530815f017a306465880c30f7e304c6198c410e0625f44b9897712f619cc47b88d70b022f3c5f583b91712101429a85310ef215343b5835509752e2603b8ddb184246fc6154b018372002c5fd817300160f5c4e9d0f90c31062e0dc818a805732c4009802a8317002c0c589d2956b0754198814100c200820c5c00b031605ca548cbd90665081e126824b0c2e00843e8820693db1ea474b418b8016062c1d78c4517d628041d4818703622ad4015885086ab1184615418b801605cc830818a84a71bdc4f6418b8372002c0da8a6102e618640c58c19078a1efc8b68cb104a62fec61b8c3284a7057c83c8a01274245b40c08bfb2a1200840368bfd179d062e00581870372311a015d3a10302057c83c9509274e2e24010400b8016301c5f9802b03160694548852904a606e45808354952321240434355971a290c1d8425383722e3445283b08017301c0c5802b17e606944248cd10b2e174c61187c702c6002c16d935706ba094c52d83550ef206e40438d6320f601d45c883af025a15f4685435582c61f1c16d835d20da002c2cb85b905b61f1c3f886810cea1d5c3ae835526960e0c1268a90985b1c0c5cc4c2390924e842e981b9010e358c45289c7171e0ebc93f897312f6418c46b88150d7201cc5c0836707f60adc87d8b8b076a348491e4c1b89da43c2607c6e10a2227746ed87650d163f7a603c1a5030e00ac60342d787060b5a129c1630f8e0b6c1ae93a10b2e1a3403681fd03fe41f43f89017004231dc19687a304a63efa603c1b9174d30163e287c127792fce015890694870f241e58b8a914b0f141e58b8e8057062c424802a83e307c45dc8373180122861e483c517e5218e472840323de004a418c3c9078a290a168cc01180e2fc460287bf0e060b4445288a11146218c84d897710620d32602cc0717e21c0c168829897a3057c2f791d518c234dc010414b8b5216dc255402ba0c2052c0af81870ba600ac0da81b91a5a45b487c915f131629345228a65075e1fd41df80c324fe34a44b9897b274241f4339906311ae04b40a089f30092318435c924d14ae2f44527807914722ff61b3852a97a315f42148c030a6245ac5298405297523f63df897c83a30b0c15e8bac805706040a5818700e645b487c8cb12a1208241df801303a22f440dc8c43180a00ac6078c3517fa04cc38188fd00ea308a015cc7f00e60ec468d8bb1056e00aa602cbd3183a2ffc1b381ef2af12f460dc8c2f188630b41d88c0483a3052c87c83bf00e60604a84916d041232c40c581870372310c57e8c7f077a4a84657802b07622f4460d81d117f900ae5d88c0f18020d9c0154caf97a630740e88bfe9887004c60b4c0b983a2f4c0f78bfe8297062c424814a93ff20b495c871b8dee27b4556414b829606c40dc86d1a0c22a7a2ffc3c90e0625f4a9292b883cf06e455c414b8296061c0d881b915722adc00f8a9a8297061c2e9852920de34f40d88a0903722a5c55c8a9f156e0f241d785e524fe1de44bd88d703ce0fec0a58c9683cf06e450481b1056e2a340a5d0ff076a07549a9833b00d2052a0e5c3af1609062e0dc81e7030e062c0e585ff063627fc29486d107da1c6a368cb370da2302c6578c429963037ca6e4a0f9962283a657c3630f7e057c1d583c9036a457c52f807301be504461883fb186f414c4be46d19a860c6a2ffc1cb1565079e0e5818b03722fe20e5c18b030e17fc0e581e70da235040dc85970a5206946b18b8d0756304c5c787c702c654bc83d807300ea149c0928b8117220d741b986672622343452d4c1387920afc60946d183ce062c0dc8cae87db057c2f7937307da05f490841e7839617fc0f386d1037241841e482bf176a06d4a838a4d0756304e7fc836322352ed637d83c9057e01cca6e80c301be2ed41d58c371772304c2c088cd11ea41cc2d09525105930de1e482bf1ff207c488d4bb58df6300416890ef1ff11b460f385ff0316061c0dc9061057e057c60e81b522be299406f8073073e) (ReplayFast.packedGroup 6 0x1e442e45d386d6174a4f6c3bf21f1174e89194148267174c099954293cf0afca6f83c92235268615f94df0df6509a4b2d2010745253e4a7925683e307c488849599016515249cc5ed1419218e32989a08faf0f843eb45fb8bbe17ea361c0b90d85184e309800a905b15fc89a41f1880207c202ac2a300a91dae4038cbe868b11ec1a2470f90124c6a16cc7c105b1071631781c48e13187ca7740878faa021a383c70d0e0e1c4c00986168db31834a9546d18c065012365c56f214912f62f584bc812b0254a22466b923e47da30cc1610aed18560af90d08c13322c4434009a2ca00222f2c7032b2225f22d0c2e122a5154640383d90c92410c1d042e9827a526a005c1b9036a002a0cfc16307ba2e8a0b9d15326e5002e0438a61010e05cc174800b010e067c61d44c58e12093423444c18bd61f44a4144b58a0e279c2a18616881313042bb43b1a4a249b4137431b88c2325a16fc3b705b627b428582df040e46f49a392570e1e16bc38486ca85d3021c30c41f18c121854431419f9402056e0af91c6825714842c889f10f9e058c89880cf88661312043c087034a06e4005819f03e22e6c0dc81a51a522e341d58847174e271c6b18849174a1fd40678b8b148604ac5c7907b00e6019c09e8b810b022334839882d25721bdc3358b9882570eac0a38ca4819f06e40d289c710922e946b180cf171e1f1c69b82e8819f06e40d28d29171a211c5d383c506c60cf46b181b50bb249fc2f2897312ea25dc478906311d2426c47b89f30d7201cc87d8245019e1c5c07082b1264a4a6a067c9c71a521de418d87bf0b2e2e64067813d030604ac2a494af00ea0b342028b9517220d2c2a8843e819f2e644e38d290ef20c6c0338245067a2e34290859701b201d45c883b103da0d1ca7482cd0602056c067805b27bd033e2d385b30b6a421c1d384051fee2bf4abb826f18b632245ca8ca70146033c23f43b1848a0ab41588afd0dee46fc5ca431b8b2e15d40ae8161274e512c7fb8549028634dc0f441f1837206d40d881f122da06e40da83b1148a0c6c20488491a5910268308a4d02be457c6948a470756262c2f785970fea17940a3877914721a3403c907d0fe201b40248a4f027a1f143e08c611a92295c6018a52876345b42cb85210bde01cc0af907917724fc40338d29030232c4a8480130042537487c8067027a454c089838f070207946aa8a02863706e40da831b108e299218dd16d1a5214840af85ef0b2e01cc83c8bb927e2057c03390790372060487a90f92a122ffc5028c1117a6302c01082b7075604f46a6915283e327f45118bf3182e01cc60a8c09178e0eac8888bf7108e30fc0a388491879051e1e08146833f021c0dc81b100162abc69c819f036206e448386d1037206c44838a97108e2ae42ec83af0fea0f2450489ff12e6418c827877913e61ae44bd88d7132e0cf40f8831b0d1a1d9487f83b1155610245568beb082b01dc553440981be457c4fd9258876306042c785210bde25642ed908d21221bb405c84b50812010408d9165288d0c6e3b5852b151907c628885130a162aac5538c031559067e4248ab6810f002c04341479a4a49fa043c1a5037206d40d88147033e07c40dc81a50b2e358c1d8807317020c6c0b18d29171a271c4a583ab1a1a2e9c20a8b8b1486160446690730af2021c1ff90fa882b1f1c36c884f0f3a30ac95543b18372069469481f1171a0eac6b1831b171e0ec45d388a50f7e304c5c58965170256d4466907324fe20bc2d080870dee2e643ce909f255617740708fcb2932050c8eb8fa3077243ea1d8c1f1063606e40d2896517020b1469485ed171a2e3c1b185210b2e0ec45c593f122290ec64b281b9034a07c44218ba50f8617b44e38d63063614842cb94c307b21f6c6bd83b1082a15dc87d935511df01d47f9441582ba058406c8021049e0ab21d8c7231732271caa886f70b2e050c1d88549172a101420a893911dd25960fd81f1a0c2259469481b9187234a40af807303e241e403385ef0a42165c0c0913921f232c4a6e9509141e4fc445080c305a20eac5808bb5140e1efc7d64b01904e0e7c0098bf9160230c40108703027a4e6c1c08e9c940f22846588bb507f6281c5fa4c39837206d45268a5f148e0eac609916d148925960af81b9036a43d450291c714c9067e61c8b9b13fa288c5f98c17182a30241d590f5187e304c89c8bf6828f06e40d88907155e418455981b903622a7c0a38ab912ca067c54d4965920e06e40d883ab182634f454b419f828e241c25c884e828f06c40dc8a9f0b1e148448385ef1412051c3b58a8d22722a5c9f881ef07820f6c7484147836206e454f858f132e28244838ab3033e2a5c15f83c1028e32d41ed8ed2828f06c40dc89071412265c2c7819f152e0afc3e187a5252a210c3f89035156e197c553814715561afc277874f12864e0484988f50dee1c648df8aac828f06e40d88997120e2824aad814707b62f9a0cfc0dd07c6067c2d789649a9b0e0473f4d4b82da07f41ae4d49a02e308a6a3c3b9048a32da1ffc58f0bba1e743e387f103f24aac1ff909f13b60ee45aa8fa320e219ec7cb4d4387761ffc3b44d298b2e1e940a295872b520fc461542e987a2058c1ad82e700ce0364174425184a2346a174c35f06b6080c1748d289a831adca6885ab2112423a69bc58f0f42)))) (q (q (ReplayFast.packedGroup 6 0x1eec8f990bd264d09465c58b8f170207bc740931f263a24bc6168ef283cf00ac5c0800b171e0dac095882707ca2e2c52187bb03662e34099928f1a0634040f38b9a84032304095c1a502560eac1d781b5005606cc5d38a33174a2e3482690b300e6002c5d383af174a0eac5c68b87108a2e845cd857f171e341c1d4808717020b14993866512ba252410087db2242091492f85ff154108065c0800b0afe2e9c1d78ba5108a2e845c7932712ba224433282c506d62e2c0f7822c8257069409541f98dbe351c0c6412b836609441dd81b50056002c04389c7174e28cc3fd812b28a245345d08b810cca0df40fc8b9b21922e341008b8683f345345c0837d0ff651445d08665058a506438f8414825715440d98163219600ac5c58b8100160df40d98087171a21145d0866521922e6c0b185910f9e17b42908a5b13e2177433283d5285e0d8432a81f900ce04ac3948fc513563adc7b6828d1d3509460d283bb036a00ac0d98ba714660a1412882d1138e2f045c342d180562e0400581b3077609445d381b514660a145c7836b138e021c1ec87db108a0b4433285d28bff271c35c8f990e9e2e5427784dd17224e1c5cc45d3876e4e8479f86950d3641043198063067605043774251877600ac5d381b514660a145c6800b171e0dac3de87fb138e06cc1ec87db02662e6c2c885dd04a2568c8478041170e570412283b900ea506a128c7a70f2a207c1288616882b16442ee81f91db10a160158b8b082a0afc1424415882a154603981b2882b00ac5c78b8b17020f04005836b07f6233446888bd123e2fa414243bb882a0eec0d281b3005642cc5d343bb834a00ac5d383bb082a021c9cb800b00562e3c1b587bd0aea002c0158ba50bb206cc04383f121a204b45cd898f23350eee20a83bb0aa242cc0d94551836a15440d2802b036628cc2e98b8a8aa306940158b8f171606cc01581b5146632940d9802b00160dac1e083fb11a214ae48f91b5098d10560da83bb034a002c04388070a56436420a802b0366271c5c68a33171e1ef40999397173615842ba87c902f63e4c2a88185129514ae0d2852b005606cc5198b8b0ba600ac87d800b00562e345d2878106ee271c3e785ed0366021ca18942f0bfe1ec476f45ff82c614842c882e90aee23bca37452b805606cc00581a5171a28cc5d28b8b171e14ac2e9c2b7194914ae1e087810ba61624263c07517210eee015934085a32e9c142c8451741079e2c893f0805706e401541cb8bbe1b748fd948929224704412418d87721b7c7d1402b836645b401541898fee2472015c28503664184015411f8026037c45589e48057079c0da815f03024e8401589a517aa29141da907929ba54240c48021274e2eb498e814103be3552015c1e7274206040af811f20f232c4a8480130056062603680208057537406188a1036a002c015872b15ae17fc0e588cd0a5500ae08f81e7104e021c1da88c10056214208fc1e7274206d40af800b147a262c526836b023e457c036807921a231845278c1f1446295c309921d14c6198c1dd8a5e823f002c0da8a4d06d6079c51e83b51312261c9d088a105de1eec0af81d1147207bc8af80c3263a447c1d7818d0312298c8268a230afe466c3bd8783023e537c1688a5e823f07bc3dd897512ee247c84d88a3221a047c14c8661116e1bfc30042d1947a298c36f87311312262c4c387bb02be552c4be86ff0e02295c4908c61126a05043608ddc83cf41840da800b0f76057c20a81e7134a2fc4522813320f256620f3c1b503ce0b440398a3c85a3079c0da88c1001610543dd815f010e1c6c15f82d102663e548af807301860ee44008181104e057c2f78a5f14461b7c29085910bba170c2638fa308be15dc3ca927910c61d9426b84bd14ae1c0c8bd897c8e3706d446081e70016105438d83ab05a301cc52341e7836a230400584150f76057c39583b922be030c16881e7056e27d45d889c9129604cc5e342d191820ee400584151142238c1d58a4719620b422ffc8f520e617fc8b18c351962298a4cbc13b05ba454a1ddc3bb27420754910824b156a0e3c87c4285850a45b40d948e3a8663b42142c28503651f868eb8274850b06d40dc815f21ea457c8308bef140a299406b80d1050a4e841da93a70042050403681df17a64c746aa4285837243d40da8a6502be457c83080d7140a0a1238dc3b91da107e60fc8694882b0ddc1b58c00850b002c60e836b240e057c83c8c11026630fc2c8806721b6416a0e8c1d1148a079e15e82b7147106ce87f808703ce06cc398882710a106ce00581e7010e06e45048907156641844cb913903022a548958a9711c620041dc86df0e3625d448f909b0366438414291e50ef210540ea922104ea02d45f3838f26a5105654b8a9f151a07bc15b88bf1cfa055498e819a8367002c89587bb15360eac0998ed103660adc2ee8a8d1f461de43f0858908291c6e3dd954b12fa1c6a471c1e71183209c043884c83cf238c00581e714020ee40dc8a09120e418449290b522562a7c89c83db07d217e437b81550f7a2a5c92482cd04720afc1e080c306960a5c45188c09403238c398808710a5238e0dc8a09120e2acc89c89971572060483083db17ce201c4928f450eae01a401a899f1519090e47182428a570df429549ff86fa0adc88d916293fb4c9c7e695b493e7) (ReplayFast.packedGroup 6 0x26c51087f109b619cc48b87c10f8a287c36684a694ab2824414caa707522a8403a90f9196245b483083bf0026305c30a800b0fea172c414858314aa1a4c2708b6121862d6a52ac00b14aa2ce2295c00b0a5628a25c3c00b15992e062d790dc96ff002c5bf4b7b954e213a50bca1701de28825b1c3b5160d2cf60de8a84955b002c0d78ad4954f002c5568aa7160b0ed40058b01835e2af2565c00b037a29fa550c00b037a2a82562c1bd15011e4e3e18c470f2631da55cd1f1127d1f661ea87d8956f14842c78a5a956b1e942c7897095670af45124aaf80162ab61da8afe86df0dbc8da866912ba22441164aab876a2c12553c1bd001643d4550c3b514d92a7e5b881af15a12a6e8308d62952f16345e74a9580ee2d12544c0df1512328a209c58d08252a4e3019224951b0adc5764a7b94f629c41b18a728a5f17542974a7b86d20dd458f452f880e15f43c491250a5d29960058b7a94c7002c5b14a6180162dda52fc00b15a5295e3338a6a94ab002c59e90c31665293e09d939a81b30364a374a4d80162b2a508c00b1421291e0058ac4948b002c50e49598fb60f64a618cff0f9233cc4ac8cf30c2e0764a254a4380160f2c1e28ac2947b002c16282c9142528e61ec8648941f0bac1d343598fea1eec1ac90b6941b17548324a078ba2342a502c3cb157d20a600588291619280e58c8b7d0e062d82414c00b169a2d245a588291685280612d8fd493ff180452f49fd809a4f7a09fc13f200527d603a890693cb044ca8849d380162dc2368c5ed072d100e9c189068803100420189d2883f115401b8697083e4ab436849df89ea24824e8c68d0d1601fa395c72b199d27263468236938f002c51246ff8cae0a7c82346c98dfe33aa362c035276d17d636285f50d9103e620780f8938b002c50b49c380162c5a4adc00b144d0a3e025895a84fb09f414749ab806a4f2a4d2c21d04363cfa4cdc5af2b19264e7fb87ab2351263e2c785931fbd262e2d68ffe931316b48ca49878336241a4b2c64b1f8924d60af81a2925f002c574492180162dba477c00b162923ae357872691c70c347bb48b588c64b1a455c5ef036d085e45588b51e7e085c73148c1916e391417a8dd0916f0bcc1858df0916b4a1445542898a420a22455ce9b1c36089474748a5837a2a0a36ed38d162d105620a86dc9143512415e82b71425218e2f79566903f45940d148138ca61cba13ec27d1b5e09e46d5427d84fa22d23d1c2370cae53fa3c5c6b30cae31123bdc035268902b655f80c5142d02a601d80430955000e054800301591cae0038c508e3701fc04185972459001644980048dff264c13f827d1b8d1bbe21c842081e303f407846dd944e0af458b46958bea4aea2e9c4590ba517ce3a1810705063fbc165878b0be507d613c81f48cc3224c5db444d889a3f8a2e9c7590ba5184e0188119265118064cd8a548bff00a4086847523ba02b22ecc02908f60d147eb80ac8ba7192c11a90d28aa318dc8cc435986b2204a28bc4390a2d14ae8618a22898f130c8e2431f98660c7c52f40c7818e29ea260c7a3127512d601893d8810b164c0424415857e0b2450b43af875e1be437d8b10818f2a04542882d1505031606280c716210eee5678ad10cc62b121d7cb79163a1bf45b243ab945a1bec50b436196e651045a943038292538c9f342df8a7e1aa2168d31714b50a363e889d0850b049493d425186060c3c1a54241817251aa00cc19100310256290809484030e141c5835a83cf3ef44b241b992ea426c45f41b5a312035c04041b3824249820d8c2bb29e50696475920a83131c0c26f80c9272104460618110801706c400541338fa20902043c7bd02ae021a095c1d919ed021e1e0834a801706e4005402b8f7a0dac3f1400b834a079c0c4802b138e002c09581b317020df40da808702662e6c3098ba520fe358a099c087036a2a4c0d94087801600ac5c0837d031204ac3dd8827010e2e340998b9b04a223020dac02b1702062409588270366021c4528b8f040206d41d78ba5170e358c42893a10dbe539c05789c7218d06d60058189005606cc14281b5146641345cd857f13fa2e844e38b87076e4e8412286df1a4209c2142c00b005604ac0d98ba524fe358c2958974840300ac5c7812b00162e041be81890f76209c0438b8d02662e6c1008ba504a317745c381f910a108061d5800b0bb21e0483241e783ce06ca0c4c1b30312079e01581fa831300ac0958a4317162e040f38ba500160df40d981890f7608045c6904d173615fc12893fd174109465d2904d173615fc1be87bb1ac609444ba891f0fc619a42634251970e2e949d0880102c62e2c4e387bb104e25f45cc806705bd0806015812b14862e2c0f38ba500160df40d9818902c6271c3dd83ab026616044f38b9b119a23445d085210b22276c839891f12fa277c5cc8b91098212d20f3c00b075e27fa0c4c12b104e00ac1f2818904020edc1f74189825600ac5c781e70402002c1b587bb171a0eac0998b9b170e17744008b8f17162e346098ba1101a0dac41383e51486271c4e289c307721b7c0c686d71ede3b843bc8795057a346c519824d0c2e19e47b6818912ea247c8f2858900ee2e420c4d06b0312552a0f3c02b025606cc10081e7209a002c5218b8b171e2e045cd857f050a2e8415b882707ca06d41288a32850b)) (q (ReplayFast.packedGroup 6 0xfd476d49a3aa3e093a4b1c58324e909c6138824e91bb1e7c5aa439d84b2098c1ce47e184c2452a139c273049d1f4623286a9094517f63dd90c4896f13b489f424f801612dc536824f265d17a65b182db053e0d5a127c24f0bfa418457a83c1206512de99e89ed049f2bfc12784b7037a17a453644b78bfa06f40d78a6d19622af2127c1bd049e2c1c53690f51601093e2fe89a3104e093c0d78abd037a29b425b8c1726ce2c0a127c7e115e2093c3df8af50bfa06bca7b8abc849f17f40de8a6d0fa2160c12747d1904e183c3e885fc8fc31f8457a8b010bfa258c3dd8b0307da23724b1c5fd12c6183c0de858514da0fb45814963904e12dc2fe47e195e6209c2fe81bd14da06bc55e84b7028e01cc56b47d1896e2c02307c5cb277517f62fe8afe8bd32bec27484e1142a093e03a8af68013093c0044107820e2f322d9c44708a615da067c3d5019d155e0058b528a87002c5a740cf8f9e17b406793ed02c64f242a19365012a21143fd8c1f0bba1484a6d89db202e4dec8a840cf8b22307c29089f1019e14842c889f1012a10dc2f687cf12c50ba62ee9408840f02c423382d2812b02540b18591209a17742908207209207fc328811d0aae0ba21a7c00b15b10ba61dc8ad6840f02540b181eb8fa204be1af838106b902560b185910a4202540f5820705d2485c09742e982c614842c882070bda321c56b812f0cfa19e442842078fa2080c0ff82d115ad02562ee87e11f461f843e8860f0c1a180c60f8163209a02541ae81ff196e0ba41034095812a16cc307860b0c06307c2f4834f003a3fb22f4c7d102c60d7c04a87e10bde41341c781fb196d025660f85210b22058c3e88577086a1f84307809504ea09b404982e900410256290859102c61f442bb84350c1e41342ee811d00e630ac2f4813d1ffa200404a45e982c614842c887d10aee10d4a1b860f183e17742f482e91ff930ae2c881630a4241243e8835d02661f841c7827097472e8c77e8f050e6a3c1a5d1cba30e7e1ce47854ba397463bfa5e6cf850e7a1d0c7c741078e761d147c540ff979a03fc0838d90979b37040868d508fc31ba436f87d1183e058c2c885dd0a421f84130881d204e2f34a0d47e1903a1ba436f87d102c616442ee85210a8e409c3f08bcda86e2f34aba4c1f8bba4a6205bc5210bb602dca2b4c1d8a22316260ace991dbe085410e8e5f29f63d8a608c1850496254229ac0b90bb614d2405c5db204d0aee15d8c9883174c4c4cf40c981c2062a062cdef10160c1c1788dcc815b02b406280c9159130360058b2c9817002c50f411d8b220472604d26d24a209d2603c00b14e5300e8fb908c9803002c5144bff85e23b1a5fec60d29fd0f7e9158c0d07be30ea5fdc2370db253fa5fcc60d0cfa1f14a944bf78e7e3b9a5e3cbc3178e0e725facfbd202e00841d082eb03cd2fce3c4957a973f0cec092833294b7164c5cf42dd82760b7419843cd999a332c52d40eb879a1bec075411d935604723bfc7bb0efe51c48b14bf18b9248221b7c36514450ae60f782b906dd2e5e27a8b968b172fc457345878b0e162c5b84bf196ea2dcc59a8b1506da29f25f7c5bf0b5e129413384a297d32b0c0f78abe97ab049c17647e180821f825e9cb150df62dba52ec49114b9230e01d81e88413082c104860d002e0bb21e7c159079e4274834436d86da0f344619160837305640dc9068803b007400a800f27992f3e27384ff14411e2e3ad878b258e4bc25e5c2ed1bed2ade3e38ab706bd01663f486510422015c02c82888f331e649c04bc7894641dc2524535881e423429a850f0f2234c25e0c27504e2078482241f3802e07ca5cbc4ff172d2ee62ef94869247024449141b18db20832075c1b11ff103960af85ef21c61f1c1e982e901d603941af802100da2ada5dac45d0ae2450a5b4c09116d1047e0af907929ee265c08f90c69763057c9b7859707c206725d3c7e922512e965e58274937342ac27c866725190fb60af90790bde26e49ab83ec97471ccc7804ba18bde4c7418c93f0973f1f148a0429b8a420a6a5cdcc432b292e5606e83d70565061e28581870ae605945fd418781be41e40c34b8f89f2198c82a47e19fc61f82295c0910ea6507447242c1858214aa5c6c57d284926861e489a08803100492c4a7b801629ea45bc0fd1411202e18288b6898b202c2624b8b81224fd229ac5930a691dee117877a896b044c25a41eba09a07aa5bdc09121c12d8e04890808ffb02447f3433981220ce219ac09106690cee048833a86670244199433181220cc21dec0910779154624f855085b31ff416c4b058122399a557c0911f612aaea308d0e954f17ac5fe4aa18ace301a548c6051a81106e301841a8c37002c30d4a5581222a424dcc1631771257e293895e913700cc44d46d98f8a1b620a3c3ad028d25be0488b9e88f309fc23c48298e1e205c3f843b781de004c8db41b1a1da06c2048c3b7012114ae064944e8123024455544a782be4c64699419d82be06721dac00b13710cb60058b348123024455741b58dc2090428881b48137002c56a4091960a2a9c048800b16c502465bd882914aa024483083a9037e45b430a88310a55024683785972742057c1da800b0fea172c0df90f922be34a483e898314360efc511812d02820cb404880490f7e49fc2bd802118c227444b7897312f2) (q (ReplayFast.packedGroup 6 0x4c5e040e78026039a0b9c01302e5039600980e49887004c7fe4bb980262ee261fc01324e530f600995369573004c55c44a78026129a414c01310510676009819c92b3004c4ac40d980260362431c01310c5207e009881e83cf004c0f34c218026308261dc0131a85067e009819e82b7004c0ad441b8026106a5e8c01317a130660098c189557004c5554c058026301261cc01319e530de0098c369543004c5504c238026308a553c013154d2a3e0098a8e8d9b004c3664ac180262b0261ac0132131292e0098a4a9867004c9de4c318026493a616c013237930ae00995509853004ca144c278026459260bc013182d1b2e00986ca984b004ca914c1f8026543a5f3c013294d2f66009940c9653004c8534b0780263fb2580c01327e52b6600993a692a7004c4a948178026205a544c01326e527c6009918c9387004c80b494b80262f9a49fc0131f711c66009871891c7004c4a547ff80261ffa46fc0132105225e00990c690b7004c82b480980264392401c01321751ff600988028ecf004c7de46f3802624fa374c0131f7d185e0098f968a7b004c30b40218026008229dc0130a22176c2909478877b002c53b43878c6229b2181c149029a0104ad142758dd2093a139c275049d027e17789331bee049404f81488497092c4718e6084970c141848e72813f24cc1778df71f26049404f827302c2057c2b180130042184430381512b46202c3798d63049651ca16fc00b158d09ce0b08013126637dc092802104e6024c1364273802624cc6fb8125004209cc121c24b049d05be21c8696813f004c17789331bee04940b080211f2620240b78243204a004c2b785690b861b2c04f8272848724cc1778df702be3e4c404816f0ade15a480091d700ea358a0b7c0130722405c0b0830280b333bc00982430c6a05bc02c83bd04ca1e4416f86a7255e426430b85cd0c96195c42792fb133e08dc4038c470a7624bc1a7838b057e21b216fc24302de01641de82650a7a0e04436884f070a0e1c3c88635077a099404885ed0f86311ca1787eb031614ec5838e1329fe0b7a29dc521200214ec9f1453d909e1f0c8e5424382de01641de82651bb233bca57858f0a9218dc121416f909e1ff487a87fd109e1d9c04888070a7a0e040b78cef0f861fc44208d630c9618b45c1453d8ffa213c3b38059077a09940488dcf0c6a52e430680130122373c3d883bd20fa05740b08d6300ce2e0c29e8d268ffb241c0098767109e0ef412f809107b61dac0b78cef0f861fc4849862d0c961a9c917861714120f6c89c8a890ee91d9e4278563137a1bc685a89068c932b9c30cc1bd14d505be31a948c80b302440b7814d137a016442787c319dd0166009809102de226402c83bd04ca097c42788530fe218d4a46876b0a7a192401990168a7b02441ea83d917f6062c97e416f82de17b4427416f99de01640b7851d8f86213a0b7c0130b1e14841de825f0fe21e4429f884f0a7a201c679816f070a0f6c2e184670a42024430c851d027a241a30cc143120d05be04888070a42210432b86550aee048430c8f930ed619240c2851d001a050c0b74619998227c4483435786ae07fc378453d8bda4ecc1c28bd88317084c0c5451d8026052401084350c31102e08692c480b3213c677801300b2192c048862d0d4e185c9578fbd25be331c3f590970716049480086ed2a590ff61b9836315b9016602c87eb10a50d0e0d78a4c80b3016442788090f92425c1c0884080b3004c1de826504be024460f8f9300b233cc3fe8867109e17b43b588530fde468c90b42df925e002c15f8ad880b318b402c8243909e48bc10dc7c310a5016631686eb0d3e024460f8f93077a099412f8269070a213c2f683d905be17dc43386a90bc214f41fe805916520bcc18682211d5a3ca479b81c1011609fc12140598a520d0c7268e231abe3924727827f0c4e00a411e89c3112e1cf442d88df10a60164725840b1c2e10e410d92db0a3a045c6d2434385ee35b47178e7901162edc44b885b10a601641a18e2087fb17dc5808e251cbe358472a8e431cba022c3b383fd0c4e2edc44e959710a6016470c4b018bee2d3c612830116023c6c789808b176e225c440885300b2070410a8e8a984b17dc0488eb51ed23d540458bb7112e22044298059182a0702433c8671922344c1808ce490cf30944338ca8984b0bcc1868cf885bf024458282df2971307ea17884e96ab165c3f843df81220f7a5a9d24320c20bb43b54b4f9652365c1808d8296530bcc1868d8a92d733544b58c6c960f176c2e687af0a952c0e5808eb505e63ab2580c30d06023a9a57fc00b1689294e29f85e094a334241858c7a93ff326c64e85c28c03392c73982f71cad13a6528860113fe137c2748c2893ff27fc528d39514a2139c2758a5294a34e5452884ff18491806618860109ea309a36fc6df049d2bee2e5858506b125464a883b98772093a57bc2bf0792446c2bc48c1a442093a062c0c5118128361d68a0c84db09b41274af596aa093a579c60324d12bc60058b2895af3ecc5484abd837a29c2536c5ad2495285600991f093db267c4d587f093af002c58441dd801607724cac995161126360058b2691ff23fc4eb49838792458a009c00b00264ea21dac3c926fd004e1da8013001606fc0de8983196226324edc9db07ee0fe47a049db9dd2) (ReplayFast.packedGroup 6 0x71c005809111f60ee458f8b2b13e230340de83c524fe29c44bb815f037e228c8af916d1432030c06f89d700e62c9456d89950e060adc14c49f1801602444d3c3db21f22af247dd061038f02440e343b380160eca3a5cb11057e2d7a392cf0d1e061cfc78446f9878a27c2103c431187104c6311902a822b06041eb92328163081c0da884f0162010c550803b1a7600442ef8a8902620ea40488821001612b425584d708be29fc60786f916ea2d745a2811514fa2c9c2148375096623ec46b83fb078a418419646f980161c9467986f919ed1c969a78bbc8df3002c48788f526f21be459e41318016296c0da884f0162010c01d8d3b1542081c53f872500222a246078c37026206f452b8a7483b72c843338ada8263010c01d8d3b036a29fc03981db177a1b0c4d3934f122219cc48788f50bbe1d2c35c84ab1312117c4128779242a318453a8131164131869bc8cf2986f06d40588a7f14b6081c5a2866718c1296e0da884f0162010c01d8d3b1542081c53f87250d86004461b8a5a98c3075c5734c37836a29fc607c03b057e0b1413a81d7194a0d3a52dc84f14fe34ec3a681151512269e59e86f919e51c96361894311ea41cc3928b7516ba2d142149501134e030c4f8d0e306591c964a68917128623d49a78b6d16b62d0c37c90ab0b364de2361c6c316ba138c5a246c389f2139c5a04207836a213c05880430d8504565ba86f916b902c60da884f0162214428785df036a17bc13a86c3197e0954103863f14fe16dc2328c27186a296c7e38725020d02c64f881b50bbe214413a80b9016212ac256898908ce0ee441293cb1862045c9c140b18bbe02443cf8825223229b44c4811501622f36613819a9747002c196836914f92dee2ad852518c12a86955885093e306d42f78fdf0a42176c42789f108ce05fc2e1881b1542081a4f8c1b51fbe214442789f11542263c3ce85db04ea02e45d1898b16f63fda5d1c01703aa01cc9304aa18a42120c9ba49f19fbe06d442788510f3a52bc4c785db0a4218fc2f78c37004207a40be812505b2090463041079746041c3a08bcc8483182c23289f0836b06d41204a0f986a0a22386c7650d1a2132358c6330ec906d637081b484f7309c85a41b5836a176c65a8fdf00ee034406b8cb5008600840da85db1fbe18fc05c85df0b5a3fdc0488cef04e209ec42683db12451abe359872e84f7450c60786b3186906d62f786af0d62149c0be81650dc209ec65a85bd1fee18fc0488923274216841ed81b5065e20942d98aa110991ac606b80d1006a0082357c6e10a221abc11a87648d5f1bdc06880d703ae0084357870d248609ec22f86b101be030c1df807300ee002c5078cf9967a2dd2507ca0f16e22d145ae87bb29a9283e6798a0f19ef06f453a4cf3837a29e2507d2b715891abe13d85bf03b2075c2de85110d5e14f406e80df0e5e034406b8021107a2fd412b8a0e8d631b8406f80dd01a214443468765108e1abc39786550f8a09ec2db8cb503ae263c43146af81a2035c35886af151d33be19788e722a52a3e2f7923b00422a3c02184a499d7187421d8645291514ee16f81af0aad02de2ed92a70a16118c92392a90bd61d9c29d80b7287d29fe490839d801606f43e08a7e849f0e7412748dd91ba093a608cc11049d0ba6174824e84ab09541274c099812093a622cc45049d307660e824e8a6b14d41274ce5a98e093a5facbf5049d04ae095824e97df2fbc1274ccda46a093a621cc43049d2da65b4824e84f709ec1274ba5974a093a52eca5d049d007600e824e987b30f412741b5836a093a295c52b049d25664ac824e81b3036412744c5898a093a120c241049d079e0f3824e831b063412741f983f2093a5c5cb8b049d331e67f824e9983512c12743b18762093a61dcc3b049d0ffe1ff824e95572aac1274c05980a093a61ccc39049d303e607824e97bf2f7c1274cb99972093a65bccb7049d2906520824e95632ac4127496f92de093a560cac1049d2bf657e824e997f51a412746c38d86093a619cc33049d32d66ed824e995346cc1274c25984a093a652d4e7049d328e9e3824e93bb27741274c9ba47a093a64cd25d049d325e983824e8b4b16941274c91a836093a580cb01049d2b6656c824e991748a41274c7b9f4e093a30bc617049d1b5636a824e8da71b4c127426584ca093a133c267049d075e0eb824e83bf077c127426984d2093a131c263049d096612c824e84bb0974127426184c2093a05dc0bb049d097e12f824e84b7096c127425784ae093a124c249049d0936126824e848f091c12740b38166093a0eac1d5049d1b3e367824e8dc31b84127426f84de093a373c6e7049d1b96372824e83b3076412746db8db6093a0f1c1e3049d07860f0824e84d709ac1274245848a093a057c0af049d02d605a824e8ed31da412740b98172093a5e0cbc1049d2de61e29240966f0f447af47c1924206bc58b4697a5660bb4303860d0f821a5c5aa4b1780162c5c5bc90f5159d2c5e413800b159e057c5b78a2710a201cc2cb83ed125e2cdc1b3916d162e1b745d0911498ef476c0104b6f801606fc5b74c61902e316e61a87f096072c0c7118e2f05ee3892002c88900090a06140928698b31acc29e4c5192a60d7a009c2db066900260098008816f004c05b4c458026480229ac0130a692fd60098bf49783)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc76c4005838e001474682f31d29001634a818b051a1b6c370873104be071c10a8005021a000c35d8279059622b4454888111260fc235dceab0602234a001c10d08ea0704442800b10d6000a002c21503160a34370825f04d2071c6c48d77060236847db8d99242621f400287531b3d1a56146826909a21a543b08d9a8d2b0a3435c869527463bf234ac28d04be1aec10a86948d770a343b08ea08d2b1cc43b087531d7a4b3c7c345ff887617fa0c5c28d0d76211c0c545ff8c3a17fa32cc99f262605ac168418b8cb2024414686df0e1252e43b786bb0d2a1b84119825f04ca06041d383d30ef2071c048875d0fda002c5fd818b0ee72bb45708aef141a2b72384c6bb0d2a454c2f78659160a0a341198265038e1e442c78c330e12057c54490491392002c450886c8e131aec14686590d2a1c24423877900160a3437086df0652071c67c8773166a28345b9477399f2071c45281bd141a29ca384c16b07a654ca35dc695051a1b7c12f876b10991a561468761120e1964582828d04d2024434a949b1ac6058c37086df023601d483d805b00ce30b48e987af0f6210dc3b685912a2a169c2bb469583f60a34119826526264bf43ae899e8cb309946e781c6897f06f425f8aa309c22aa225fc4ed09b62a921f8c69525850c5e3b687ae842322d410842878bd612fa119c28704650c2e7ad82f31e5908fe24a8fe484670a3404883f1047e1d8436f86db1fd230143b888e5186652341198265038e0e0465188fb0cb63e4c17681270512294464e423f87e20a341198265038e02443b08753061608fc7c9838111f508fe12f828d0ea632b40e3826504661d84185803301220fc4092802109a21b6c36786df0ee61aec11f8b5510990c2e1858dd51ce60c3c72b430b861638241868dfc86170c2c18b8f5c89a31d7414643f1851a1d841f8423d8a6608f43528d6a87e30fc4268826904ca08cc0dc828d0dbe294c36d86cf0122071c01989071ac6036408d801b030604f407094b908de18343b789ff165233c41798d0889a309941198df5038d0fc6146875d038e0994119828d04ee097c13484d10e620fc46b38e291c72022c08491fd0ea639c2268c2650466086414684d10db61b7c32c8c330ece470c4264659851a134436f81b90cb221345aa890689a31b6c36790971006311a1f8c70909a20fc478147099b3a0c046c344d1804e042416588ad11023e4438484d091a73aec90f8ebe9043163c2cb814c8e93045c10c44d18c523e220dcd13701ba06e21f8c3011d8d09562dc94b7074d08ce41084d10aae1d2426880c904660fc426b86e1124213f427588d304aa52245c848d3801634bc5ae474989a2002c1198a2489a306fc4108233181613440058233179e08cc370895a89a30fc426b874901de13444e784d28e932084064823307e2234c3a49489172e28c2469c821019208cc37081bf14612086064823307e2135c41088d309ea25047d28a109283234c26d84f5001608cc51048d3801608cc51288210192002c27b84df12422d7488b8acc9043002c119882111a613c45a248d38466271c410c4f509da2912119c0c904660fc412f8b95170d08ce146825f07e22e5426b82690466136c9e7881180161d660648ac884671b8411946bb9006530a26ed42f12b10fc635d84dd07e21c5c26b826914fe13fc27c93cf148a1d640648a108eb32f5c60547498e9213fc27d8b928e9328bc27c8a348d7713741f884d70aae118c0648c41170d13761f8871709ae137449084f704d2002c9e78a2489bb0fc438b84f314fd0fc614383610ea629fa1e7c6df14fd0d861b083cd89e6139c2a143618aae002c26e8b5c850f1b8413a805884ab0a1c2758254868f002c361428d9042016602c81c6850f03245cc4255819228ca119c0c905bd06e68b68a088193002c0d780c913e22dc2064c1af28ba03240b1800b038e165c3e3812f03722b9c1b982550bda201c1ea88472b16248416280cb12e208cc63f8c6719961aea12ac00b035e06e4064945d03222dd41e58d630016071c573837302c61f1c09782d70122095447783d1051a2cdc371958b1d5e0b9c1dc8ad9109e36343988c331e9633044a08ff71e8d09560e3800b15ce0dcc2cb8277056e0f320dcc1af28ba002c0d580731449032e3e3816307aa50bc1af8657262a0f54a178c2b15f1032606481af065903260d780cb038e0d8c0ac83c300160ea45ba83b916e606a483483cf082e007c53e897512f60b3497f8b7116ce426c46b94e907f60954490807315ce06e447781ed00e6165c048805b00ce270c143939b07e2032406c89ed0eb2275a143c13d019203643ad89d684ab002c1628286845704f401040cb8196510ca2e40cb801606bca2e92ff13e22dc41dc8b730f86201c0e3836307860ea45a288470f82095410d94c3070a23bc15f9517119a233c46888bd11ea19cc44780cb16ba01cc573866703de08ac1a382ff060255ec4088b6705360d8212ac8470f82002c37b8255050f01cc573425580162d140e383a9058a56d433388cf11a619cc4a48c6b0e9a1d242ab84d70d861ae423180b904aa0a1c25685c516ce10143c48e6c93e306bc005841707722dca10dc21b2395275e15883830569265631d94cd29c216ca4c6c60317f1071e04881c7131923ee12f948f1865071e0e3819111f5071e0d781c691f7) (ReplayFast.packedGroup 6 0x252c3a980b503be09ca119c00b082e29a42e5858506b22a141ed83ee841b002c20b8a690b9616143de836b038e0d64a298a8509c20f6c53a806b129508263e38b548407002c1bb837515010806318841e83ef0fe42fb41d183a20c341798cfa83a332ac17b8c8e819734541808c92810307dc4fc40038122022c2cb816313561f1c097907b010200cc1ad92ef07a2000a040c38d07020b9c3b887c702c6080409782d70116032c2cb809120f626aca97804d006614fc19387a100420744104820301010826026877101160004106853d25c204ca0e8c5c3209211b429e418ba5665414aa641338772213a014c02902663b6c76582f51bd104ce099817905ea37ac3998de682f33b643998edc82673b343998ec8805300a439b87411c1a3cc417a8f6080530d4c01482f51c161cec70840299e5e1cec79a400180520004045c1fb120d02060b1835f0266000e16892fc800308cc0008091000600a4268826520c2490c5fe82ec8053000c2688001051a1b6c36786df0466099404880290102002c045820921f2162c4cf861881174184040c28d0d9e1b6c001802904664bf40e3800b01920dcc55f809b056e0f247694029900650f2006c591204e41c4847400588720202001c38100030a343ae800d04660a3436f8005012200a4423800123a6000a000c26904ca097c146800103a20034014884702f2209c39881c71606425c0458643186505e60bc8e588117062c13f86a50e0a24f444a8bb70116357c17b8d6c8317393417b8e7880531d4c146400d851a00343a98028801b09a4132825f04660a3436f8001000a0744165818b0db61b3c0488213001a00cc02693130c5221349658970801b084c04892f9261e4cec29280571496270400682d0805300040c5828d0dc21b7c12f826504d2071c11e8d5b160638b47db8e2700521d843ae884d1c5238ac3ea8475052508f61328269000208f46b5818b051a1b8472681c71cba0bdc73c8fb703a21cc412f87610eba39c473a800b04f108f60e8800103160a3437086df0e62099413481c704fe0c2c6b08d5f0eba213417b8d690faa35b43228fb71aca18743368929112608f2185c1d1051a1cc496742cb8e6217b42f58c4b262e32247e78ca708161d8464e42798bfe043471392c51cd50746000818b051a1b84398826504d2071c6ae87610eba1d4c71c8e3b1c7e38cc2fb8fb71c6e00a423a8ceb06f20a4a002c00500020a34398825f04ca09a42688e3b1c3e35a47158279021214cc44988a9133e0b2a002c1d1000a0a346028e1d1a2107ae3fe884083a3001432f8001051a097c1328269012208dc0bc81d102c6272a0e8c28d06ba07ac3e58c32800b197c000828d04be099413481c7000a08dc0bc800b07f905e636f8e251c6635843a9884d011639744138478800b02440c5865f02f22084002417984ca267c3bc828d0dc21b7c13281c7108e08dc0058772800b0a3432f86db0d9e316a000c001000a187c12f826504d2071c2fb8b4f1606088c01392c301162214435817901fa029600580a482f30004002818b051a1b7c048830b02f2190c6199097109905e60c58265000a197c0e88033046e0244134828d0002071c2fb8b4f0c3e088c961830b110e2434398866f087246940bb817904ca071c433828d0dbe15b44269049212e30ca0e8c09104d20994119828d0316001400081c70bee2d3c12f8b030116187c11192c310fa224c5db830b110e243437086df0e6207443b08753109a425c61986430cde0c5c7c68f2d05ee3d6a18bc10d09da28da185c65f180a1fc45aa91430b1e44f2000c0050cbe062c14686e10e62097c13481c71f6e0d2400087610ea60fc43ea87ed0616198407e865b0ce20c5c0ce8d628cb70a343708fb704664c5432f865b08ba440218bc1c704d2097c146873103161b847db83490ea60fc400287610faa0c2c33080fd0fda211c0008b050cbe08cc3388177062e07fc82485ef07c90c5e1328091051a0c5c11994ff224e358a338c26500660a343708fb70122469422e842d0d29198633082f31ea6363c75892c51da919867628f271b0a4b14754430b8c3e0704443890d0ce219b421d864506150fc614687530002024436f823323a62134001d42f29f900061a4828d03161b847db80050c3e1cc412f826900020fc43ea866d0cc2402432387610ea63a8c6b980031d3d0fc613280050cbe08dc14686df0692097c426876b25f907d6a17884c8003187c494892b111221fc0e092c31f220fc46b88d750002191c0fa469598661e440a646618e6219b433886450c8e3a24741875508763a121f8c1c1258635fa1a4c091051a062c002865f046609944cf82130cbe1982002c18b051a08cc1328091000a13441f882130692198698b804d0c531b847db86db0d9e1b7c01993150c1a474c32d94b92596283c956876108b90d260e3866106920c0478b43f189a2071c1f886610c520c047b1462987e21344146825f04d23ccc6c48ec91d5618a4013808b1f2221f44498bb70ea63cc2330c2f3061a3cca1f8c4d103160a34370825f04d2071c7db869505e636247928ec91d560fc404581c10eaa21f43308f308d2b3b647a78d931d660704045800310fa3d5c4498755176e3d821f8cf2b1b123c940018ec8862f1b7c6028316801b005c00685390f62165c0a74005851a1d740e380051d92)) (q (ReplayFast.packedGroup 6 0x9429091a9014316dc29385a9089e019462184a8811b001c4068025008614848d4863f0a4a149c2ad81d518721ed45fc8079029e0c52003c521000e00948d482630b6e16a4000829c800f001c01280430a4246a42dd85b90b6e149c050808d04ea0b4c12c8c4300ca0dc41d2408d804a14848d485270c8a001c01285210b7646a405088e70b7216dc2d4808d095102862278024800f028400380ab0b52148401291a90b6e149c22784a91886019416d8ff68157148401291a90dc216e43b4855b0156159c0164007800e02ae29092a50049001e2b3855b0fe20284a5b8521004a46a42dc876903aa0c5c2908025235216e43b485670ab61fc405094b7064629941778cfd076623244308ccb08e214840038c4f084a124c94885f503a502862dd85b9011a16e42d488250a4200948d485b70ace156c098823b19ca00b63f88852804b16ec2dc862901420244012832f064602ac01680c119aa557c09c847b026a313209cc00b16ad04d612c83a4818310e431480a101220094197832303aa02ac01683f9018104c612c8f82818333f46658d051a26203c0988cc504b2313c23d8bc500160b0c2ec40ab8b7216ec05080250646024419785a9011a2092016c0a1004a0c8c04885bb0b720e94050809104b6347c0558cde804b02840168325012216ec2dc8025011b096c1d24025811a0284016832501220bbc314843903aa333c09c8cc50182332c6368cd51992337c626818f004a11ec1a28ae111c20dec43b813482730284048802d064a04c62dd85b912cd02360508007011a030462783f30cdd02362dc85bb014200b41928091074900b60168ce30142024469183f31a2500b609c80a1005a25ac0488ccf0b7214842d48267104a337c4078368805b04e40608cc5014202442dc85a9005a346413381d5104a34d4310880f0c8628ec7d08931112602347908c62805b04e40508091087204c4639802d11b6224c0608cc5014202441338d1f011a3c8462f41318c4e04e40608cc504ce159416a852d101e1a8c7908c57011a227443081310d8211cc3a08c7908b231f2321c5270ce1030631480c08acb04e405085210a4e099c12c81d503c219c451186430d2a11642b291330ef515962b285670eb619749a546958b7216dc29285650ab611745f387570d6d19c602f8ad88c870b0c1648bc886d3002c5b54139814210e4005813912d6190c0038c54827319bc09c800707e6313a09cc52105de31346718c6d19aa00b401288db11c222c443b89eb0272332416d8ccb06d22cca337c0910e55190e4b58007189214b462940a18c8600d42b2855b29f6117433782570142187c8998a08814316ec2db852700be045c05080208cdf19bc4d5807900ee2822337c61f29f600d42b3855b0cde4f8403c87f1062b02c4101831519f919be32180350a4e09c4337806304860082337d4fb0b7615942ad845d006a15a433789070336045c9ec466f8c8609c42dd80350a4e15a40328a15130d0c5618a8c83060e344a18ac309062a31c2336c5bb0b72149429383a3074a0f4c1764661858a1b72321cfb10aca156ca7d845d0232190c03c8a088c8715942ad94fb08ba0464314803b017e44cc43846298b6e16a432d84ab0c8618a4037807927c1190e2db85a90cb612ac12d800104ea190c28685692306214c83e86288cb7149c322cc4300c618a2321c5b70b52128c13384a48c5316ec2dc85b70ad216a450489070a1e41e40cd80d7151d187e01f92ee8c3b13cc27f8a1e8bff002c5be45d78bd22e7c0928df7016113d627a8b3f09f6287a27ac4f509da28722eac5d70baa2dca2f4c33b126602c22c7c393072212322b6c1250041152e9218c3f127d13462688bcf09d62d7229fd1ff0a95139e7ca8999184d03b621980ed099d13465e78a24898b0a3c03d41db8ebe09ca0d1c6b524a609b2058c00b164e07740058b27157a06040059061163e131459687bf03462bc459381db038e56e46588b09164a553c0588b22898b002c4d38b2683b7002c26841a38016068c0058b270016131450c81db09e613e42738b23164242a459241db8016057c2628a1920f2076c59280df2706225a0edc00b098a28648b68b09057e01d437e8b2103b614ce4a1894d11ea245c640859b2155076e3a6807303b5131600584c489a32864262c1bf164d068e53881bd164d05fe06f81a31f3e05fc4e6447980d2252a1d0c16b07a6438c1d183a100920b9c55c441f8b06306a120c60504810d5e38f835688370f6c5a940ad81fa02b20f2c1e504d508f61bb823c82db05b459b440b87a217a21f8c4e30f6d047e3d6811e878f181c20d43af805e518a1adc6cf09890d661dc8c1086931dc429e42d184260b42193c3af14fd0c5e0058a6506fa2bb2186c24505610c2e0058b40851b02ec14642f780162d22058c0b113b904061d68aec81ff03fc6bc8db102023b5a17ac04914290b2e47f916284ff002c13f8a0516390a4e0058a8d16350a360eb827284ff0f1c1e4809a84f3002c4b042698c721ac2132c2750959097e4e183a4847b002c1b18b388467002c587420d8c963162063ca7d018e211454140c7818e418453940c7908e2a0410688471502002c1198a71082e29a411e80c7030e29e2063c5cb0b0a0dac3ea880d00162a143fa83c524fe1a4c063897509c2136c48f8a75180629da11ec3db124a) (q (ReplayFast.packedGroup 6 0x1641268383010b200c4204059803621344298757100e00040fa817f0ed609bc04291cb070a016448380910f622e246b1805b15b101663b5942f038e373c43a812d00b2241c2c881a680b3071c43393970ed650bc2f680590d1e04ac9808332810b20ec40183a70b7e201202cc1c71b9e425c3b5942f0122201c2f68001272e016433c865102560cca02cc1350a79006e0fa817f0122071c3f587ef0fd2006c3ab875d0d1619d43b380591b9e032c8e1853d188a04d401c826e80b3006c345868d0eba07d41c4838104de01640428f95120d02161c4826f070202149cc81a0810b358c02d907d024a2b6202cc12700b2057c0b08ad91ac501660938907141205a456c401b877204cc042812700361a440fa8059071207cc1378d6300ba2b620f9c389024e057c0b4826f15b2310caab40858266006c348867d0fd21fbc0fa817f0122021499a8059109e0e241c081f3011606847f985770a4a52dc62387191fd60a040fbd24d04dd0216099801b0fde1fac1c08f95010a024409281fb060504ce00d87eb02fe0ee433e884f053a1dac0454085a0fa241a00dc1330fd21fac0fa81c7003607cc849942f29864cec19881f71d15006e42187e90fd607d40bf883d041e1f5c42b81810122192c14e8255010a01643b5809104de006c62192712491006e00d82eb1f3e311c29e82811f390a766228389212d0a0606f8fc51216106a107c17f041d09765c384f305bd083e6b189f510ad07d604894fa83e70ee414e4135826a07cc548846912be05420f9d2ef29c62b5c0a641d1a486241a065c1d1019505fe0bf86310c5e18b431981f50fde1fa434486810d0e0974005820f25ea071c0f985f70cc20f44371890683e702440f9838107120e340b1835f04de0a1455792ab204e0b4442785a728562172107c1c701221f5c42792ab029a083c1f685f70dc60f7420a425da0c208ee83d890683e702440f9420f850a0e2413741f582fe07d4107885083eb05fc3ab83b903e9083ea17875706b507ce1c4902f04dd069e005823a82ff069c0e3862f0c660244303817f1f2617dc318862d0c0607cc3f787e90d121a1c0fb8281041e20ac157892f0e86097478a8301029a002c51e8c1f25e90c060e08885094224bc29492ab0dda276442785150d7e319c5d7425d83a6071c180825d1eb9032e0658ce6855f17dc10a93251d150a060e385f703ee219c0488c931cb635ec15792ad051e0a0444d87c1086e1cdc3a18e5d050e5602157c1c703a624bc3a1860104bb002c51e92f5183e1862107cf5506023c4a0f9c35b034f18cc31780910c0e05fc7c986310c5a1814301868117ce1a140f98017041e071c0958121024604b404883b9109a1bc45c490f504ba30541ef8b9d034e08ea12ec0c9157507ce0f981c7025602443038f930c060abc816927b04ba164454490272b4616bc4268a3904160cca157c09104de090c44b885e83e702443038f9303e6071c2fb8cc1001622820f9c091205a49ec4058cbc82ff18c4317862d0c66181c30286030122071c6e7831705da0e2400b83450ec61d5c3408be70d0a083c15781c71b9e0e24137812700360244a5b838b071a0ee442685ed239607cc2b085490ae232d42f085c308de05fc4f484d2868b0d141adc3b910a50d1630386330c5e02440e38dcf296e0bb41a2862d024e18c43f787e9116641f40e38dcf071209bc04894b70772004400d80b9120e213c2f0893910c50d1600883b9109e214c2f687e90d121a1c38d43339d160cc697e800b01922fa218bcdd9038d0c560058b1b057e2dda17fd4db1e890b5600584d082db008495987c702d90a761c0821a813b008404e8fd0812b1e9c3ca80950a79098e0df8c00847703240e38b87149a2b441b28ac283a7002c573418f97361daa00fc1bf003d039e073894e829f031419880b0828302543d941398bae2f2c058401f9456007c51641358b56560a098c333016104ae1b9837706c62eea076c1bd011903160628dee815702ac0768c6f06223232076c2fb05f231a2060c6b30d4e09b2055cce9192a0bfc639408d8016282a016c0490041007e0d785cb00162824508930302be418450d927f12e6418c05580b115f641743bc877d0f0e45b40058a1b003e288c2908a290b2e49fc4bd88d7078a545c1b183ad12fe023401689c5114210540a38af70256018403689d118b6496c79f869f1d1e191c48440ab8156185451140ab8016286c93f8979122e25cc33983c50b9602ac514836b105902ae9a784d70af6057c00588270b2e41f498c819d025a050428f85310ef21014055819b094e02f42df806301da28749518a208157135c0058c3f0092288426892a314fe29144e88bb4811b271c005808d037a282a046c9c7001606bc508808d20c2286a046c00b011a28844e381c7077228ac2e581af14220ea493f83c506c625e44bd891711ae45b495183fb148a01e4450408d8016271c0e383b914562bec51485cb035e28441d48d2b138a023450d9065028e304c3bc8a1314fe1a34095835b014330d45aa408d938e06bc8308a10805b002c4c04025801652045234007804a02347fb80a1012216ec50085b9074a159c29080252352023405084550dc23fdc003880d0ab60c9401640a1804a0284290865b235102860128521235216dc2d4829c811b148401291a9011a0004050408d811a) (ReplayFast.packedGroup 6 0x3baa268c0011ef112fe0008dc6894f000474e44798002394223bc0011e3d11d60008cce88e700047b5446f8002345a1d1c001074511b60008f7288d30004773443780023dea212c0011e7d106e0008e7e8827000471a440980023b921fec0011cc10fce0008daa87bf000474743dd80023cf21e6c0011b890eee0008da6874b00041d243b9800236fa1dbc0011da10ea60008f38874f00046d9438d800206041eb83a284db00044998df7024a0534a97869684d70004135849904d90e2e000826a871300042fc4385800224ca1c1c0b914110506301860d02810e06350860886d33d6c7b0873f1ec9015e21a857700ae19721b2d4d10a790d8e13a83328683115495292932ab61a6a138c001009227941a08270842f000410b435f87b6207a1adc001049a0c0c1f443458872146a1a1c15d02f50cce000826c866310e48894317824e048419a43038c5e0d22180c00113b50b8e1e089c485af38e417c8ec685a300042f44131800237dc0984273800209ca157c00104e10a762c892510d950a4e35e8a08850313dc4ef4257a00245e212ad1bf0457469c4b1420f984e457a0fdc14910160542016c031011e00b20fbc00b15b907d60748328838f183430387ff0ed106c67728bbf1dd5069e344864083330bb412181df0041065600593a4831f1c3c29e4187a1ae1c6a0b9d3ad2ac2336c3998ce0825f1e543d3853c81cb03943a18bf681cb3dcc3a08ee481934fa482c40b786464562048c0610255014e77880530e821cdc7bf4053834e3df200dc5eb0811000e650847508ee3d42000c0010006241a000c05300060ee4048801b016e002c0008d3d01ca2824830818701d20ca428880c923122bf44a540e9837a33e45378a7917da301a072cd3d00162dcc4778b7520c20cb42c5927f141225dc0c388f716ba03243818329237e2a52064cc1d036a1e8a05bc0b70a42014c00180910036071c1ed90b520c2249400092430ac615d438987150eb628244a5806900d600dc42f8035231214fc32c92b303a612fc6fa40b787b6201c0c08053108e17bc00183b9012242d48309249124a15a40b48a990e261d4c38a875b016e252c8c48c84816f071c04880f5244622dc3d8808d14924d6c51140538772213c5ee800b0772213c42987c30006006c064816b02ca014c8498a091f36024406e80d101be242c20d82570e9230c432440538192002c1dc884f10a6000c0cc81950ad21f0c40390930002014c49080e501be02dc36140e589ae289426884f70a9646242ab4053959600042f78053190a282426b91891295014e07280df00a50396268829b0c3903261dc80bfa16a213a05bc0d100d6309a02ac839288d000e005800280a70d1c29a83cc8007071c02980c900360ee405b800315862b3452f80011ac602fc4278ad5148649fc4bc897b122e235c039951725ea0adc0f980551022038e38b929a80ab358c2e592a300a902fe0298d6300360ee405b800301922b3452f85cb108e1f0c567808b25ea0b1405f94c30dee26e402a40bf858a071c0648ac306c62b341d48abf07820fec46a89172156015205bc3b900a6213405f80b71ac502fe0e380c90772014c5688377109a214c566940b286250ec55f87591ac601cc97a82b71dae138402ac07503e9014e1dc815f03f601548b688ef07722dcc0e383a900a60cb41b183c121f20f6c5ba927f028e25ec0e988d700e62acc1fd40538b2e45b40af83b90002024400d82090f8e0fb41e990e30dc60b9c16b812f00a6039447381b103ee01b461f405582be0004048820f0b2e41840b9815b00aa2f8c0718d2b1832063c074801105d608ac82580bf198201e404881e92b3a104a115cd2b07ae2f8c290859702be17bc115885d05123fcc651422b97c63064071815b0b2e06042f780010f8a1f9c611854924723f8c66040e981d217bc1db92b305da2a5c303860d0c2210dc507418f848a0f5c5f1818117120e9c1db85ad076101560b99061041e0ee40af801f0bde024440388470f860f6c5ee884105120154265818e82e7057c0b98073077242d400f4173a2da41841dc8091038e0ea411590f5196243e442783bf07022bf40b9812d04aa2b945898b3316d6051c5b6425587fa15ec12a83fb0526566c3c48a070ce62d64a938b6484ab233446790730ce6566c59d8b1b16fe23f4531422ba1ea007a0fbc05303ed03961e987c70b2e057c2f785210a462adc07289f2841f057c1dc81fba16a2132001c003041104d609a8c06816f071c00580c9158602dc56841f58192291a0f9c00b157d069e39d8f8082ff069c0ea817e834f0f8c06e924882ff0244060906f07d21e8c1718816816f1ef43ea8363001602dc422861b0b0a06bc5678075148e0eec27c90af171e25544ae859b0b9223d434e8ac702fe2afca5a90fd159105fe0058c81197e2b2205bc00b016e064c56940b78f7a0d8c0058781082e05fc5678b8728a61bd44ab867300ea291c27684e1158e2b2405b91eb0686157c2b9911d17e505fe3ea81438e62214a09ac1bd065904ce290949c8257050c115405980e648e200dc059003607d40bf80910772214c426838d07120e0400087570bda09bca178841296e15842ba880327162014232846d002202fc095869913ea01d425a8cc2825701cc23c890680b30ee402c40cb824649ea02cc01b02fe214c4268757100e)))) (q (q (ReplayFast.packedGroup 6 0x98e0058b6083ef07dc13142958e2a201ca2887db07b2091414a81690d0d0e76231834fa3920092185c99f02010a0e005828285c7201c1ec82450746060c358884127162b0414ac7db07b250bc663428383722a7a13cc00b0de1068614184a683334e7425886510c6614f20b4c1d518660cca063c3bb052a1592043c4c30341006e063884507b643e400d800b02d2418459a836b004a24843de90b112aa22f406383e9059a29f4043817f934623ba063c1690016031c5b9416982d2002c06390f51149021e1bf808682d321140cc90f507b6006c00580252272492406f839d037a29bc53c8663057e14cc65740c78332031c406801b0faa261400d87d5001620341ed880711de214c85a857502d205ac0b29093166a1d4c0bf83ad15b21a7c058825383be09ca063c0c7101a517c00d40c7818e06660c083db228a2822063c00b21ea06640de80c6833343d400583db18ba33ca0bfd0f504f20f6c1e083a881db0abc1c580558c721baa00dc3db2492418417b88470036037c1a383db0f86472c423838901ba037c7e2864b07d21dd47cd80d7100e490c2d3819902fe1d24080401b85ee006c5d88a088037282412982f700360eb4058815f0b2e1f0c00585ed108e0f6c5ee91cb1482015420a8cd307ce332a00dc2f70f86002c012830b144a286c0768847144e13e41ed838917ba472c00d82a305c503b600580ed14490c2e17b87c3001600940df8b35108e0f6c1c48bdd2396248415184fd162a0f040dd8a7d0037057c2cb87c308de11cc28d828700362a742e0893485ef002c5b890f51589094e005825316e2002c4218b7284a7002c0de8253108643d45414253801643d454041558dfa138415d89b91286166c47a8c80823f0f6c0c088072b26118c5ee85670a4e14945f08c3f0e32130c1e341158cc20402012c02500162d3457f81af02aa291a012c025023e002c08a8b4715fe41840c0916d27b62cbc58680c3037e03ac50e815b80e6040208fc11f15fd04560ad811515fe0bdc4238253022a0bdc423815b0162002c5a68b4b15fe06bc0de801f148e29d483081b900e62cbc58681470201094e00581af037a007c5238c1714e9056e08a884905ed045657f81af15fe291c08a8155801606f487a8a74822b1f540058aff022a06fc50e411595fe0bdc08a815b1962047e0058cf6822b2bfc17b858500160c2c0ad8191023e094c3dd8b4b069e2cfc4d993d1161a243c8b694f7022a22f49c78279165e0b340aa83c506950d3e400800b0d821de41a79061165d0d3e3dd8aff0b0a002ca0a895520e606e44be8b0c84a7002c5a6415b8032291a08fc00b168a291c67b800b168a43d40ad8b2f00162d3457d80b1101a047c00f415b801643d45a68b45101a0dac1e2882d003e056c5a141f780162dc40de80751501074e33384fd0881040697e86c5069e002c30c8aef03a617bc0df81bd142629ac12983ed182e07dc56d86d7125e3fe46098977020223dc0c0880129ba32c40618ae3147e43a422f88af15c9094e0058aeb04a61b5c574425384a625dc4a481d3001606f453581bf14261b141a7861915de1bec15f885900ea2b7a36bc00b03a606fc509861915de1b141a7870915c626cc57081b5836a1b5a384c00b03a606fc50981bd196229aa129c00b0c322bbc3dd81d3037e284c362834f07922f944be882f15d2094c57146c583724bf230cd2fd0016074c87a861887f30fe41ee4435918e0eca0c3c031006a09ca041c4390bde1b1423a8435010605ac3e38597076e061c112803508251b1621c821d0446089c23c86c507bd10d62f784750106165c0af83b7043e27f420d4205886a081432e46d98e122124122838b06661b6c3a986cf195a49c401889c30b4a0ac415983d71ac61c3c2eb87ed0e361b64483818b17111c6e1a485688e1f1d843a989fb02361f846568ad88e131b8430a410180160402382c2370deb0a7c19942ed82c6057417646f1835e2dc2376d245109226721a3c34700162d1c5af84e11241071e7a68f5908f63282050c8170141000600081c6814f000405341b1800206c2072c00101c919b6000866c8157000405545d78002175a0a7c001029d04e600081388183000406043a180020e820edc00103b50a36000828c834700040d1425f8002097a374c0011915045600081148dc7000465446dd80021da236bc00113b91b2600088c0813f000404f424b8002092a174c00105d11b0e0008c088d83000487546bd80022fd235dc00117811ade0008bc68d63000466646a780022ee2352c00117491a8e0008a5c803b000400e469f800230f234cc00113491a5e00086c8839700040e54695800244620f3c00103cd1a1e0008d1a8ce30004555466f80022f0a32dc001197119660008cb68c9300045584647800222e20f2c00103c919160008df6808b000402243e980020fa2321c00114b109f6000827c8c530004aaf462780023e8a310c00113c1186e0008c9a82a700040a9461580023262300c001192d031600080c48bf3000464845f780021b5a1f7c00107dd17d60008e648bd300049a645d9800232ca2dcc0012341169e0008baa8b17000486745738002375a2b4c0010dd115960008e1a8ac7000468e455f80023a6a2a4c0011cc514fe0008f3a8a6b0004771453180023dc2296c0011049148e0008dc28a3f00047ba45158002) (ReplayFast.packedGroup 6 0x5563e7942f05b62d8c42986b308160d5c9ee84150fb1006e5b981af14be06f4541916d035e297c0de8a83037e003400d8cb114c5006e00d8315163629840df800d037a2a0c1d5802502aa056a00dc1bf001a06bc52f81b5035e297c0de8a83037e00346588a6316ae0eac00d8b7f136645b458d43ab837a2a0c0df807500190a2e0af931920fa00cc61f424984920a2a1d3d59f18a10dbe43d82ae868f200c2d9432797c2214218fc191063303f46b1430b8b2a0092172c1e10db60cca16ac6330cea063a159c25f05d600820c7c8df186a063a145c33307160a2c16a80c107b20aca16ac3330c22182c30b884f0d9e0cca145c6d524e109f6124833284e3002c561426d801629a211bc40315b1089e34a8225979a241a111c2370615041e0838a7e832b10e40ca84d9042908862c2857f16cd087e0058b10843b002c193421580162d720f8c7ff0bbe14b20eec1af05bd06b62868024834320d4427419f8ff614b20ccc761109d036654e884e80ab30d402a8b01067d029e05387430e6a1452053c0a70811031e401884c814f1cdc28f40838106089c0ee81ad0202088c06c81130232016c0c9810f014e031c3ab92f1042e4d0c13e40c78eca145425f930f0341029e37b87650d2e4c3c12c80a7018e085414583f28327057c0c5410f91de06bc0f940d9835a036430a40e3a6321b6206cc083044606b411381dd04b2038c3b187570cb6036498c811300ea0662071c1dd010606b40718259015e02e40808223044e046403a805b112e07c43b280250bf2043ca03819f03ee064c334846f170e1384236419f84124cac136410f8e2a1c2c388852b263204ec172884d273630a434a4083844e358c0af85ef0062040400681dd035a0b5491c8083005a3c849cc92430b2a143410e810f0eae1a2c90b844b08aa455c43182711076067c42687d30b71043e236810f08d108769cc850d0cbe1d944dd821f0439020e0af8101001a062c0318025044a1d8c11080830cd207da112c319044a102218cc10f020a0e9a16ac015011e062a113c227141109b61b786990756087c2af4227844612d4057820f120d088e0d68186844311a408183cc843f089c10f841a843b10941db821d07bd077611081dd035a28246b1815f0062088c9ed818b0b5e1704031801b0c85088e01885ef011e00b479093992486112c22d8ba71f6a218a110c1dd141207746b181dd001a4c0c0d6830116de00c40af8101001a0b1c0dc80e5044611a433286670e6607dc01285150b2e018c224857703161f0c93341dd94fe07740d682210601088e2b1874108e9088608c80e483bb088411182d504421fac483805b00ea02bc56c88e3263253ec136800b03ba2c9a16ac2210096241c0ae8ad8844727d434d422184421a6c089805f27062b62110c7e90fde044c9c180310bde02bc56c8c2706320a3a0d6c2231412088453f8101044606b416281190812241c9c180af023200c456c8c2700be013c0cd93c3068d088e08081ad0442278c53f8223023201d4012855105aa18b45c1901b0c9e1944ac084d3068d0b56162836e844706b4a6e8d62835b08844f18113020212d49cc92710b2a1b5437382751ac606b453f885302be11d41118c3522620b520d6c00d063e0b1c0d68b168447102420980490c26088c23442258206148a110c75d044a0884080422593c6104c2348101044708941db42218eba08843ae89e30a92089c23c4221820208841118424875714fc1ee843b08490dbe2048469087614d2149c5130049062e9c18c7680cb0194012408d8a4e218a00fc42b00490036149800b144a007c006808d01d7212453f408d9ac60034149800b145a289407580b10972288c046827707ae492406190e9142d0236149800b145a003407580b120de286c1e287bf144a12e4511857b0b8e1e7c69f818110020eac90d861d05aa13e4ac986a7004a06f42b3867b16aa0232075ca0905de06040068293001628b4512906122da4f6c50d89c51062030c3df91f3134203ac4bc82390202245c4a880790316009457a8963143d0036006829310a100360fb800d14120a4c0058a2d06de2714512904d1446171c54d8a1b035e0dac50884a7030228840a9815f2742002c8af8c3f00da01bc080802509ea55221b7c00b06de2892006ca0900162894006836f835e06e4508400d95360a4c00581f701620ddc4e284a7144228b43dd8801144a06bc508818102a60dbc50f802509ea439c5f88a230ef2177400644a78526002c51687bb144a161440089b312fa287c4ba866b0d810dbe0058a2503ee286c0d78a1102be02c486091d500c604b4095836e869f135c277834e88e709341218b0688df002c564441591be20a2118c00b16c9071e31d82d08007000c0e34199856208c40cc43ed827a176c0958c431fb50a9e2c982a6878f206442640078a42001c7ef43bb82662124a70430f8cbe1102006c5f700190bde30d94070c2907fe03a802482d3075411b81ff188a05a213cc0790049098e9068919061e2ea20fbc1f704c6002c4e981bf035e06f45148ad119622a02067c0cf10a107de13c81f6850713848fc41f78506002c0fb8ad1095e0bdc50141f780162b441dd81f713a50eee4e9828300162c64012801b09c2160c2ff83c907764de42d1859b20e90eee47a88f7121e25dc951859d25710ea628f83f51eb5)) (q (ReplayFast.packedGroup 6 0xcac37e81bd11dd04360058af50fda1dc42ca87b30a6e02c42c8820303ee20642ae855b0ef2135c2ef92b30ac232ecac988b7097e043453f88510cc650bc3ef86f712aa257447a89490e9a178c3a5456195ea4acc3f687710b2a1ecc29b85610bbe09d42df8399072212ac1b180bb18863fac9e5459595ea20642ae855b0c7a0d8c1cc857384ea32ec13942818cce19a41408a7e886f15cc21b8e0f062239da2c9c3d90d61163663d808907a254122bac06f0ae9029e053830084a702d4129458b8c06181c37386ba8aff0374006457b987e14ca2bac063004115be031819289ef4c64033802089a702e40064343861601bc031834300410a462d585bd0a59043613a80b91949042e06e9136820b041453f84eb09ae13f426982c9021613dc0868dbd0e7a1cd46dd90771b5a15bc9888da90522087a2b7c40b1b6a084c11a89bf1b45043653f810d0e7a1ce46dc410d94fe37243a28dbc821704140858d53021a36f2085ca7f0e7a042c6a744fb89f608522b5c5dd0a5a1e54622456589221bba073c71701cd157e325816e8aa323bc0f7832c893f0eb405843418666127c1c5420184020d022a4c43b14fd151e04992e4868704ec1a144b1896229fa0edc27303b618b40b7453fa84629fa274c42f14fd106e20d84e883a71cc4163866703a60d148d5874c899b1b844c543e180aa00921eac719099905ae4a983d4810f05ac1f080872ad106d6aa594b3036914ce23180fc8a5702e4132452381ba4e22124c24903aa4fea28dc3cd0aed1466026807e8a2f275447e44f194fe10bc278426389ae4d3c488891b0ce6235c258845114fe0afc13145139c72144676b83050811143e1498a7e8a1b1c5c53f450b81720b4a284c0df0315141e3708a7e8a0b5624ad4877921aa07da280c0d1031513d631d842287ab0f542bb44f188aa007c01244e9879a0092269c01f09a513661eb840f0a8903f600f84ce80fb03f403e407f81fa01fa264c0fd0a2d0d1607e834480f703f403d44c581fa1462079c0fd01e503d607e80f4823703f485f40f781fa03da006c11b0019114e229800c88a31144006406b80d60032149c293001901de03b800c80bf017c00641ff83fe003205cc0b9001912fe288800c8973141400644b18a16003208bc1170019046608c800c80d301a400640e181c2003206ec0dd0019017602e800c81af035c00640db81b6003206fc0df00190346068800c815f02bc00640b5816a003202dc05b0019019e033800c81ab035400640d381a60032239c38f08e512be2b58d4485af0b5c204435f83020d7a1adc35b0711129e0058cf885d30a7c17441f184ea07c20a0c14123a50e860c083a088f315fc2fe400980120e3223ac57f0efd117613a862085b716a416d44398b921752169c27505a501fe21c807e88b710e42cc441d88721072211c4390845116621c869a804b117401244578a02009222ac5070049113e2278024881f103c01244538a1e0092228c5090049112e228802480d701ac012444988920092223c44700491116222802488771a3c012442f8d16009203bc077004901c60388024885b19fc012442b8cee0092208c411004910863418024883719ec012441588960092205c4550049100e22c802487ff115c01243f388a6009202fc05f0049018e031802480df01bc01243d78b1a00921eac42f00490f3621680248757164c0124357801629e21a9c00b16610d1e0058a84867f002c4d64321801626ba178c31d22a10ba63c586fe8387162c35b40a588621c82044c2450749011e02381c30112215443280a4853b395c1788e4a819f0ffc067423797160402113c80d0d8d06de3488024836b0a0400d41b3803207da039c0730019067e0618cc282f3177c13a819e82ef1ffc30b852c81cb0394180411d8e861cd476e41078eca041a089c84514fd02761a981790e6e1d047b040798bda1f342bb4075aaea22ba02ac03700aa01d431f91a91fc64a2c8268079023901d602a803700ea3edc31d915b251624ec2298801103a018c0bd85210ade0a740ae809d04dd01d602a929300ea1b4c37286df219a55cc29085470b2205dc1ab9575068e214203ac055006e044c03a86a4822700dc210917310020ba202ac1b3006e06d402a80af022606dc8ad805f046d06de01b822680ab01540d98272836b06cc02a80370d4903a600580e883674334ab981b319a2111c2279293036a2c0480e816b120d06d62c686e50da60d5c0fb90030dbe282403b805f14fe040419f88090cca4ee41b08f56836755cc01b86e52516433402a881d0365027e322809f176506ce2c692630c8a02c209fc1b3211d015694980370c7e001c8d48fe325824a2c2c68447027e1b4c36f832100aa06d4455835715322c0480e816b036d0d5e3ce8c5a836b1b7c0da85eb09d234220dac00d04ce03fc36f8a7f036a3d5c76b881b103a1cec8d68f5b29c613220dac6df03690156006826719a2075426293d900aa03fa190c13f04b6099c7f191a9006e18fc94592c100ee017c4c981e5235a202408d80d1120d04fe7f191a90c7e00dc1908a0900ee017c0f4813f15b10c867f191a9006e18fc96082af141201dc0f4813f05ea046a18ac81b13150b6e2db80070945095e02189c304ad0a0642481f6836b0034140800b0aae1874190415b89f613c42ab415587aa055200dc00b0035) (q (ReplayFast.packedGroup 6 0x136014809d0156427c57a879b009a032445b8076819322dc13a852b051a108a026c09d01562bd43cd80291086177c13a80610b2e03242db85b10b7a16fc231846508ce190c61a804d0bbe09d40eb802102ba040a064d09f0bbe09d416984a30176108c13c40ab8bbe09d431380ab01764bbc04e80291086177c13a879d10321fb43f387eb029a032c02b90df0192128c2d881038aee12bc08340c9866209e2055c02904ea117413282d310d2053444c80410b6e16c423282910b2e008442d87e70662057428d409d816200a442185df04ea0274055845d04ca44ec43488991fee01040108363024a0432055c5df04ea189c04e80bb25de02c442185df0f3a2064a03828501960d8c86f810c813b04040588029108629fc2ef8275013a099418a913b1fee190c1b1859b06e6091410e8368813b00a413a804d280e3fdc53686dc809b02c4014884304ea0d8c1c287eb020e1bfc111402995ea1de4058809d0202040c4d5827504e62bd404e810102d615cc01481f714fe02c41bc87792842257434e887312920324aba8819009a177c05980bb090e02ac2e1812329c60d142ba40c994fe0b1c26b845701921624051811103a500a62b9809d020202c457a8029009a210c53f82c70fd6043422b82810bd104361228126820706b425f8503109207dc0d28102813b177c04e810d097e1a8c0a782252b4e22da112c14f013a043425f88b704ea09cc0e8c0b30121053e026809d04ea0a340558af5103209cc0a780cb0bb232ea055c0b125de02aa0b9c7df12aa227c0df8215058223ba0b5c0b1009a0312086c10d15ea027402685df04ea09cc14680b3090e55d440c80b1018a4bbc2e180cb0122538a086c84915ea1e7404e80b1009a177c40c80c5029a043405c80bb01964bbc86f8129868a09e2093c21d073e17d2064c5df04ea0d1419891e8813b032425f8a7f08a6075c57a863d00520964058804d04ea53ec0398117025207dc1018663013a049c7f081d1029104a657a85df04ea1e7421184ab23a216fc11240c9805209642ef8275019212ac231816b109204a20b5caf504ea00a412c85df019212ac23185bf0b6247440eb863d009a22dc0308021273604f454987b32a7e1db444d4129868a042613c88b6820706fc10a40c983ae00a457a863d01620134094844f0846427c29b88b70c8e08bc0eb8259019205ec11e815d05ea04240818d5082532bd4198844e819b0c2c2c88422816f26442bb4095812a19140668646805300a457a409588d23c2417e8ec8805309d432c816b016e22dc14380b106c618f40948a930ffe1ecc3b6813302e602dc0eb8779012a013426b84870052140c1738d4b04bd0b9e0fb8589037e085419684290b3e4dd45c3402986c6075c2ef87ff0d9602c405b8129012a013413a8a7f2aea4a241a2802919750a1e0b983630c7a04a404a81d7084602dc02685df04ea20643f588490fce0d1453f8463095602c445b80610d96310c29390df00530a1c065802882e702dc0b98597116d05ce1b181290c7a2a4c3ff8129012a013422d836303ae05b6030825e825305b42c8812882db09d40b695a309260aba0b6c363025209d42ef83b1279605ac0598493012215120b5c275055d04a645b80b6824f37fc78b82fb084902de13a80b9055d02a60bc8850812b114c1b1804d0bbe09d457a835912a216fc0c180a9004215849e5405782420542026c095009a0c2c45b8452809b2bd440c8095035a015c1b18127016e176465d94b70176090c1738c43071e01341d3412780ae043613a827280eb049c4a992b280af01d40948075021a2bd431e8095035a115c22987710bbe09d42d8848308ca119c29e83cd055e05ac42187e70fd6166c2bb865d00ae0bb401a822f00f505ae4288a6700f249b42a289532a0904a604a85df04ea113c255410d8bbe09d42db8007095501d657a8819012a06b453f845704ea02cc05d8487016e01d453388430fd6176465d852702e605b41cf40b7817602cc2dd85b502524acc621959f02d5025657a85df04ea02dc2df8129256606141cc839106c602a49e589c303fa0e9c05b8af507320d8c2e0810d04ea21243ad8a67055e124c04a40b7900209d405b849309060cac45785ef04e6022c7fb432b95ea18ec21180430d4501d63ce8074816f0eec0868af50ee2135c2ef80b70a421e743d38545053655d4a8288af019e308422f832a816f0eec0868af50ee2177c13a8473029a0494a8282850b1a02dc176959f09560d8c2db85b108c60e3ca5088412a5e2142239c3bb15ea177c13a855d0f3616642db94b7095602ec23983630cda022ca03459995ea0eec13a9593068a02e42b98599055d166e122839e8b3316644838073135516663b88595871e169a2b9c2750ac702e4139455d816229fc57a957503ee49145498a670cc60c0c2b98c7d0ac60c4464f43bb821a2bd425f87630aba149c2db83bb0bf6310c2b0810105020b0c66d456180c222da2aec75b109212fc57a827503ee02545338273197617bc2adc01925d902563b885df04ea1e9c2a286c3024a54140a48141012a3114a68410d95ea1dc426b85df0ab615743f688190b2a1ecc2c8810d02523c3c120959308be14f419588b7097d0cae058820303ee1de453f88510cc61f7c4aa88f50ac21f6c1954561842a12ce0de83568657002c53f84290966) (ReplayFast.packedGroup 6 0x40040a641518972437c23189691385053e05c814919a2010c31f800708464a94229805f03fe095c0a6853301be241a0a6c2af0b36041a0a4c801100e05240a7884e829318fc3b3814d1002201c0ea8cd10086001c0a881490dc210ac2668107109a194c153828f00f64c64621415389fe13ac10a4151829a200440381ad109d053631f80430846201c400814903aa05340a7c0b9097e13320a6c11b2b0e21320a4c801100e213a0a0c3770161002e0058220827f002c0fa4139801624b208ac00b022904de00594928267002c2c3412f80162f4a093c00b026d048e0058336823f002c194411d80162c2a088c00b16b504360058b668207002c53740ff801629f207cc00b16e9039600589b681b3002c4da40c9836211b439d851e809b131402680290a3902b635a9253055d022e06c88528113214c42783ab10650136429804d098901e60ec827280af00a401d8a7f003602c403c91d300ae19f41d680e480f300ec53f807914da266c2568089016202ec072808b04b20e949488309060e37b4050c12503f501e603c80898c96022203cc107007600a430180ad00ae075c07c865505b618343058853109e028406480790846176c09f40f9931e214a046c08d0041022e014801b016209cc07280b90592022c39240ad81620e1402b80b100821914092814902a201841f6405780ae180c05d81e9020202243258657133d022e40783131c790226014801b016200ec53f83ad014d00ee30686030052022408387070e22194c32a884d007612b41398057131e010c16d80c90846176c25485b108ce15dc431895307ca2f54337403b805218343018089020e1c1c4268657016202b44e48603016202240838657015a00a43068707109a195432982db007602e405988b70b2e022a064c02907560094207898c815b00a4461801b02020eb410b40898c1a00a433a86790eae474c426805713ee50bc09c4057820612b2014c04d00ae02240148679021900a60148275020e013401480570112212413a82d305222a4c13285370832119c2db86530caa0434045c86301150226014804d00ae21bc42485df04ea022405684a3081e2a4c31340ad80ae00a4026886f01120f34215884904ea0a442458a9307ae0092044c04d0052015c13a80bb0172180c42485df108a020457a8a9302660f1c45b86cb0b22022408386790ca2485c4fb8c870201022638886530caa02b42bb405795ea00a413a8057011209941698465025e13d402182728113013442485df005209d404481070192181423280c10266128c7fb9375011502b600585ef01ee02b463240c984ea00a40448107017602e402b85df009a211409784f5019247ec39740c99032212412281f917be05b445b40898176015c026802904ea18bc3ff8757019203e4181812f0846266c04440f984ea5152064c0c9009a21240fb855b0171032631787ff009a212409980bb016602e402b85df016200a413a85ef184e06047ca820f0482437c38d838f01ea15ac12c88991bea020627284fa80eb085428b832c80af013442485df005209d402b8421087604cc3ff80750a7a04343b680b9017622dc18586cb1ade1054a6484a280af00a413a8057020e020406494070cb2032e14f82228193020408480b88103013442480b1005209d4086836f00ee09e410180fe80af013413a802900ea041c2ef88450e5e015ca484075809a00a42ef827501f21bb202bc2750052041c02b9407009a054c0c0808a80af013442280b104ea0d8c13980c10d5e04bc0a98399072a032c0c0827f01010136014827514fe01340fb809d01920b2402b81072a7a02a4088807506c609cc7e290470a66047c4f4411184ea00a402b81070caa29fc02681f7013a0b24a9e85df1526103c26c8539004901d613a802900ae041c06480750003177c00081791c2a05da03ac02914fe01340fb809d00ae0b24a9e85df04ea01d409780f9881e461203ac2750052015c08380c9009a177c9228a670e521c9c89d883d049d015e0888a7f013a0b24058802904ea01d402b842d0c9613f40538bff0155015e058811100ae29fc04e80c9059201d432381d9005209d416d828d009a177c0f887ff01f249140a888690246232c86f823d0e5202aa03ac11100ae076404e804d14fe00a403a84fd085a07c407c8a6680eb015c53f809d059202c4026802908123b5c101823d06123c0c533814101f1015e13a8111051a29fc04e82c90162013401485df04e6015c05984fd0c4e335c16b8cd9081238e4317877100ea0c4494487b3242e14e46f24057809a03242ef82750c4e18bc099877906c608e4088828d0cbe02740588029085a55d407c92450f660d243b6811d088a0aa402b80c4823b07dc53f84a31336070c23182f1077e05cc11e942f024d03e62ef8275025e03e48c24111809a07dc0588a7f0052177c13a810106f2189c44680aa821b00a413a826502073fdc13940c9809a02a413a82f7009a07dc058837704ea027402681f714fe00a42ef80c90946118c2328103015618bc32588f90692164a081ca7f02120b24a9e40c984ea29fc014929104ea0a34026863b026602740588a7f005209d4055864b251203e4aba844b088a49143d983490eda15dc02b82c90c8d02ae9f2811d27de3b5a04ec02904ea142c14880b9009a29fc0588273135653ec03982032521))))) (q (q (q (ReplayFast.packedGroup 6 0xdc13d4005817212b402f80fb07161b9c5c286ad044a021453f8099000a08bc0c0823b01be019c03480cb1f92236408a81010cce00f4743423b87161ab404290e300d2503c2af8222845f089405c80fb0716139c04c422587b6026207dc0b9095a096c1c480998172084407d80990716001c5f7823a813302e408b86e70daa200c10880fb000a0034024809923964ba438e86bd0443019c483421181720836370811681f702e4106883d10a620ec41b8a7f0bda006c10882210716001c5f780fb00760eb405883a5064a070c48340fb81720e2c003822f022e1ae453f805f000a197c3f587ef051e089407d8467094a171412782350229093e9be88ef042a459c5c3422581720e2c003822f051e2fbc08b94a5006a08d4112422181720014975800c842302e408b820d107a214c41b800522ae10c461c822104b60e3ca1791c304221fac11142218172045c8ab84311872525c06a80db071600d4159420d84ea045a02fc20d100e017a10bc2bf11dd083605c81170dc2081a02fc1ff00be02e408b86e104ea241c10383db0115017e05c81170dc2017c29980df03f307fc483405f80ee001405c810100be001c13284ad201607e4429405f800a02e4065839f00d609cc1c582751f92006c10b805f03fe0eb448380b1100e090c1ed8220840f213c428850b013a09d43cf82908407192c80540cb95e6242c325820d2016080c2564005840e09d405c86e1000a137442740058172001412780cb0715093e05c820704b6001c5f78b8507460aac006423b970a0e8a114c073120d001610386e104ea214c05c8601006a02e4103825b000e2fbc11d82350dc218b411483ab0b2e157c65680048477034ca524229817218b436a8c3504b607946688007045e0a3c5c28bef004208a40b6c32502da293c483422f8b5216dc252422981720794668828f044b079401082a518720c5c90b422192460082103c0b9022f045c2564203800e09ba100c8f90c9605bc3f5805d0ada30ba0fcc3ab083507d666b8cdb0e7233820f5c43301b6133a0e9c04900fd07262ab81c7873a085203dc04b02be01ea0d8c007133d05e60409580828b001c0a2929282ef10ac53f4145848a0d0209fc80303d503361508332818b0e3c199409f85de027c1c2403d82f204d2008c44f000e1a8c0088007018a00f43b08272819304fc08f821511de179407c40c58192001c0e386ee802300440fb80c9000e29fc3318037028a1bbc8a7863b086e0cec0584011800e004406280cd066503160088007007a0e2a008c0c9000e05140bb863b0dde107400887a50f2203141cd92b30b2a08ea0bbc0c9000e0b42062c0c501621e9419c4145800e1a8a064c041019a051400386a30191051608c8041019a045e0038272819b18dc2b240c984e60ccc01e854680af0264021c04901e900ee06481b10e8a1cf42684007828a03340bb8043000e00ec96084910926123c24182af120e22dc25f8117109e1b4449f403b828a05dc00d80b1019a00ec483906114f60eb41ee403b8c7e05147fb823501620334021803b14f6080c3e382a70fe2072403b86ef084602e42ed879100ae1b8453f84f906ea03fa0e4c0cd116d00ee06688b70c7e05147fb822f046a05dc00d8213008601dc02e86ef0846176c01d8a7f10a6213c27c84e31f860a9c3e187f1042a12243c8820707a900ee05c847101621b84a48803b055e041c254846700420eb418083df076e17cc1dc82a301f6490c41e86ae80af015c25484650a79070e81e884e82ef00a402a415588aa29fa066c1451fee01cc18c863f008605147fb82790dde108c2ed8061046a033400385ef02be06740c9817b032e150409e80911886285423382af0b861b8436a880718b621420a2c14502ee05240aa863f00861bbc02a81f70036049c0df81fe828b05540af81492352051431f80430dde0f5c0bd4177829246a46948155829207540bb810102aa22dc0e1415580aa18fc02186ef23520dec1b38c07156a10bc0aa884e8387241c0a4805503aa05dc31f804323521bbc0e481c303a61134427814923521e9431f80430dde0f5c81d41d383aa047c0e481c314fe040416281d3104e213a0e9ca7f03a613cc76b41d399a203e43e18ed706c2007c06f84010511070e2178ab5108e129c08089070526006c09a927f12ea223c0e181d3037a0db447741d3826a040c15b8228838715fc06e81a5815e4e0c02f802082ef05248d4863f00aa05da0bcc1ef0aa206f4081417790a621343cc8707124a241a0b9c0150a0105b6545832522a50586782814f88d2203c784414d98521b02063cc35018d05260a693a1000e33440a48161029d059627e86671df905860c280b304864004157414f8c7e010c01081610aea4344211414d916e05240ea8043000e02e40a7814d0dc212fc1578245049a090c0b6817300920bd4223840b07e6248c3b2890707b60594284881310c505ce0ea80b9029e053437082af03fe05b6021816d27420bd20b6c049000905ae61a88031095053605c814919a2010c003814d029e01244e19001055e0bd417093a102a30fa4483414f99a2052405c800d0086001c2478483022e2f6c0a8414d829233440218007029e176c5ed814d0906045c0a8c5c3041e270c02d8906829b010c0a689c30092134a0a6c1d5017233441008007008605240a785db02a2) (ReplayFast.packedGroup 6 0x4a4026822303fa008416e807c809b06fc07c807511dd012e025812904ad012e00a84990052075413e804b009a094a12bc015093200a40ea827d00224f1461486411875094e00a84990052075413e93c500950136026842c80971cc402540698e6201a2106c20d14fd068639881a083871cc40e1414d829a29fa127c731064d06d60da8a7e80031cc400042498e6209220b7c73102dd091e398834484831cc498440cf8e62033a073c0e714fd08fe4378a7e81171cc404541058e62041210ec731043908ee3989288845f1cc422c4225884229fa0d6c1ad14fd086e16a8a7e81c7038c53f4211a82e29fa076c73101d9081e1728a7e840b1cc4475416982d229fa101c29514fd08061348a7e831b063453f41fb8e1a29fa0f1c6e914fd076e3648a7e825f1cc409741cb839629fa0ecc73119d9074e3668a7e82471cc409141a78e6238520cfc7310f190666398831c83071cc44de417da99629fa0b6c7312a8d05ae8bf8a7e82cf1cc470941618e5a29fa0a8c7311f89053e2818a7e82971cc41cf413f908e29fa094c76314fd04863b08a7e82371d5c53f41158e2a29fa07dc71314fd03d63858a7e81e71a3453f40ef8e2229fa065c67914fd02a633a8a7e814b1cc439440998e621c9a04ac68514fd02263408a7e80f31d7453f405d8e62213a027c73110a1013601a8763020200141a2804d0d12001445b8015006a040405d8497016601842cb80210a4e05740c18aa6809b00543b18005068a121c02692890c660172026c0990149012e01481d5002a12640088c290152069c0f84035806a006c00289a3063100d602e8213101a00d400a84990176001412c804d0236146403f82b1055a012c02785d30eb6203453f82c70cce336c7828cdd029e20f44de85770fce212a026c015101a02cc00281ad07fe112445b85750a4e0574429884f0bda4db201ac0150176121c24b80b3000a00b425a8f210092057403f81ad08ae1124079817d0111005600280150dce00d402681ad00f209cc0f181d2809b00540028a7f009a0b24373827303b218cc0f0863d020200a433381610035013601a80150dce180c02684c7055d0136008809508ae00d400a800505c603dc1ed9093043601343d486e2806b004400a86e7170200d400240b78f5200a201ac8b727b60c6200ac005116e005408080b7025202dc00288b7063200d400886e117020abc02b93da816f00540808005116e01b401a80b7000a0c6445b80cb0a0629fca6e84c3003630fc45b83192742249405881bf075a23bc07c8c130659032e0029061063102fe0b3806d0041005600288b70632057c05b8015035a02fa05cc1bf0aa1005605b80150a06213c0028043916e43d418c4015800a22dc18c803500220d143708b8127b6084c0218015001e01fa05bc0350022001413a80290bbe26245c0814b23a2564c05b809512de0abc18c8057041d02de01480110dc61e5c13a8b8119a2052c120853d1312564c2ef91d1000a21144018345079a22dc5b4830b10c60c62028d0b517ba014407a409d8632001204cc0ef06310256427885100521e7c371406982d60a3a02fc28f00fd0176122826a806b001400bc1b90631001600b8005097e29fc2298035013a09d42ef80b900222e0425591d10dc611943d4879f0f2e30a40fb88510cc6017413981d5022a017a02ec7cd1176094c1398205004207540b640358172001422984bf14fe01740808667006a006c00b82c508d20eb40588853109e162c3c9405d806a017403980691116241a02ec005097e213a01ac005097e213c01a8005012a09ac2f680b904e6201c121800500ba01a44e180210a4e08fa04ac017000a12fc53f8453022a04043338469000a114c25f8a7f0202199c05c8115006a17b400b8cdb04e609ac1f58495090a0e5c7774035802e001425f8a7f08a600d408a81010cce017e23483f51db100d600284bf10a607540398005097e12e4403803501720abc02f890b120e0f6c2d3405f900e022c1c78150806b201c2f680050c7200d402e86d500be270c11f405fa9c22dea00bc095002e02e43248005097212fc229801b00be192c04c827304d6076c316824725121fac16880690401026600280950036174c02f4095800a004405c84bf08a61b8c04e82750f3e09cc0ea845880bf005c05c805f0c35021602d84f680bf20340028199002e02e426e4017800a12fc00b827510a6001425c84bf002e1ae453f865f09ae114c13a801b0406017c10b929d122a25243a3821d0bda045436a862d186a19f440b8525027e1ff43f5823f07221dda02fc01b0e9e250c4a688f520e6245c94e88ef042a459c2bc83f1170e067c07c403f866a02c200bc017000a004405c8989097212fc2298273055e259401f81d508b21fac36e8335071e022a01fc005097e12e405c82af12ca09cc31980170022262432f8453013a02c442985cd007e04540b7860d2982022c1c78094807f09cc15789650c6619f4427808b0fd60e3c84b8c44802f001425f805f0ac60214429803f29f2187c00280110972114c33e87eb0fde1fa499a81fb002e048405b4085800a12fc25c80b900be158c1578965007e18cc22981d502de193400280b9055e12fc42782432126241c9d0805b0041017e0028011017212fc371809d007b0cbc13940058422081c05c820d01720264002800d01a2)) (q (ReplayFast.packedGroup 6 0x143918152805b001401384fd002a00b42998152805b00bc0168005006a052c1c480f6806b0014017802d004e13f427f8015006a01343a8899b000e0d02026c185000a060407885bb005e066401384fd07de20fc81c830b120d00d600f80c30332192c37b8015006a069c04c8751033e08142b481e7053601347d982db066501361df80050592000400d865f0b5223bc08680f90af211d44bb81f7114606dc1d5829902020d442a84035800a0e2418c402f806a009a016c005004e13f427584ff002a11c40e4802d005e012e00a800704b612b2017c0270c9609140a8824d0132090c025835b005e00cc168404b800a13f400a8533009203c2017c005004e13f400a802f0af500d600284fd09d613fc00a81c6805b0914002802709fa0054016839d13ca0412016c259048a0934002802709fa0054325809902a214cc01689e9005f0fa41ad812505a100a6000801505de00a41ee83fd04960bcc31787eb1fd211da014c2ef000200540178e5706260be47ae80291e2900be1778001002a0c14125829d005318bc0144027802a0014013802f0592144a017c02705de53ea014c7eb1fd1009e0008027003602ec00a8005016200a4133800704b22fbc0ea8a6d074a04041b882c71e0610244078efe8053009c32f8005005200d419982c90d7202c46688001003600542388cd7081238e476b8ef50e9e18ac1d7802f1bf225144428673094210341f385d10afa3bb42c78a54806b000400d8015000a11c41308e690592102471c8eff1dea203c1d7802f1bf23c0c44287eb0c5e128411d840d0a52208a014c0270162334400a8005093a122c1a082c919ae10240538ed6804f197c0008015000a00a435c801b006a02c4668804d0716012c1648cd71b02102476b874f004e251433980751dea126c24480a7872e0f9c7764075802a3b5c20484710c560ebc6fc8885094210341f385d10afa3bb41c78a54809b02c400a800508e2096c0038bef03be07545c283a502020dc419182c71bca3bd478181bb026d00d6177803529f6012e00a8005059238e201ac015000a0b242884029802a045a000c2750bbe00a400a80010096041c01a852d14da052437a8222806b09d400a804b020e000401a80290f3e2f64027404b800200d4014804b0c9601343cf82491851013613a85df002a14b41c381f08097000401a801504ea00a42ef8005028a128c14884630f3e07dc03a804b020208bc163815300520bbc13a801508e239a471c8df91de9012e00a802904ea00d42ef8001028a128c232829118521e7c0fb8075000a084c21684fd0592005413a8e6900520bbc406847104a63bfc7808e390d4218240e04001806a005413a802905de203400282c90002012c32580a715ea1e7c0fb807507662314440804d042610b427e8eff039a38e2026caf50052005413a80350002012c325879f009a07da03ac1d5009b04041be80aa809709d42ef862704ea00d400a80010052177c3cf80b7185208ec232840b0945000601a82750bbe00a400a810700960004614846501820524251404b84ea00540838035000a0b24026814b0096210ca9e81f6809b00d413a85df00521c74313879f009d012e32a8653002a09d408b8035000a0b24059802916d2054c18c8cd7116e0c2c4314035802a09d401480350096013413e8075029a0e1c3ff4075802a0014065865102ee08fc02fc1790201013600a8275022e00a45b485df0292075412c8bef094629b414883710749012e01a801504ea045c089802916d233442ef8005009605240ea8bef116e0b6c2518a6d02c21b2c3e8829118520dc4326865102ee0d74026404b806a09d408985df00520014313811b0f5620640e5804b185205dc18c81cf0099012e1268362806b005413a80290bbe041c01a81d50096189c3cb80b702d21e8a025c1d50e0900d600a8275020e044c0148005020200d410880f501de30a40a687ff052229b40f0820708220ba40408218806b001400a8275022e22dc0838029063200d41b18223039e489a01ac02904ea177c00a814917de05844f293da802b001400a80bb0096040401a805f029e0c644f2807b22bd017e002805f00e901f602e80bb01660c644f2835e80bf005403e801b000a012c08082c3035a126405d85eb08ae199c09d815d0286336c2cb87c300bd057611785970f8601fc1478cdf038a18a209dc05d00fb012c014807d08ae04ec46e822e82770054025810100fa115c33380050586121c66d9375063101f60028075802a012c0808035035a02ec123831913ca15ba025c04b00ea050c00288b7027601f40e880148277001418c85ef00fa04b400a804b003602ec0598005116e06fc0af8597021a01840ce82790042062c0cb8527027632ec05887f3120101f6002831900ea005424b80bb0166001461388b704f2018412380210316152c2939153072612f203ac1fd002a02cc05d8061004205740a780050632062c00b89e4809701d4002804b057a06fc4774075802a00a424c81d5092e189c3cf80b70f2e0bbc4068213002200142388075009e01f4123871904a6095c71f84131c7a1a843118227086a24da12bc62b0382220c44388c710c20c0436386a107661452129cef91c6e3bec0e68625070107f61c18014835b22dc002407d8212001203ac015005202cc0ea804b017600140a781ad0226) (q (ReplayFast.packedGroup 6 0x9400480f901ba23bc1e480df042a1c0c0da897510f225dc45180c30aae23dc18d8461097615542a6927101be085407c80dd11de1c0c1e480d701a2030c0ff807700d603fc0808021056e0dec14b8175047204b42d081e4804b002407c8009004a44dc000805b042a1be42ab88ef007a006c3fa8beb0099016e2588031801a00c420080390336015e2df81ea807b00042ab83cf01d607dc3dd804d0bca00f410a404d8a1e003401881a4807b12c40068187015e083a012c009170e009400d80eb03650096483800100122e1c3fa803d11de0f2c2ab81ff17d60854258800d00e6040402d803100122e1c20b81f70b2e23bc1f7802507ca2a1c33880b0807b00245c3945d00e600040048557170e0f2ca2e801903ee013410a81ff0852065401a86f70b2e040402b811900be0d9c1b9832d01620484094907b007a25c202fc00100122e1ca2e801903ee013410a855703fe06541e58429006a1bdc075801b0b4a2e1c196815920d225d484d94e903da0c3202bc00d01060fdc1fa939e809b12c4286853f001a11ac018807300b6039c27b80e3040207a201ad55d0369002600080090a760004004811f29ba000400480350a8655ac061804d01ba08cc1e48703036a25dc47b811f03fe13848aa404d800200240ee40358002002401a80df0a7500d62588009001a00c401a40398802062a01ac001023e015c29d4009806a00242588039001a241c0ff807309da020c1fb804b87ea3b5a01cc035155a00d400480e104fe036c06a84b1035e241c08781ff12c6243c83981b50dee244c48d891f11ae00e40fb80eb09ee006c03980b102020eb42c040398b0a1eec4c1801b079e041c32f87dd0fc600ac3bc837d028209c434a80bf0201002601a8009035e11ba01ac10b006a00e425880df270600c40258963121e06f4839804d00af016c0c9404d894e040c4a783c90dee06d2025c0df096203f42df846b179900e6004803903fe12ca01cc0090462087c01a803921c6002401a821f046200e48af815f01d100e60008963121e41cc1e4808f037a0d5c8308353007249fc2d585bf0d6a068c00d818d12a2001c07595052b4e299a01ad0610002002401a80df0462087c1e480d1015a0d4c01c81ff01d100e63df833f064217bc2e484ed0b06258c349921b0c1e244448985a30fe61fdc0c0801b11e2247c45780eb022207dc203802b123a11f201ac00100120034258850f0462438c1a9915f0f7e057c0644009801206f448381b90059002600480c3006a07fa004c4db08c217240ff8963121e2444489907311e2247c4748039009611fc2408405080e1ae408c858304e601cc033805b21fa04040c9865f0cd20a040d781f70036026c526927f0a0a0024138404b83fe258c48988e9123e244483184290b06136c2e4807300ce016c87e843f096e04040c9840508f60a040d7801b0136293440a8505093d00e62c1800d0146258c48988e9122223c448788f509da172423091bf09021bdc35c89a9020d000e00080b1079e03ac02a823d000500d6115831a805b040c4d98346804b0adc0224015875613c2004c9ab0411001608a82030f92530a000c09d005a00140258001002a001c5c2838c800b000401686008003000400a802d041900060028319000200240a1805d0f86424a004c005006a0b2408088b70012018c97880248013002400a81650009009601a8101002a00b408b86d5004a195400f80a4804b00240d88024806b00b400a81170002017441c814303420664002804d02a613f4299801f00ca01c41d58025007200d2026c0050592000402e8839005e066400a8319116e335c030818302be01b41c486f30aee132c02b40398dce025c38c8525200100d604680f0805b0134004802d007202cc05d80050632309c1e980350f46088c4dd915e806b00e400a8005063200d428380bb07a60604003825914da0e9402f83232a0a028202fc039000a0c6445b80b30176309c016883d000241f4426404d802a001401a8507005a00e405980bb0632309c15580cd000e2fbc0cd4035806a00e605980bb013a309c7ca4035805a0004017c83d00b900b600080b30012005400281070dce141c36a8027005a0b240fa81ad030600bc034805d106e123401a9497032e03c201ac0150012041c2838005005a000403e402f802a0024083850700020174403808a805b002400a81070a0e00040a1805d0f86530a012c0090002005401283ab028500a60dd80fe804f17b402e4009800a0c6401385070052009c00a8009047e18cc3b38181009a455c01c843302fa310c12c802f05d60e92014c02702360024013850704e6000400a91570ae210cc849884d0fd6175c6214009804e0134004803900020054283820d14da00a412c838929a207ec426821b13ed00a60168027000a013400480810a0e00041998029049a02c401a80a9031d00e60c085ef00020054003820d0682122c24e824d165202a401a4009809a00b40c08027002a18cc044862f0c5a025431881310bae0b4453684ad007200240008015000a031442682ff00bd0136013811a805b009c016811b0b5a009c1128177009a074c017404d804e089427480010c2200d642680c7212500b6013811b004e08942748177000200b4426402f988a0d92016c1810bde424c2b387c91841009e017802d004e00d4000805c806b) (ReplayFast.packedGroup 6 0x7fa030c0a5008653740274043837a0012007c00f02be05ca00fc80d003d005e0df8016807f0a443bc87eb00f607da00bc017063223bc01f8005116e165c0af8043033a05ec13c812d07a60cb41ed80f9001201ac02a92ab12e633d40864043916e00fc2cb819d07a6040445b815f007e165c030832d174202e4ac2403f8086001a017c2cd007d000e0178002804f009c00140c1842e000a05fc1c3000502f61278002817705bc00140018006000412040b7819e000a01dc03b000502ce10e8002815b08bc001405580020152055c34f000502a60008232814f00040768002814b000429d40a3800600041b040a18006000412e40598002016204fc2bb000502760008b50813326e40014097825e000a04ad4bf0005024e5c680028123279c001408f98ea000a046c1d90005022e8ce800281134ec400140838246000a040d10b000501fe453800280fb00040b6800280a7014c001407ba946000a03cd327000501d6001800102cd01c63f2800280df4ed4001406da1e6000a035cff9000501a6001800125ad019e7dd800280cb052c00140638cca000a030c2c90005017e162800280bb1bec001405b8d7e000a028c001203e000a027c001077901362778002809313cc00140398002150a01bc0010bc100d633380028053198c001401f8286000a00ec6fd000500563a6800280170afc001400980ba000a003c04f0005001600085568007001c45b8001000e002c0ad805b003a0af400280030012040407981f7109a00540ed81e30126016200ac1d501620ddc76b40098002001c005815b00b6007415e8007042609dc03c811b1e024c440c3929f00fe01246db40038002001c005815b06320074028800501f20f2415e80090162000c080837300be07dc33482b91dde0f4c19640038002001c005815b00b6007415e840900020024058806d00b6001c005815b0632057c00e8051000a03e41e48557057a09dc1d6801b10023bb41d0800324e202f2004c001000e002c0ad805b003a0af40288015003e0cb4004836b1dad002600080070016056c00e8051000a03e41e480630011007e036806100b6001c0058319003a014400280f9079200244cb8c3f0071005600080070016056c00e8051000a03e41e48009020200541be8062802b000402d80070016056c18c801d00a2001407c83c9002a0cb41e98f48802b000408080070016056c02d801d04ee0cf40f793131d25002e000805b003a014400280f90aae001c01a84df042a007c014804d002a0cb400583e1003609e408081ab028e2e1c058815f23aa0d0a005c00100a20054196804d0052155c003803509be085400f805b02d617ac00e82bd04ee00142748549044a05dc0fb8101286614f40d585510a4a2e1c0af85770fa601bc00580b129f6027a005c10103ee197c6b7822d2b122244005895d00550056000804d005201442ab8007006a137c10a801f00b605ac2f58163002a08940bb8a4b2a3614f200ac00100b601442ab8007006a137c10a8029009a005400f800507c2213200ac00102c6007c2f580eb09d200543e38971006e0a24260899480530144003830b005100d6000806500a200d410a801f00b605ac00383190bde007415e8277000a335c42688b70616057c1f085770a9208940bb8a4b0202082c2a88e8480cb014401a8215003e001c1d58015006e042400e8277000e0af4028805b0632335c2f7810100f615dc3c787c7065a15441b38e92806b000400e8051000a03e41e48557006a001a02dc001003a014400280f90792155c00384d700b6055410a80358e0606242a9803480b7001c45b800100b6001c26484d700c700040fb80eb003601442ab800501f2001c18c815f23aa018c1d6805f0a5e0dcc086907d01220402031c0070632057c0fb8597003a09dc00280b120fa4c64145819d006602f43e38bd080bf00042cb8051000a03e4075801b0fea155c21c801d0792001c15e83ad07f6233446788d120e6418c474927f0bce4174196854f0aa61de4187897080b7000400384c9003a014400280f90792162402d810d0a42017c8b183b500361fcc2ee81ab170e22dc0af90f9097a457a02fc001003a014400280f90792155c0038975123e004402685910632057c02f91e50ef2568cac4801b272602c202fc37721a202c202dc05b0002014400280f90aae00741e482cb080e173c26b80e501b2001c15e83b5036a168c3fc87f70e02017c48c843d12062474479405f80221e0c3c2892711920ecc29a405b8002014400280f90aae001c4b989750ce6247c4748919241a11e42218779025a012e11b80b0808b012c204401d803a0144477401d802e001a002c005003a0112028c1bf000d013645b8006803b001c49280fb07b6201c00e8050808b0c64003c001000e011409f811303ee006c09384170b960b7c483858503fe01cc4b184ed0202244c1be866911d2428482a4045800e00f61ed83ee804b3bd41fb8530801300042ab8215032a10a43818034800f000402d804d001200f45c38557004a030c024805f00e600640fb8045021e03840698215004213dc1aa80e3021a001c4d5813d11650116000800901f200f45c3805f00e6040400c81f701d6006c3fa8025009201341e5855717d60adc10a80d509ee0114058405f807a241a02dc03d04410136004803d170e07fca2e403d8002)))) (q (q (ReplayFast.packedGroup 5 0x2e1c02780570b06244c48f801b03ee00a40158271016e29340108045008604b43bc80130161006e0018843000600045c3804f00ae243c47a80a1002e026c012846f001200449558a4d004201140968779007e07cc13f801b00ba00d4025403f8006013c0008b8700ae243c47a809b004a11bc00480112556293400b80e1007e0152000c01702be457c9c790f501be013c0518065016600041d4403f80060024008801f00ae244c474891f001a017c1408099012a016477b86f70d72109c01f84d4809f005c0ff403d88a2002200cc019007a51740d788ef009e0cb41e883ee809f06cc10a8017007603e402781fe807b0064a2d801700aa06440d78003001609dc00b8139042a007401e828103fd006600c945c80ab01cc0804035806a027c4a1894d20e623b4417855300a9006600180090022005c228801903ee4aac0d7810d003e0184080805f0a6a0fd476a4061802e01ca02dc84303ed00ee4218002805b23d4061803a800b00b4002401b84c60012001c0030035016620f800480af258c002405581260012028c08f0009013e0458004809b020c002404984aa0012022c9ef0009010e9e08004807b01c4002403b80de0012018d12f0009009e93b8004804b019c0024021a2d2001200fc407000900362e480048013005c0018005001a013400d801f00aa00942038021149a4aac4838073001100860138030801b009c07e85bf03f200349ed80208073017c01bc0770201009e00f80df01c207e4001800503e6002c00d8229020200245c385c90132210c02e809a804302d405789072706008402b8bcc803f0014013810100be0c7c0c88907003e07fa013c31f004e02bc0c88059120d009e18f8191001a03840fc81af0182001400fc04d0089002608080ad000a013402f80351df9000e002805b004e0c04406803b00fa1aac3168069000600dc01c4003806e009c4068003001200dc013801f07f20014005805f009a01240db8bac8077203401b8027000700ec00183ee8073102405580a2806f005c01b4009901a0fbc1ec8008806f001401c805b0602203401b80510d5a01d408c8403071608d405d4039807207e4002880d00b6009c180803700a21ab400f8039120e02fc3bc808912da245c482896312320434694811900e626ac1c54037800a016c180801f0072203431a862d017e241a013c3f5101a00f41d680b1002e009c00f8039120e0fdc0428d291996090c0c280af006e1aa4053403d800a016c1804039901a00f4004400f806a1102002c017014a010c027815f001e018406b80050b2204ac0bd4005814a018406e80a901be00e400e8043009e030c002809d0506) (ReplayFast.packedGroup 4 0x641bf87fb003e043400a8ed4803f0004001837f0bba421c29683d70d7200a40364015800200ec09981f7002e006400f803d042a005447780331115005600e801500c600da010c0010076003c19681f7002e006c010837f1bc100860008133065a07dc01088bd12aa01e4040803680430004096877903ee1ef40ab837f06960944017401b80060f040bf400f800a241c00780130a460302007c001037a003c0438008801f000400187fb23221bdc00c803b026607dc10a80150052003c01b401580020dfc00a8943128e23d448f91470061003e00180050002006401d81f706fe04cc3fd805f120e018c00791908033135c00480a2801f1bdc00a8943129a251c47a891711da247c01387e30aa6003c018803d0429005e0028906802706f4000400582e200060008017002600f400d80ff06ae0014081800d009a0064136802103ee17c45ee802d121d0086001800101fe005c009803d06ae006c42180048037000c0008019134609b2009c00300020064136801300020064136801701fe015c48788f500360d1c012835701be41cc03590e3180d006e001805b000203fc02b89151292244c48f8583003209b43ea80290056301c00d8347011a1bdc024805106ae1564081401b80060004026801904da01fc009c9a30205000600c80030002)) (q (ReplayFast.packedGroup 3 0xf8c483400b800206f400180010076002c05e87c90f9a1ee4004800f03ee0dfc19680c10c2e055c00880530cbe4ebc4aa88bd069a07b415a81a901ba2e1a005c0090016003c00c803b03ee0054014801b000200a437b837f001a26c4024811d0e460d4a00dc0010012003c01d81f706fe04cc19680c102ae1ef4008802b12aa22f41a582cd0b25005601c800880230f0c00d8b86801300040de8001001e00ec0fb837f065a055c3de801700360024a7a8955117a0d2c16683e88013003c1968017003600640108015002201040048eed1116085441e88ef003a3c0200ac0030002008401d800f065a07dc09987790f7a) (q (ReplayFast.packedGroup 2 0x6ec0028001000606f4003800b0012241c253813501ca2e8c69c8181012e055c3df83c5018223bc417809112ea25dc84d88a316f20d3445f82cd03da040416c835912a208e41268297184a030c0588bcd05f20b3c01180b503ae011c6ae40078012001a005d061002d002600081bb000a002400580130182) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32455 : (runProg 6 (evenMask 217) (s32455,get4 s32455 0) p32455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h32 h68 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3141 93) 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R Z4700 u112 112),Z979,Z979⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7255 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u68 Z191 68),Z3491,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1153,(R Z4918 u78 78),Z1153,Z1153⟩,⟨Z1967,Z6222,Z1967,Z1967⟩,⟨Z2665,(R Z7504 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z357,Z3710,Z357,Z357⟩,⟨Z1316,(R (R Z5098 u22 22) u78 78),Z1316,Z1316⟩,⟨Z2076,(R Z6538 u92 92),Z2076,Z2076⟩,⟨Z2805,(R Z7675 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3979 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5203 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2246 43),(R Z6976 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2959,Z7812,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u128 Z3199 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1000,(R Z4761 u78 78),Z1000,Z1000⟩,⟨Z1780,(R Z5808 u112 112),Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z7409,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3539,Z244,Z244⟩,⟨Z1189,Z4999,Z1189,Z1189⟩,⟨Z1989,Z6332,Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z7552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1340,(R Z5118 u78 78),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6590,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2832,Z7702,Z2832,Z2832⟩⟩,⟨⟨(R Z775 u80 80),(R Z4127 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1515 93),(R Z5303 u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2307 45),Z7029,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4810 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R Z1862 u4 4),(R Z5863 u112 112),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨Z2574,(R Z7432 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z298 u78 78),Z3577,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1211,(R Z5060 u78 78),Z1211,Z1211⟩,⟨Z2029,Z6390,Z2029,Z2029⟩,⟨(R Z2756 u22 22),(R (R Z7633 u88 88) u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z499,Z3825,Z499,Z499⟩,⟨Z1362,(R Z5158 u78 78),Z1362,Z1362⟩,⟨Z2201,Z6666,Z2201,Z2201⟩,⟨Z2853,(R Z7737 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4188 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1577 32),(R Z5392 u112 112),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2327 109),(R Z7131 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3328,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1131,(R Z4895 u112 112),Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z6138,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2637,Z7455,Z2637,Z2637⟩⟩,⟨⟨Z336,Z3637,Z336,Z336⟩,⟨(R u93 Z1286 93),(R Z5080 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2054,(R Z6482 u88 88),Z2054,Z2054⟩,⟨Z2776,(R Z7652 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z547 107),Z3864,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,(R Z5175 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6936 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2880 128),(R Z7760 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z927,(R Z4496 u112 112),Z927,Z927⟩,⟨Z1617,(R Z5484 u22 22),Z1617,Z1617⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7228 u88 88) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 (R u93 Z3150 93) 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z983 u81 81),Z4732,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R Z5638 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z7281,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1157,Z4939,Z1157,Z1157⟩,⟨Z1975,Z6300,Z1975,Z1975⟩,⟨Z2669,(R Z7509 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z367 16),Z3719,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1320,(R Z5102 u78 78),Z1320,Z1320⟩,⟨Z2082,(R Z6548 u92 92),Z2082,Z2082⟩,⟨Z2816,(R Z7680 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z683 16),(R Z4031 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1497 93),(R Z5221 u22 22),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2250 43),Z6987,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,Z7835,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1010 u4 4),(R Z4765 u78 78),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u43 Z1789 43),(R Z5828 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z7417,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3545,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨Z1993,Z6342,Z1993,Z1993⟩,⟨(R u113 Z2712 113),Z7581,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,(R Z5123 u78 78),Z1350,Z1350⟩,⟨Z2155,Z6610,Z2155,Z2155⟩,⟨Z2836,Z7716,Z2836,Z2836⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4156 u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1519,Z5310,Z1519,Z1519⟩,⟨(R u109 Z2314 109),(R Z7083 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2990⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 Z3301 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1072,Z4835,Z1072,Z1072⟩,⟨(R u68 Z1870 68),Z6034,(R u68 Z1870 68),(R u68 Z1870 68)⟩,⟨(R u49 Z2588 49),Z7437,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z3604,Z310,Z310⟩,⟨(R u32 Z1221 32),(R Z5066 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2038,(R Z6450 u88 88),Z2038,Z2038⟩,⟨(R Z2760 u22 22),(R Z7638 u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z506 u78 78),Z3829,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1382,(R Z5162 u78 78),Z1382,Z1382⟩,⟨Z2205,Z6690,Z2205,Z2205⟩,⟨(R Z2862 u64 64),(R Z7742 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z883,(R Z4296 u112 112),Z883,Z883⟩,⟨(R u32 Z1581 32),Z5404,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 Z2331 45),Z7164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3375,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1141,(R Z4904 u78 78),Z1141,Z1141⟩,⟨(R u109 Z1930 109),Z6174,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,Z7468,Z2648,Z2648⟩⟩,⟨⟨Z343,Z3654,Z343,Z343⟩,⟨(R u93 Z1293 93),(R Z5084 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2058,Z6498,Z2058,Z2058⟩,⟨Z2780,(R Z7656 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z556 107),Z3875,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1419 32),(R Z5179 u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u107 Z2234 107),Z6941,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2908 49),(R Z7766 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z933 u81 81),Z4596,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1627 32),(R Z5496 u22 22),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7234 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u81 81),(R Z4751 u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1769,(R Z5646 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z7287,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3512,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1161,(R (R Z4961 u22 22) u112 112),Z1161,Z1161⟩,⟨Z1981,(R Z6310 u92 92),Z1981,Z1981⟩,⟨Z2674,(R Z7523 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R Z376 u4 4),Z3759,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1324,(R Z5108 u78 78),Z1324,Z1324⟩,⟨Z2091,(R Z6558 u92 92),Z2091,Z2091⟩,⟨Z2820,(R Z7689 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,⟨(R u93 Z1504 93),(R Z5280 u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2272 107),(R Z6995 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2975⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3237,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1019,Z4776,Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z5843 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z7423 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3553,Z277,Z277⟩,⟨(R Z1197 u88 88),Z5044,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2006,(R Z6362 u92 92),Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z7590 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,⟨(R Z1354 u92 92),(R Z5131 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2177,Z6630,Z2177,Z2177⟩,⟨Z2840,Z7724,Z2840,Z2840⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4164 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1538,(R Z5347 u112 112),Z1538,Z1538⟩,⟨(R u109 Z2319 109),(R (R Z7108 u88 88) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2995⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4876,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1877,Z6066,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7444 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3616,Z328,Z328⟩,⟨Z1258,(R Z5070 u78 78),Z1258,Z1258⟩,⟨Z2046,(R Z6460 u88 88),Z2046,Z2046⟩,⟨Z2768,(R (R Z7643 u88 88) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z510 u78 78),Z3847,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,(R Z5166 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z6891 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z7750 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z907,Z4376,Z907,Z907⟩,⟨(R u93 Z1609 93),(R Z5410 u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2335 45),Z7193,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3388,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1145 u88 88),(R Z4908 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z6194 u92 92),Z1943,Z1943⟩,⟨Z2653,Z7476,Z2653,Z2653⟩⟩,⟨⟨Z347,Z3672,Z347,Z347⟩,⟨Z1308,(R (R Z5088 u22 22) u78 78),Z1308,Z1308⟩,⟨Z2062,Z6512,Z2062,Z2062⟩,⟨Z2784,(R Z7663 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1423,(R (R Z5184 u78 78) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2238 107),Z6952,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),Z7776,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z954,Z4624,Z954,Z954⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5516 u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2456 u64 64),Z7239,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3185 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z4755 u78 78),Z993,Z993⟩,⟨Z1775,(R Z5699 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z7401 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1173,Z4979,Z1173,Z1173⟩,⟨Z1985,Z6322,Z1985,Z1985⟩,⟨Z2678,(R Z7529 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z392 68),Z3763,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1330,(R Z5112 u78 78),Z1330,Z1330⟩,⟨(R Z2099 u112 112),Z6574,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2827,(R Z7693 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z767,Z4108,Z767,Z767⟩,⟨(R u93 Z1509 93),(R Z5293 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2294 u112 112),Z7017,(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3242 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z4794 u112 112),Z1042,Z1042⟩,⟨Z1837,(R Z5853 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z7428 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3560,Z289,Z289⟩,⟨Z1207,(R Z5050 u112 112),Z1207,Z1207⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨Z2734,Z7602,Z2734,Z2734⟩⟩,⟨⟨Z485,Z3816,Z485,Z485⟩,⟨Z1358,(R Z5135 u78 78),Z1358,Z1358⟩,⟨Z2197,Z6646,Z2197,Z2197⟩,⟨Z2846,(R Z7733 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (R Z4172 u78 78) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u93 Z1554 93),(R Z5358 u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2323 109),(R Z7113 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,Z4885,Z1127,Z1127⟩,⟨(R u68 Z1882 68),Z6110,(R u68 Z1882 68),(R u68 Z1882 68)⟩,⟨(R u113 Z2616 113),(R Z7448 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3620,Z332,Z332⟩,⟨(R Z1279 u29 29),(R Z5074 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2050,(R Z6472 u88 88),Z2050,Z2050⟩,⟨Z2772,(R (R Z7647 u88 88) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z531 43),Z3860,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1408 u92 92),(R Z5171 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6905 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z7755 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z922,Z4408,Z922,Z922⟩,⟨(R u93 Z1613 93),(R (R Z5438 u22 22) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 Z2339 45),Z7200,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3434,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1149,(R Z4914 u78 78),Z1149,Z1149⟩,⟨Z1961,Z6210,Z1961,Z1961⟩,⟨Z2661,Z7486,Z2661,Z2661⟩⟩,⟨⟨Z351,Z3686,Z351,Z351⟩,⟨Z1312,(R (R Z5094 u22 22) u78 78),Z1312,Z1312⟩,⟨Z2066,Z6526,Z2066,Z2066⟩,⟨Z2795,(R Z7669 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u68 Z606 68),Z3885,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1428,(R Z5189 u78 78),Z1428,Z1428⟩,⟨Z2242,(R (R Z6972 u88 88) u92 92),Z2242,Z2242⟩,⟨Z2946,Z7788,Z2946,Z2946⟩⟩,⟨⟨Z967,Z4648,Z967,Z967⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5577 u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u49 Z2495 49),(R Z7248 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3143 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R Z4704 u112 112),Z980,Z980⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5595,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z7257,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u68 Z192 68),Z3493,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1154,(R Z4919 u78 78),Z1154,Z1154⟩,⟨Z1970,Z6226,Z1970,Z1970⟩,⟨Z2666,(R Z7505 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u16 Z361 16),Z3712,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1317,(R (R Z5099 u22 22) u78 78),Z1317,Z1317⟩,⟨Z2078,(R Z6540 u92 92),Z2078,Z2078⟩,⟨Z2807,(R Z7676 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3980 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5208 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2247 43),(R Z6982 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,Z7819,Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z35,Z3202,Z35,Z35⟩,⟨Z1002,(R Z4762 u78 78),Z1002,Z1002⟩,⟨Z1781,(R Z5809 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z7412,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨Z1190,Z5021,Z1190,Z1190⟩,⟨Z1990,Z6334,Z1990,Z1990⟩,⟨(R u49 Z2688 49),Z7554,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5119 u78 78),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6594,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2833,Z7703,Z2833,Z2833⟩⟩,⟨⟨Z776,(R (R Z4132 u22 22) u78 78),Z776,Z776⟩,⟨(R u93 Z1516 93),(R Z5304 u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2309 45),(R Z7070 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3291 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1068 u29 29),Z4814,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1863 u4 4),(R Z5865 u112 112),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2575,(R Z7434 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3579,Z300,Z300⟩,⟨(R u32 Z1218 32),(R Z5061 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2032,Z6394,Z2032,Z2032⟩,⟨(R Z2757 u22 22),(R Z7634 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z500,Z3826,Z500,Z500⟩,⟨Z1365,(R Z5159 u78 78),Z1365,Z1365⟩,⟨Z2202,Z6674,Z2202,Z2202⟩,⟨Z2856,(R Z7738 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4233 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1578 32),Z5393,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2328 109),Z7139,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3337,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1138,(R Z4896 u112 112),Z1138,Z1138⟩,⟨(R u109 Z1918 109),Z6142,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,Z7456,Z2645,Z2645⟩⟩,⟨⟨Z340,Z3639,Z340,Z340⟩,⟨(R u93 Z1287 93),(R Z5081 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2055,(R Z6486 u88 88),Z2055,Z2055⟩,⟨Z2777,(R Z7653 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z548 107),Z3866,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 Z1414 32),(R Z5176 u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2230 107),Z6937,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z2883 128),(R Z7761 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z928,Z4508,Z928,Z928⟩,⟨Z1618,(R Z5485 u22 22),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7229 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u81 81),(R Z4733 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,(R Z5643 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z7283,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3500,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1158,Z4940,Z1158,Z1158⟩,⟨Z1976,(R Z6304 u88 88),Z1976,Z1976⟩,⟨Z2671,(R Z7512 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u16 Z368 16),Z3722,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1321,(R Z5103 u78 78),Z1321,Z1321⟩,⟨Z2085,(R Z6550 u92 92),Z2085,Z2085⟩,⟨Z2817,(R Z7682 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z685 16),(R Z4032 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1498 93),(R Z5230 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2252 43),Z6990,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2970,Z7837,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3234 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,(R Z4766 u78 78),Z1011,Z1011⟩,⟨(R u107 Z1815 107),(R Z5829 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z7418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3546,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1194,(R Z5031 u112 112),Z1194,Z1194⟩,⟨Z1994,Z6344,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z7583,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1351,(R Z5125 u78 78),Z1351,Z1351⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,⟨Z2837,Z7718,Z2837,Z2837⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4160 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1531 32),(R (R Z5322 u22 22) u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2315 109),Z7086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2991⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 (R Z3312 u96 96) 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1076 93),Z4836,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1873 68),Z6044,(R u68 Z1873 68),(R u68 Z1873 68)⟩,⟨(R u113 Z2602 113),Z7438,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z3613,Z320,Z320⟩,⟨(R Z1224 u22 22),(R Z5067 u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2041,(R (R Z6454 u88 88) u92 92),Z2041,Z2041⟩,⟨Z2762,(R Z7639 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z507 u78 78),Z3830,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R Z5163 u78 78),Z1383,Z1383⟩,⟨Z2206,Z6694,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R Z7744 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z904 u22 22),Z4312,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u32 Z1582 32),Z5405,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2332 45),(R Z7190 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3378,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1142 u88 88),(R Z4905 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1931 109),Z6178,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2649,Z7471,Z2649,Z2649⟩⟩,⟨⟨Z344,Z3656,Z344,Z344⟩,⟨(R u93 Z1299 93),(R Z5085 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2059,Z6502,Z2059,Z2059⟩,⟨Z2781,(R Z7657 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z557 107),Z3876,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1420 32),(R Z5181 u78 78),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 Z2235 107),Z6943,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2911 49),Z7770,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z934 u81 81),Z4600,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R Z5500 u22 22) u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7235 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z4752 u78 78),Z989,Z989⟩,⟨Z1771,(R Z5688 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z7288,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3517,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z4962 u22 22),Z1164,Z1164⟩,⟨Z1982,(R Z6312 u92 92),Z1982,Z1982⟩,⟨Z2675,(R Z7525 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z380 68),Z3760,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1325,(R Z5109 u78 78),Z1325,Z1325⟩,⟨Z2094,(R Z6562 u92 92),Z2094,Z2094⟩,⟨Z2821,(R Z7690 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z750,Z4088,Z750,Z750⟩,⟨(R u93 Z1505 93),Z5281,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2276 107),(R Z6996 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2976⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3238 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1025 68),(R Z4779 u112 112),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u107 Z1828 107),(R Z5844 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3555,Z283,Z283⟩,⟨(R Z1198 u88 88),(R Z5047 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2017,(R Z6364 u92 92),Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z7592 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z3811,Z478,Z478⟩,⟨(R Z1355 u92 92),(R Z5132 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2178,Z6634,Z2178,Z2178⟩,⟨Z2841,Z7725,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z790 16),(R Z4168 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1544 u22 22) u29 29),Z5349,(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u109 Z2320 109),(R Z7109 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4878 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u68 Z1878 68),Z6074,(R u68 Z1878 68),(R u68 Z1878 68)⟩,⟨(R u113 Z2612 113),(R Z7445 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z3617,Z329,Z329⟩,⟨(R Z1275 u29 29),(R Z5071 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2047,(R Z6462 u88 88),Z2047,Z2047⟩,⟨Z2769,(R (R Z7644 u88 88) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z511 u78 78),Z3854,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,(R (R Z5167 u78 78) u112 112),Z1399,Z1399⟩,⟨(R u43 Z2222 43),Z6898,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2868 128),(R Z7751 u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z908 u22 22),Z4388,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u93 Z1610 93),(R Z5411 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2336 45),Z7194,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3395,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1146,(R Z4909 u78 78),Z1146,Z1146⟩,⟨Z1955,Z6198,Z1955,Z1955⟩,⟨Z2654,Z7477,Z2654,Z2654⟩⟩,⟨⟨Z348,Z3675,Z348,Z348⟩,⟨Z1309,(R (R Z5089 u22 22) u78 78),Z1309,Z1309⟩,⟨Z2063,Z6514,Z2063,Z2063⟩,⟨Z2785,(R Z7664 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z577 16),Z3882,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u32 Z1424 32),(R (R Z5185 u78 78) u112 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2239 107),Z6956,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),Z7782,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z958,(R Z4632 u112 112),Z958,Z958⟩,⟨(R u32 Z1636 32),(R Z5527 u112 112),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2490 49),Z7240,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3186 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,(R Z4756 u78 78),Z994,Z994⟩,⟨Z1776,(R Z5700 u112 112),Z1776,Z1776⟩,⟨(R u49 Z2524 49),Z7402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1185,(R Z4986 u112 112),Z1185,Z1185⟩,⟨Z1986,Z6326,Z1986,Z1986⟩,⟨Z2679,Z7534,Z2679,Z2679⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3764,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1333,(R Z5113 u78 78),Z1333,Z1333⟩,⟨(R Z2100 u112 112),Z6578,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2828,(R Z7694 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z772 u80 80),Z4116,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1510 93),(R Z5298 u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2299 45),Z7022,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3244 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1063 u22 22) u29 29),Z4797,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1849,(R Z5854 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z7429 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3564,Z292,Z292⟩,⟨Z1208,(R Z5057 u78 78),Z1208,Z1208⟩,⟨Z2022,Z6378,Z2022,Z2022⟩,⟨Z2736,Z7613,Z2736,Z2736⟩⟩,⟨⟨Z488,Z3817,Z488,Z488⟩,⟨(R Z1359 u92 92),(R Z5136 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨Z2847,(R Z7734 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4176 u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1563,Z5360,Z1563,Z1563⟩,⟨(R u109 Z2324 109),(R Z7114 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3322,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z4889 u112 112),Z1128,Z1128⟩,⟨(R u68 Z1883 68),Z6112,(R u68 Z1883 68),(R u68 Z1883 68)⟩,⟨(R u113 Z2617 113),(R Z7449 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3632,Z333,Z333⟩,⟨(R u93 Z1281 93),(R Z5075 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2051,(R Z6474 u88 88),Z2051,Z2051⟩,⟨Z2773,(R (R Z7648 u88 88) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z532 43),Z3861,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1409 u92 92),(R Z5172 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z6933,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z2874 128),(R Z7756 u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨(R u93 Z1614 93),(R (R Z5449 u22 22) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2360 109),Z7206,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3072⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3460,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1150,(R Z4915 u78 78),Z1150,Z1150⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨Z2662,Z7492,Z2662,Z2662⟩⟩,⟨⟨Z352,Z3688,Z352,Z352⟩,⟨Z1313,(R (R Z5095 u22 22) u78 78),Z1313,Z1313⟩,⟨Z2067,Z6528,Z2067,Z2067⟩,⟨Z2796,(R Z7670 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3886,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 Z1430 32),(R Z5190 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u43 Z2243 43),(R Z6973 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,Z7789,Z2949,Z2949⟩⟩,⟨⟨Z969,(R Z4656 u112 112),Z969,Z969⟩,⟨(R (R u32 Z1647 32) u64 64),(R Z5578 u112 112),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7249 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3145 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z981,(R Z4708 u112 112),Z981,Z981⟩,⟨Z1731,(R Z5627 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z7260,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u68 Z193 68),Z3495,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1155,(R Z4920 u78 78),Z1155,Z1155⟩,⟨Z1972,Z6294,Z1972,Z1972⟩,⟨Z2667,(R Z7506 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u16 Z362 16),Z3713,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1318,(R (R Z5100 u22 22) u78 78),Z1318,Z1318⟩,⟨Z2079,(R Z6542 u92 92),Z2079,Z2079⟩,⟨Z2809,(R Z7678 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3984,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5210 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2248 43),Z6985,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2962,Z7833,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3209,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z4763 u78 78) u112 112),Z1004,Z1004⟩,⟨Z1782,(R Z5818 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z7413 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3542,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1191,Z5022,Z1191,Z1191⟩,⟨Z1991,Z6338,Z1991,Z1991⟩,⟨(R u49 Z2694 49),(R Z7569 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5120 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6602,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,Z7713,Z2834,Z2834⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4136 u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1517 93),(R Z5305 u112 112),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2311 45),Z7071,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2988⟩⟩,⟨⟨⟨Z88,(R u128 Z3292 128),Z88,Z88⟩,⟨(R u93 Z1070 93),(R Z4821 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,(R Z5866 u112 112),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7435,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3601,Z308,Z308⟩,⟨(R u32 Z1219 32),(R Z5064 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2034,(R Z6402 u88 88),Z2034,Z2034⟩,⟨(R Z2758 u22 22),(R Z7636 u88 88),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z501,Z3827,Z501,Z501⟩,⟨Z1371,(R (R Z5160 u78 78) u112 112),Z1371,Z1371⟩,⟨Z2203,Z6678,Z2203,Z2203⟩,⟨Z2859,(R Z7739 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4235 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1579 32),Z5395,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z7140,Z2329,Z2329⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3372,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1139,(R Z4897 u112 112),Z1139,Z1139⟩,⟨(R u109 Z1924 109),Z6148,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,Z7458,Z2646,Z2646⟩⟩,⟨⟨Z341,Z3641,Z341,Z341⟩,⟨Z1290,(R Z5082 u78 78),Z1290,Z1290⟩,⟨Z2056,(R Z6494 u92 92),Z2056,Z2056⟩,⟨Z2778,(R Z7654 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z551 107),Z3868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1417,(R Z5177 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2232 107),Z6939,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2889 u88 88),(R Z7763 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z930 u81 81),Z4512,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1623 u96 96),(R (R Z5489 u22 22) u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7232 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u81 81),Z4734,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,(R Z5644 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z7284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1159,(R Z4947 u112 112),Z1159,Z1159⟩,⟨Z1979,Z6306,Z1979,Z1979⟩,⟨Z2672,Z7517,Z2672,Z2672⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨Z1322,(R Z5106 u78 78),Z1322,Z1322⟩,⟨Z2087,(R Z6552 u92 92),Z2087,Z2087⟩,⟨Z2818,(R Z7683 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z687 16),(R Z4052 u78 78),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u93 Z1499 93),(R Z5242 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2270 107),(R Z6993 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2972,Z7840,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3235 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1014 u4 4),(R Z4767 u78 78),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u107 Z1818 107),(R Z5830 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z7420,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3547,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1195 u88 88),(R Z5037 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,(R Z6356 u88 88),Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z7586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1352,(R Z5126 u78 78),Z1352,Z1352⟩,⟨Z2175,Z6618,Z2175,Z2175⟩,⟨Z2838,Z7720,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z786 16),(R Z4161 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u32 Z1532 32),(R Z5335 u112 112),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2316 109),(R Z7095 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2993⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1077 93),(R Z4844 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1875,(R Z6054 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7441,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3614,Z321,Z321⟩,⟨Z1254,(R (R Z5068 u78 78) u112 112),Z1254,Z1254⟩,⟨Z2043,(R (R Z6456 u88 88) u92 92),Z2043,Z2043⟩,⟨Z2763,(R Z7640 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z508 u78 78),Z3831,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R Z5164 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z6702,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R Z7748 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z905 u22 22),(R Z4323 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1590,(R Z5408 u112 112),Z1590,Z1590⟩,⟨(R u45 Z2333 45),Z7191,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3380,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1143 u88 88),(R (R Z4906 u22 22) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1936 109),(R Z6186 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2650,Z7474,Z2650,Z2650⟩⟩,⟨⟨Z345,Z3658,Z345,Z345⟩,⟨(R Z1304 u81 81),(R Z5086 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2060,Z6506,Z2060,Z2060⟩,⟨Z2782,(R Z7661 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z558 107),Z3878,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,(R Z5182 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6944,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),Z7771,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,(R Z4604 u112 112),Z936,Z936⟩,⟨(R u32 Z1630 32),(R (R Z5501 u22 22) u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z4753 u22 22) u78 78),Z990,Z990⟩,⟨Z1772,(R Z5693 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7399 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3519,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨Z1983,Z6314,Z1983,Z1983⟩,⟨Z2676,(R Z7526 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z383,Z3761,Z383,Z383⟩,⟨Z1326,(R (R Z5110 u78 78) u112 112),Z1326,Z1326⟩,⟨(R Z2096 u112 112),(R Z6564 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2822,(R Z7691 u92 92),Z2822,Z2822⟩⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,⟨(R u93 Z1506 93),(R Z5287 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2277 107),(R Z6997 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2978⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3239 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1031 68),Z4780,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u107 Z1830 107),(R Z5845 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z7425 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3557,Z285,Z285⟩,⟨(R Z1199 u88 88),(R Z5048 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2018,Z6366,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z7595 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z480,Z3813,Z480,Z480⟩,⟨(R Z1356 u92 92),(R (R Z5133 u78 78) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2180,Z6638,Z2180,Z2180⟩,⟨Z2843,Z7727,Z2843,Z2843⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (R Z4169 u78 78) u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u93 Z1550 93),Z5355,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2321 109),(R Z7111 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),Z4879,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u68 Z1879 68),Z6094,(R u68 Z1879 68),(R u68 Z1879 68)⟩,⟨(R u113 Z2613 113),(R Z7446 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z330,Z3618,Z330,Z330⟩,⟨(R Z1276 u29 29),(R Z5072 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2048,(R Z6466 u88 88),Z2048,Z2048⟩,⟨Z2770,(R (R Z7645 u88 88) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨Z1404,(R Z5168 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z6902,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,(R Z7752 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z920,Z4392,Z920,Z920⟩,⟨(R u93 Z1611 93),(R (R Z5426 u22 22) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2337 45),Z7196,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3415,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1147 u88 88),(R Z4912 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z6202,Z1956,Z1956⟩,⟨Z2659,Z7480,Z2659,Z2659⟩⟩,⟨⟨Z349,Z3680,Z349,Z349⟩,⟨Z1310,(R (R Z5090 u22 22) u78 78),Z1310,Z1310⟩,⟨Z2064,Z6518,Z2064,Z2064⟩,⟨Z2786,(R Z7667 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z589 u4 4),Z3883,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u32 Z1425 32),(R (R Z5186 u78 78) u112 112),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2240 107),Z6964,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),Z7784,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z959,Z4636,Z959,Z959⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5567 u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u49 Z2491 49),Z7242,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3195 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R Z4759 u78 78),Z996,Z996⟩,⟨Z1778,(R Z5701 u112 112),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z7405,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z4988,Z1186,Z1186⟩,⟨Z1987,Z6328,Z1987,Z1987⟩,⟨Z2680,Z7536,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,(R Z5114 u78 78),Z1338,Z1338⟩,⟨(R Z2101 u112 112),Z6582,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2830,(R Z7695 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z773 u80 80),Z4120,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1513 93),Z5300,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2300 45),Z7025,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2984⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3246 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1064 u22 22) u29 29),(R (R Z4808 u22 22) u112 112),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1858,(R Z5855 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z7430 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3572,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u32 Z1209 32),(R (R Z5058 u22 22) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z6382,Z2026,Z2026⟩,⟨Z2745,Z7618,Z2745,Z2745⟩⟩,⟨⟨Z489,Z3820,Z489,Z489⟩,⟨Z1360,(R Z5137 u78 78),Z1360,Z1360⟩,⟨Z2199,Z6658,Z2199,Z2199⟩,⟨Z2850,(R Z7735 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4180 u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5382,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2325 109),(R Z7115 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3324,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z4891,Z1129,Z1129⟩,⟨Z1884,(R Z6130 u92 92),Z1884,Z1884⟩,⟨Z2626,(R Z7450 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z334,Z3633,Z334,Z334⟩,⟨Z1283,(R Z5076 u78 78),Z1283,Z1283⟩,⟨Z2052,(R Z6476 u88 88),Z2052,Z2052⟩,⟨Z2774,(R (R Z7649 u88 88) u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z542 107),Z3862,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),(R (R Z5173 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6934 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z2877 128),(R Z7757 u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨Z1615,(R Z5453 u22 22),Z1615,Z1615⟩,⟨(R u109 Z2361 109),Z7211,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3488,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1151,(R (R Z4916 u78 78) u112 112),Z1151,Z1151⟩,⟨Z1964,Z6214,Z1964,Z1964⟩,⟨Z2663,(R (R Z7502 u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z353,Z3707,Z353,Z353⟩,⟨Z1314,(R (R Z5096 u22 22) u78 78),Z1314,Z1314⟩,⟨Z2068,(R Z6534 u92 92),Z2068,Z2068⟩,⟨Z2797,(R Z7673 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u109 Z657 109),Z3976,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1431 32),(R Z5191 u78 78),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u43 Z2244 43),(R Z6974 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2953,Z7808,Z2953,Z2953⟩⟩,⟨⟨Z970,(R Z4676 u112 112),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5579 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R Z7251 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3147 93) 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,Z4720,Z982,Z982⟩,⟨Z1742,(R Z5633 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z7263,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,⟨Z1156,(R Z4932 u112 112),Z1156,Z1156⟩,⟨Z1973,Z6296,Z1973,Z1973⟩,⟨Z2668,(R Z7507 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z363,Z3716,Z363,Z363⟩,⟨Z1319,(R (R Z5101 u22 22) u78 78),Z1319,Z1319⟩,⟨Z2081,(R Z6546 u92 92),Z2081,Z2081⟩,⟨Z2815,(R Z7679 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z682 16),(R Z4029 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),(R (R Z5217 u22 22) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u43 Z2249 43),Z6986,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2964,Z7834,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1007,(R Z4764 u78 78),Z1007,Z1007⟩,⟨Z1784,Z5819,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z7416,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3543,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1192,(R Z5024 u112 112),Z1192,Z1192⟩,⟨Z1992,Z6340,Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z7578 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5122 u78 78) u112 112),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6606,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2835,Z7715,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z781 16),(R Z4144 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1518 93),(R Z5306 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2313 109),Z7073,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3295 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1071,(R Z4833 u112 112),Z1071,Z1071⟩,⟨(R u68 Z1867 68),(R Z5867 u112 112),(R u68 Z1867 68),(R u68 Z1867 68)⟩,⟨(R u49 Z2579 49),Z7436,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3602,Z309,Z309⟩,⟨Z1220,(R Z5065 u78 78),Z1220,Z1220⟩,⟨Z2035,(R Z6410 u92 92),Z2035,Z2035⟩,⟨(R Z2759 u22 22),(R Z7637 u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z505,Z3828,Z505,Z505⟩,⟨Z1381,(R Z5161 u78 78),Z1381,Z1381⟩,⟨Z2204,Z6682,Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R Z7741 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4236 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1580 32),(R Z5403 u112 112),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2330 45),Z7142,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3373,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1140,Z4901,Z1140,Z1140⟩,⟨(R u109 Z1925 109),Z6158,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,Z7459,Z2647,Z2647⟩⟩,⟨⟨Z342,Z3652,Z342,Z342⟩,⟨(R u93 Z1292 93),(R (R Z5083 u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2057,(R Z6496 u92 92),Z2057,Z2057⟩,⟨Z2779,(R Z7655 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z554 107),Z3874,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1418 32),(R (R Z5178 u78 78) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u107 Z2233 107),Z6940,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),(R Z7764 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z932 u81 81),Z4592,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1626 32),(R Z5495 u22 22),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7233 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3176,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),(R Z4746 u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R Z5645 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z7285,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3510,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z4949,Z1160,Z1160⟩,⟨Z1980,Z6308,Z1980,Z1980⟩,⟨Z2673,(R Z7522 u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z373 16),Z3758,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1323,(R Z5107 u78 78),Z1323,Z1323⟩,⟨Z2088,(R Z6554 u92 92),Z2088,Z2088⟩,⟨Z2819,(R Z7688 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z688,Z4068,Z688,Z688⟩,⟨(R u93 Z1503 93),(R Z5253 u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2271 107),(R Z6994 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2973,Z7843,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3236 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1018 68),Z4775,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u107 Z1819 107),(R Z5831 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z7421,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3551,Z276,Z276⟩,⟨(R Z1196 u88 88),(R Z5042 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z6358,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z7589 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z472,Z3800,Z472,Z472⟩,⟨Z1353,(R Z5129 u78 78),Z1353,Z1353⟩,⟨Z2176,Z6622,Z2176,Z2176⟩,⟨Z2839,Z7723,Z2839,Z2839⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4163 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1535 32),Z5338,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2317 109),Z7098,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2994⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1082 93),(R Z4871 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1876 68),(R Z6062 u92 92),(R u68 Z1876 68),(R u68 Z1876 68)⟩,⟨(R u113 Z2604 113),Z7442,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z323,Z3615,Z323,Z323⟩,⟨Z1257,(R Z5069 u78 78),Z1257,Z1257⟩,⟨Z2044,(R Z6458 u88 88),Z2044,Z2044⟩,⟨Z2764,(R Z7641 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z509,Z3845,Z509,Z509⟩,⟨Z1397,(R Z5165 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z6889 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R Z7749 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4359 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1591,(R Z5409 u112 112),Z1591,Z1591⟩,⟨(R u45 Z2334 45),(R Z7192 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3382,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1144 u88 88),(R Z4907 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1939,Z6190,Z1939,Z1939⟩,⟨Z2651,Z7475,Z2651,Z2651⟩⟩,⟨⟨Z346,Z3671,Z346,Z346⟩,⟨Z1307,(R Z5087 u78 78),Z1307,Z1307⟩,⟨Z2061,Z6510,Z2061,Z2061⟩,⟨Z2783,(R Z7662 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,⟨Z1422,(R (R Z5183 u78 78) u112 112),Z1422,Z1422⟩,⟨(R u107 Z2237 107),Z6950,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),Z7772,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z941,Z4616,Z941,Z941⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R Z5502 u22 22) u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3184 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R Z4754 u78 78),Z991,Z991⟩,⟨Z1774,(R Z5698 u112 112),Z1774,Z1774⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7400,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3521,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1172,(R Z4974 u112 112),Z1172,Z1172⟩,⟨Z1984,Z6318,Z1984,Z1984⟩,⟨Z2677,(R Z7528 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z386 68),Z3762,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1327,(R Z5111 u78 78),Z1327,Z1327⟩,⟨(R Z2097 u112 112),Z6570,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2823,(R Z7692 u92 92),Z2823,Z2823⟩⟩,⟨⟨Z764,(R Z4104 u112 112),Z764,Z764⟩,⟨(R u93 Z1507 93),Z5288,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2278 107),(R Z6999 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2979⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3241 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4791,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1833,(R Z5846 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z7427 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3559,Z286,Z286⟩,⟨(R u32 Z1206 32),(R Z5049 u112 112),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z6370,Z2020,Z2020⟩,⟨Z2731,Z7600,Z2731,Z2731⟩⟩,⟨⟨Z483,Z3814,Z483,Z483⟩,⟨(R Z1357 u92 92),(R Z5134 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2195,Z6642,Z2195,Z2195⟩,⟨Z2844,Z7730,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4171 u78 78) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1552 93),Z5357,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2322 109),(R Z7112 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3318,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1126,(R Z4884 u112 112),Z1126,Z1126⟩,⟨(R u68 Z1881 68),Z6102,(R u68 Z1881 68),(R u68 Z1881 68)⟩,⟨(R u113 Z2614 113),(R Z7447 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3619,Z331,Z331⟩,⟨Z1278,(R (R Z5073 u22 22) u78 78),Z1278,Z1278⟩,⟨Z2049,(R Z6470 u88 88),Z2049,Z2049⟩,⟨Z2771,(R (R Z7646 u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z522 43),Z3859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),(R Z5170 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),Z6903,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z2871 128),(R Z7754 u92 92),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z921,(R Z4404 u112 112),Z921,Z921⟩,⟨(R u93 Z1612 93),(R Z5428 u22 22),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 Z2338 45),Z7197,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3061⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3417,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1148,(R Z4913 u78 78),Z1148,Z1148⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨Z2660,Z7481,Z2660,Z2660⟩⟩,⟨⟨Z350,Z3684,Z350,Z350⟩,⟨Z1311,(R (R Z5093 u22 22) u78 78),Z1311,Z1311⟩,⟨Z2065,Z6522,Z2065,Z2065⟩,⟨Z2787,(R Z7668 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u68 Z593 68),Z3884,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u32 Z1426 32),(R Z5188 u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2241 107),Z6966,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,Z7785,Z2942,Z2942⟩⟩,⟨⟨Z960,Z4644,Z960,Z960⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5572 u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2492 49),Z7246,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3197 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R Z4760 u78 78),Z998,Z998⟩,⟨Z1779,(R Z5802 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R Z4997 u112 112),Z1187,Z1187⟩,⟨Z1988,Z6330,Z1988,Z1988⟩,⟨Z2681,Z7549,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),Z3767,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1339,(R Z5115 u78 78),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6586,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2831,Z7699,Z2831,Z2831⟩⟩,⟨⟨(R Z774 u80 80),(R Z4124 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1514 93),Z5301,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2306 45),Z7028,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3255,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1065 u22 22),(R Z4809 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1859 u4 4),(R Z5856 u112 112),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨(R u113 Z2558 113),(R Z7431 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3575,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u32 Z1210 32),(R Z5059 u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6386,Z2028,Z2028⟩,⟨Z2748,Z7625,Z2748,Z2748⟩⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,⟨Z1361,(R Z5157 u78 78),Z1361,Z1361⟩,⟨Z2200,Z6662,Z2200,Z2200⟩,⟨Z2852,(R Z7736 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4184 u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1572,Z5391,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7128 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3325,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R Z4894 u112 112),Z1130,Z1130⟩,⟨Z1890,Z6134,Z1890,Z1890⟩,⟨Z2628,(R Z7451 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z335,Z3635,Z335,Z335⟩,⟨Z1284,(R Z5079 u78 78),Z1284,Z1284⟩,⟨Z2053,(R Z6478 u88 88),Z2053,Z2053⟩,⟨Z2775,(R (R Z7650 u88 88) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u107 Z545 107),Z3863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z5174 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6935,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,(R Z7759 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z926,Z4484,Z926,Z926⟩,⟨Z1616,(R Z5482 u22 22),Z1616,Z1616⟩,⟨(R u109 Z2363 109),(R Z7227 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3489,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1152,(R Z4917 u78 78),Z1152,Z1152⟩,⟨Z1965,Z6218,Z1965,Z1965⟩,⟨Z2664,(R Z7503 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z356,Z3708,Z356,Z356⟩,⟨Z1315,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1315,Z1315⟩,⟨Z2069,(R Z6536 u92 92),Z2069,Z2069⟩,⟨Z2802,(R Z7674 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u109 Z659 109),(R Z3977 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1432 32),(R Z5192 u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u43 Z2245 43),(R Z6975 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,Z7809,Z2958,Z2958⟩⟩,⟨⟨Z971,(R Z4696 u112 112),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2502 49),(R Z7252 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u109 Z3139 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32455 ok32455)
