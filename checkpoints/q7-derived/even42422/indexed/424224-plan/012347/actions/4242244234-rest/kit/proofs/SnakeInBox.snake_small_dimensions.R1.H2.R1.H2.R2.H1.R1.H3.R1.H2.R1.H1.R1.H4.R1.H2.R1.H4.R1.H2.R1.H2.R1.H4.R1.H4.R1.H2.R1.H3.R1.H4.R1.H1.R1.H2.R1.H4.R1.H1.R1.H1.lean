import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s30269 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199987) (lf 3589) (lf 3589)) (node (lf 31317118629) (lf 7471064494922776) (lf 31317118629) (lf 31317118629)) (node (lf 31325523593) (lf 32271032416) (lf 31325523593) (lf 31325523593)) (node (lf 64868007) (lf 6486038165872654) (lf 64868007) (lf 64868007))) (node (node (lf 22722974341) (lf 203117) (lf 22722974341) (lf 22722974341)) (node (lf 62216869) (lf 16513107025944) (lf 62216869) (lf 62216869)) (node (lf 10892384841) (lf 8458294947518536) (lf 10892384841) (lf 10892384841)) (node (lf 122479) (lf 8597103459721252) (lf 122479) (lf 122479))) (node (node (lf 40184467) (lf 14594742986782) (lf 40184467) (lf 40184467)) (node (lf 12806297306258) (lf 16513912332318) (lf 12806297306258) (lf 12806297306258)) (node (lf 114375) (lf 14524551819312) (lf 114375) (lf 114375)) (node (lf 8495820645179568) (lf 8177090820087850) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 25461273) (lf 32263430208) (lf 25461273) (lf 25461273)) (node (lf 49114783) (lf 12805193364526) (lf 49114783) (lf 49114783)) (node (lf 12391577405141072) (lf 6907837511914504) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 26267917806686) (lf 8177093236006972) (lf 26267917806686) (lf 26267917806686)))) (node (node (node (lf 83595) (lf 206149) (lf 83595) (lf 83595)) (node (lf 31321313929) (lf 34131213336) (lf 31321313929) (lf 31321313929)) (node (lf 104011) (lf 17479207780406) (lf 104011) (lf 104011)) (node (lf 31333388969) (lf 7331837491841038) (lf 31333388969) (lf 31333388969))) (node (node (lf 44906123) (lf 205173) (lf 44906123) (lf 44906123)) (node (lf 46489259) (lf 11840987879454) (lf 46489259) (lf 46489259)) (node (lf 25469513) (lf 27681419342) (lf 25469513) (lf 25469513)) (node (lf 32409243311) (lf 17620146364452) (lf 32409243311) (lf 32409243311))) (node (node (lf 48053911) (lf 14594747181102) (lf 48053911) (lf 48053911)) (node (lf 64844471) (lf 44101672) (lf 64844471) (lf 64844471)) (node (lf 31765017) (lf 14527776202812) (lf 31765017) (lf 31765017)) (node (lf 13097123365570644) (lf 6909079831214128) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 23264053893) (lf 27431596108) (lf 23264053893) (lf 23264053893)) (node (lf 17070641) (lf 14591914453038) (lf 17070641) (lf 17070641)) (node (lf 117443) (lf 6627324605788168) (lf 117443) (lf 117443)) (node (lf 67501296) (lf 8319481066606660) (lf 67501296) (lf 67501296)))) (node (node (node (lf 76421) (lf 211285) (lf 76421) (lf 76421)) (node (lf 31590276779) (lf 14039194304536) (lf 31590276779) (lf 31590276779)) (node (lf 11688645606021706) (lf 26875039808) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62248651) (lf 8174888844025876) (lf 62248651) (lf 62248651))) (node (node (lf 23529856647) (lf 219517) (lf 23529856647) (lf 23529856647)) (node (lf 62742183) (lf 41482270) (lf 62742183) (lf 62742183)) (node (lf 16522794081480) (lf 16383591111688) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195755089) (lf 6909078489036838) (lf 15195755089) (lf 15195755089))) (node (node (lf 12664958429320) (lf 58769443) (lf 12664958429320) (lf 12664958429320)) (node (lf 16257413673) (lf 13766476468264) (lf 16257413673) (lf 16257413673)) (node (lf 114379) (lf 16798746208360) (lf 114379) (lf 114379)) (node (lf 66973367) (lf 8319478382252080) (lf 66973367) (lf 66973367))) (node (node (lf 24606232199) (lf 51181688) (lf 24606232199) (lf 24606232199)) (node (lf 30791801541) (lf 48820282) (lf 30791801541) (lf 30791801541)) (node (lf 27576901) (lf 8177086256685064) (lf 27576901) (lf 27576901)) (node (lf 198921) (lf 17624997095532) (lf 198921) (lf 198921)))) (node (node (node (lf 43851399) (lf 215393) (lf 43851399) (lf 43851399)) (node (lf 14645746213) (lf 14039206893592) (lf 14645746213) (lf 14645746213)) (node (lf 14919441935) (lf 15421642156096) (lf 14919441935) (lf 14919441935)) (node (lf 6561611630829422636) (lf 6204153822991396) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 41481) (lf 26212335640) (lf 41481) (lf 41481)) (node (lf 5480322201191733288) (lf 21238939678) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 7755433910044820) (lf 14523475451942) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409244337) (lf 8315629286219818) (lf 32409244337) (lf 32409244337))) (node (node (lf 79509) (lf 16518895689786) (lf 79509) (lf 79509)) (node (lf 49112747) (lf 45152300) (lf 49112747) (lf 49112747)) (node (lf 32815693) (lf 5851894024521736) (lf 32815693) (lf 32815693)) (node (lf 33355379) (lf 8316455798995000) (lf 33355379) (lf 33355379))) (node (node (lf 7661178377) (lf 22588444696) (lf 7661178377) (lf 7661178377)) (node (lf 14112034373) (lf 34143796296) (lf 14112034373) (lf 14112034373)) (node (lf 60132005) (lf 6625951021549582) (lf 60132005) (lf 60132005)) (lf 208165)))) (node (node (node (node (lf 9739) (lf 201017) (lf 9739) (lf 9739)) (node (lf 24874667657) (lf 8948808133663768) (lf 24874667657) (lf 24874667657)) (node (lf 31329718981) (lf 62976112) (lf 31329718981) (lf 31329718981)) (node (lf 15194180169) (lf 8174888038719502) (lf 15194180169) (lf 15194180169))) (node (node (lf 13764332424324) (lf 201071) (lf 13764332424324) (lf 13764332424324)) (node (lf 6589011495) (lf 17475181277208) (lf 6589011495) (lf 6589011495)) (node (lf 15187877449) (lf 26876112968) (lf 15187877449) (lf 15187877449)) (node (lf 17075330607) (lf 8316178236731428) (lf 17075330607) (lf 17075330607))) (node (node (lf 28628560517) (lf 21918971934) (lf 28628560517) (lf 28628560517)) (node (lf 8527424342803602) (lf 11979754331176) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 102039) (lf 15350796159024) (lf 102039) (lf 102039)) (node (lf 124531) (lf 8390121199556650) (lf 124531) (lf 124531))) (node (node (lf 22051) (lf 34142485568) (lf 22051) (lf 22051)) (node (lf 66942623) (lf 14591905005614) (lf 66942623) (lf 66942623)) (node (lf 17622443342040) (lf 6274931126460424) (lf 17622443342040) (lf 17622443342040)) (node (lf 34560931575) (lf 8319479992864828) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 6836920372497540) (lf 214345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8175442375036040) (lf 7893826718952472) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 54368971) (lf 13768878751802) (lf 54368971) (lf 54368971)) (node (lf 16524007557288) (lf 8599299530203150) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 88709) (lf 213369) (lf 88709) (lf 88709)) (node (lf 23802498703) (lf 11978426833950) (lf 23802498703) (lf 23802498703)) (node (lf 30253883085) (lf 28486725716) (lf 30253883085) (lf 30253883085)) (node (lf 34288291535) (lf 17623904475172) (lf 34288291535) (lf 34288291535))) (node (node (lf 7656975893) (lf 15419380908078) (lf 7656975893) (lf 7656975893)) (node (lf 48064151) (lf 12529524829224) (lf 48064151) (lf 48064151)) (node (lf 59093705) (lf 16243057802812) (lf 59093705) (lf 59093705)) (node (lf 64349396) (lf 8386823469955120) (lf 64349396) (lf 64349396))) (node (node (lf 8033879178167428) (lf 15421668114516) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 101059) (lf 17478134069294) (lf 101059) (lf 101059)) (node (lf 118467) (lf 6909074462504968) (lf 118467) (lf 118467)) (node (lf 67494112) (lf 8319482677219408) (lf 67494112) (lf 67494112)))) (node (node (node (lf 51718789) (lf 218453) (lf 51718789) (lf 51718789)) (node (lf 8245948021818506) (lf 16513104904216) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 53843653) (lf 14595931543616) (lf 53843653) (lf 53843653)) (node (lf 62772907) (lf 17615847186452) (lf 62772907) (lf 62772907))) (node (node (lf 11978432910470) (lf 215423) (lf 11978432910470) (lf 11978432910470)) (node (lf 90673) (lf 8456777481874462) (lf 90673) (lf 90673)) (node (lf 108227) (lf 14523470733332) (lf 108227) (lf 108227)) (node (lf 15195230769) (lf 8386822127777830) (lf 15195230769) (lf 15195230769))) (node (node (lf 14868143221896) (lf 99960) (lf 14868143221896) (lf 14868143221896)) (node (lf 10985778093510680) (lf 8458428091505704) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 128723) (lf 34421718636) (lf 128723) (lf 128723)) (node (lf 16271594041) (lf 8390122004863024) (lf 16271594041) (lf 16271594041))) (node (node (lf 8104935923207842) (lf 6132958833949720) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8036632260609156) (lf 54041664) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722629) (lf 17620139024392) (lf 30722629) (lf 30722629)) (lf 198933))) (node (node (node (lf 6977933276680327) (lf 200035) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45438629) (lf 14176644799512) (lf 45438629) (lf 45438629)) (node (lf 6020685853485730830) (lf 16522768597056) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408721101) (lf 8174478674646052) (lf 32408721101) (lf 32408721101))) (node (node (lf 75283) (lf 14594741413912) (lf 75283) (lf 75283)) (node (lf 32392960681) (lf 13765133242398) (lf 32392960681) (lf 32392960681)) (node (lf 61017) (lf 15348110221354) (lf 61017) (lf 61017)) (node (lf 34557254377) (lf 6627329169190954) (lf 34557254377) (lf 34557254377))) (node (node (lf 29577262228) (lf 26862452771) (lf 29577262228) (lf 29577262228)) (node (lf 65894059) (lf 8949635451745324) (lf 65894059) (lf 65894059)) (node (lf 58043085) (lf 6625950216243208) (lf 58043085) (lf 58043085)) (node (lf 66975419) (lf 8319479455993912) (lf 66975419) (lf 66975419))) (node (node (lf 6587435529) (lf 7470652178059288) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 53540940) (lf 10890807817) (lf 10890807817)) (node (lf 31248999) (lf 8385169639098382) (lf 31248999) (lf 31248999)) (lf 204071)))) (node (node (node (node (lf 75397) (lf 213313) (lf 75397) (lf 75397)) (node (lf 23800924809) (lf 26883428376) (lf 23800924809) (lf 23800924809)) (node (lf 31327621769) (lf 66649212) (lf 31327621769) (lf 31327621769)) (node (lf 16267907625) (lf 17615845613582) (lf 16267907625) (lf 16267907625))) (node (node (lf 11279883) (lf 211313) (lf 11279883) (lf 11279883)) (node (lf 14911036967) (lf 11566095290398) (lf 14911036967) (lf 14911036967)) (node (lf 29663823) (lf 14595940984908) (lf 29663823) (lf 29663823)) (node (lf 17074789935) (lf 8316453114640420) (lf 17074789935) (lf 17074789935))) (node (node (lf 14433815) (lf 22565376035) (lf 14433815) (lf 14433815)) (node (lf 15986880039) (lf 7893279110618152) (lf 15986880039) (lf 15986880039)) (node (lf 25473621) (lf 15972895346736) (lf 25473621) (lf 25473621)) (node (lf 65923827) (lf 6626917657633840) (lf 65923827) (lf 65923827))) (node (node (lf 87715) (lf 16519560749128) (lf 87715) (lf 87715)) (node (lf 66936479) (lf 23386423342) (lf 66936479) (lf 66936479)) (node (lf 58981) (lf 7330462296989704) (lf 58981) (lf 58981)) (node (lf 67501815) (lf 8390123615475772) (lf 67501815) (lf 67501815)))) (node (node (node (lf 18092549) (lf 216397) (lf 18092549) (lf 18092549)) (node (lf 5370334616419582986) (lf 7049676660438040) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 54367883) (lf 17479744651322) (lf 54367883) (lf 54367883)) (node (lf 16524007018664) (lf 8600948797657102) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 73231) (lf 219513) (lf 73231) (lf 73231)) (node (lf 32124526223) (lf 41451550) (lf 32124526223) (lf 32124526223)) (node (lf 32405562063) (lf 14523467587592) (lf 32405562063) (lf 32405562063)) (node (lf 8460704723606702) (lf 6626366559638566) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 7656974857) (lf 17480965225518) (lf 7656974857) (lf 7656974857)) (node (lf 8668024526163094) (lf 14178781265960) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 63069) (lf 34415147068) (lf 63069) (lf 63069)) (node (lf 126583) (lf 8176266991667248) (lf 126583) (lf 126583))) (node (node (lf 7394316839) (lf 17483252431956) (lf 7394316839) (lf 7394316839)) (node (lf 11428729413) (lf 28501911606) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 8386818101245960) (lf 120483) (lf 120483)) (node (lf 205711) (lf 17623916009552) (lf 205711) (lf 205711)))) (node (node (node (lf 10231303) (lf 214359) (lf 10231303) (lf 10231303)) (node (lf 8200149547) (lf 7472851201331224) (lf 8200149547) (lf 8200149547)) (node (lf 54893253) (lf 27412961344) (lf 54893253) (lf 54893253)) (node (lf 121453) (lf 17617457805332) (lf 121453) (lf 121453))) (node (node (lf 14179607584390) (lf 13421544225816) (lf 14179607584390) (lf 14179607584390)) (node (lf 15183667759) (lf 12803061609502) (lf 15183667759) (lf 15183667759)) (node (lf 11967695381) (lf 15348108648484) (lf 11967695381) (lf 11967695381)) (node (lf 12955629020815408) (lf 17620146888742) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 81563) (lf 26220199990) (lf 81563) (lf 81563)) (node (lf 24878076056) (lf 8953345766645800) (lf 24878076056) (lf 24878076056)) (node (lf 128667) (lf 6483700898339848) (lf 128667) (lf 128667)) (node (lf 13237654830239800) (lf 17624176057392) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 86569) (lf 7047752515075096) (lf 86569) (lf 86569)) (node (lf 27041351) (lf 61504) (lf 27041351) (lf 27041351)) (node (lf 64344805) (lf 8601222870259720) (lf 64344805) (lf 64344805)) (lf 214297))) (node (node (node (lf 6558213) (lf 199017) (lf 6558213) (lf 6558213)) (node (lf 25413638821) (lf 8458838260885528) (lf 25413638821) (lf 25413638821)) (node (lf 28105870991) (lf 32243769408) (lf 28105870991) (lf 28105870991)) (node (lf 32408705709) (lf 17615046071332) (lf 32408705709) (lf 32408705709))) (node (node (lf 47001235) (lf 26212364312) (lf 47001235) (lf 47001235)) (node (lf 32258743468) (lf 7473264323501086) (lf 32258743468) (lf 32258743468)) (node (lf 111315) (lf 15349720840234) (lf 111315) (lf 111315)) (node (lf 34557254321) (lf 8175716430542890) (lf 34557254321) (lf 34557254321))) (node (node (lf 15897) (lf 27423184960) (lf 15897) (lf 15897)) (node (lf 96829) (lf 28499814446) (lf 96829) (lf 96829)) (node (lf 48719) (lf 8314800089090056) (lf 48719) (lf 48719)) (node (lf 16809519725) (lf 8601229312710712) (lf 16809519725) (lf 16809519725))) (node (node (lf 14103628297) (lf 6415395885439000) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872708) (lf 54063182) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31247911) (lf 8174200843947022) (lf 31247911) (lf 31247911)) (lf 199979)))) (node (node (node (node (lf 75399) (lf 198981) (lf 75399) (lf 75399)) (node (lf 31317117577) (lf 30104666136) (lf 31317117577) (lf 31317117577)) (node (lf 8177095005538440) (lf 14180660314166) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489412817325690920) (lf 8175712672446478) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 79499) (lf 218023) (lf 79499) (lf 79499)) (node (lf 14910510607) (lf 8455815409192990) (lf 14910510607) (lf 14910510607)) (node (lf 15192072781) (lf 17482160599116) (lf 15192072781) (lf 15192072781)) (node (lf 6597710727469374510) (lf 7331840444631076) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 48050839) (lf 23371481134) (lf 48050839) (lf 48050839)) (node (lf 48590515) (lf 26887622696) (lf 48590515) (lf 48590515)) (node (lf 25473609) (lf 16795918460976) (lf 25473609) (lf 25473609)) (node (lf 16271074901) (lf 8316179847344176) (lf 16271074901) (lf 16271074901))) (node (node (lf 10280714513697314) (lf 17481641819208) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 34140150942) (lf 7895478939196462) (lf 34140150942) (lf 34140150942)) (node (lf 6381115388755739682) (lf 17615844040712) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 66973423) (lf 17624984512572) (lf 66973423) (lf 66973423)))) (node (node (node (lf 70277) (lf 215375) (lf 70277) (lf 70277)) (node (lf 5372024291182003210) (lf 8457051554477080) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14651005509) (lf 14183076237376) (lf 14651005509) (lf 14651005509)) (node (lf 29152811) (lf 17624972453902) (lf 29152811) (lf 29152811))) (node (node (lf 10615537167) (lf 212349) (lf 10615537167) (lf 10615537167)) (node (lf 45962895) (lf 28495620126) (lf 45962895) (lf 45962895)) (node (lf 32405562057) (lf 14311926571016) (lf 32405562057) (lf 32405562057)) (node (lf 123505) (lf 8174891259944998) (lf 123505) (lf 123505))) (node (node (lf 24870465173) (lf 99904) (lf 24870465173) (lf 24870465173)) (node (lf 16257413687) (lf 22580068392) (lf 16257413687) (lf 16257413687)) (node (lf 113363) (lf 15971293122640) (lf 113363) (lf 113363)) (node (lf 33353271) (lf 8177091625394224) (lf 33353271) (lf 33353271))) (node (node (lf 5299825683971458054) (lf 30115952736) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5840189336935760900) (lf 47773750) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8530729332999330) (lf 8316999112361992) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 215971) (lf 17623922301032) (lf 215971) (lf 215971)))) (node (node (node (lf 39654023) (lf 215387) (lf 39654023) (lf 39654023)) (node (lf 14645746219) (lf 8950594840072216) (lf 14645746219) (lf 14645746219)) (node (lf 62233285) (lf 16520352668736) (lf 62233285) (lf 62233285)) (node (lf 15195216429) (lf 6485353923890212) (lf 15195216429) (lf 15195216429))) (node (node (lf 25103) (lf 42807320) (lf 25103) (lf 25103)) (node (lf 29647405) (lf 14177439088670) (lf 29647405) (lf 29647405)) (node (lf 6128983214411523092) (lf 15352403632164) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246417) (lf 6626779413372970) (lf 32409246417) (lf 32409246417))) (node (node (lf 41760403) (lf 13770116599866) (lf 41760403) (lf 41760403)) (node (lf 49641139) (lf 28499290156) (lf 49641139) (lf 49641139)) (node (lf 25475661) (lf 8172550771186696) (lf 25475661) (lf 25475661)) (node (lf 13237654558650424) (lf 17617465669682) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 14103629349) (lf 8455127409114136) (lf 14103629349) (lf 14103629349)) (node (lf 60661447) (lf 30117249096) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 6202639041701902) (lf 62245573) (lf 62245573)) (lf 199973))) (node (node (node (lf 4758337233296296964) (lf 207209) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31859237549) (lf 8459662894612504) (lf 31859237549) (lf 31859237549)) (node (lf 8389164252632206) (lf 34124394560) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8460567284127916) (lf 7330466055086116) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 9716662359303172) (lf 42810398) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 15450533427) (lf 14589766969374) (lf 15450533427) (lf 15450533427)) (node (lf 111255) (lf 16246161070122) (lf 111255) (lf 111255)) (node (lf 32407659185) (lf 17617463572522) (lf 32407659185) (lf 32407659185))) (node (node (lf 49695) (lf 27700010048) (lf 49695) (lf 49695)) (node (lf 16794286637) (lf 45676590) (lf 16794286637) (lf 16794286637)) (node (lf 114383) (lf 7329775102217224) (lf 114383) (lf 114383)) (node (lf 13378667733366844) (lf 8317006091683900) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 14107824649) (lf 6415533324393496) (lf 14107824649) (lf 14107824649)) (node (lf 28104298181) (lf 32267886676) (lf 28104298181) (lf 28104298181)) (node (lf 61198023) (lf 7330050785432590) (lf 61198023) (lf 61198023)) (lf 220463))))) (node (node (node (node (node (lf 5637) (lf 202035) (lf 5637) (lf 5637)) (node (lf 24876765863) (lf 7893276963134488) (lf 24876765863) (lf 24876765863)) (node (lf 29180138181) (lf 58781792) (lf 29180138181) (lf 29180138181)) (node (lf 60657319) (lf 6626775655276558) (lf 60657319) (lf 60657319))) (node (node (lf 27017941637) (lf 207213) (lf 27017941637) (lf 27017941637)) (node (lf 62225069) (lf 16513108074520) (lf 62225069) (lf 62225069)) (node (lf 15187877453) (lf 8458432386473032) (lf 15187877453) (lf 15187877453)) (node (lf 15195756111) (lf 17615851380772) (lf 15195756111) (lf 15195756111))) (node (node (lf 55913107) (lf 15419376713758) (lf 55913107) (lf 55913107)) (node (lf 16655125669538) (lf 21238968350) (lf 16655125669538) (lf 16655125669538)) (node (lf 126687) (lf 14525088692272) (lf 126687) (lf 126687)) (node (lf 9023792654426288) (lf 8317828309491754) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 49729) (lf 51179584) (lf 49729) (lf 49729)) (node (lf 66942647) (lf 13767268139054) (lf 66942647) (lf 66942647)) (node (lf 34553049809) (lf 7330049980126216) (lf 34553049809) (lf 34553049809)) (node (lf 26267917802590) (lf 8317830725410876) (lf 26267917802590) (lf 26267917802590)))) (node (node (node (lf 99979) (lf 209221) (lf 99979) (lf 99979)) (node (lf 6486041818646664) (lf 7049401782529048) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 20748875) (lf 8950598866604086) (lf 20748875) (lf 20748875)) (node (lf 31332864681) (lf 8177087061991438) (lf 31332864681) (lf 31332864681))) (node (node (lf 53302923) (lf 207221) (lf 53302923) (lf 53302923)) (node (lf 23802500751) (lf 8948671500015646) (lf 23802500751) (lf 23802500751)) (node (lf 29663817) (lf 17482429034574) (lf 29663817) (lf 29663817)) (node (lf 34288819919) (lf 8319476771639332) (lf 34288819919) (lf 34288819919))) (node (node (lf 48049799) (lf 15416541862947) (lf 48049799) (lf 48049799)) (node (lf 24878337687) (lf 44103720) (lf 24878337687) (lf 24878337687)) (node (lf 59093717) (lf 15352409923644) (lf 59093717) (lf 59093717)) (node (lf 13097123769010260) (lf 7331292299425840) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 30781297317) (lf 27431598156) (lf 30781297317) (lf 30781297317)) (node (lf 17068593) (lf 8459665847402542) (lf 17068593) (lf 17068593)) (node (lf 117411) (lf 7331012052807688) (lf 117411) (lf 117411)) (node (lf 67501280) (lf 8600956045414468) (lf 67501280) (lf 67501280)))) (node (node (node (lf 84613) (lf 212309) (lf 84613) (lf 84613)) (node (lf 6556273527833738) (lf 14176633782296) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11688645606021700) (lf 26876088384) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62248619) (lf 8315626333429780) (lf 62248619) (lf 62248619))) (node (node (lf 27824823943) (lf 210303) (lf 27824823943) (lf 27824823943)) (node (lf 32123997839) (lf 34132786206) (lf 32123997839) (lf 32123997839)) (node (lf 16522794080456) (lf 14522663851022) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195755057) (lf 7331290957248550) (lf 15195755057) (lf 15195755057))) (node (node (lf 14863981684872) (lf 58803808) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413657) (lf 7262021992618024) (lf 16257413657) (lf 16257413657)) (node (lf 128735) (lf 16386966215788) (lf 128735) (lf 128735)) (node (lf 64868023) (lf 8389847126954032) (lf 64868023) (lf 64868023))) (node (node (lf 31052354215) (lf 34142485624) (lf 31052354215) (lf 31052354215)) (node (lf 8036632798268098) (lf 48822330) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576869) (lf 8317823746088968) (lf 27576869) (lf 27576869)) (node (lf 206089) (lf 17624997619822) (lf 206089) (lf 206089)))) (node (node (node (lf 52240007) (lf 218465) (lf 52240007) (lf 52240007)) (node (lf 10562741395806762) (lf 8950869717981208) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 6020685853485732934) (lf 28485658688) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6561189211801688108) (lf 6485628801799204) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 21258761) (lf 13770107686936) (lf 21258761) (lf 21258761)) (node (lf 23802501801) (lf 17475986554910) (lf 23802501801) (lf 23802501801)) (node (lf 8600134121530516) (lf 14527770435622) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557255377) (lf 8385998030921770) (lf 34557255377) (lf 34557255377))) (node (node (lf 96923) (lf 26221277242) (lf 96923) (lf 96923)) (node (lf 49112731) (lf 6556823253969964) (lf 49112731) (lf 49112731)) (node (lf 59095765) (lf 5992631513925640) (lf 59095765) (lf 59095765)) (node (lf 33355323) (lf 8386824543696952) (lf 33355323) (lf 33355323))) (node (node (lf 14107824679) (lf 6415121007530008) (lf 14107824679) (lf 14107824679)) (node (lf 9816541705) (lf 28507678796) (lf 9816541705) (lf 9816541705)) (node (lf 8601235784829092) (lf 7329638468569102) (lf 8601235784829092) (lf 8601235784829092)) (lf 197927)))) (node (node (node (node (lf 4650039322884967428) (lf 205113) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31321313959) (lf 24467500056) (lf 31321313959) (lf 31321313959)) (node (lf 31325522569) (lf 62978160) (lf 31325522569) (lf 31325522569)) (node (lf 16270021193) (lf 8315625528123406) (lf 16270021193) (lf 16270021193))) (node (node (lf 13766479907972) (lf 203119) (lf 13766479907972) (lf 13766479907972)) (node (lf 6589011471) (lf 17475181279256) (lf 6589011471) (lf 6589011471)) (node (lf 21274185) (lf 17481623728200) (lf 21274185) (lf 21274185)) (node (lf 15195741743) (lf 6909078220601380) (lf 15195741743) (lf 15195741743))) (node (node (lf 55913093) (lf 26213939230) (lf 55913093) (lf 55913093)) (node (lf 93751) (lf 7048854174194728) (lf 93751) (lf 93751)) (node (lf 126615) (lf 14527773057072) (lf 126615) (lf 126615)) (node (lf 32303731) (lf 8601227433662506) (lf 32303731) (lf 32303731))) (node (node (lf 26147) (lf 14045667956808) (lf 26147) (lf 26147)) (node (lf 48062111) (lf 15416541872174) (lf 48062111) (lf 48062111)) (node (lf 17622443342032) (lf 6486037360566280) (lf 17622443342032) (lf 17622443342032)) (node (lf 34560931567) (lf 8389848737566780) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 68101) (lf 216393) (lf 68101) (lf 68101)) (node (lf 8175442375035016) (lf 12527377345560) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 61709003) (lf 14043757707322) (lf 61709003) (lf 61709003)) (node (lf 8460291869348008) (lf 17620140597262) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 105093) (lf 214393) (lf 105093) (lf 105093)) (node (lf 32124526247) (lf 8948808938970142) (lf 32124526247) (lf 32124526247)) (node (lf 32401366733) (lf 17483234340948) (lf 32401366733) (lf 32401366733)) (node (lf 34288279215) (lf 17624172911652) (lf 34288279215) (lf 34288279215))) (node (node (lf 14955031) (lf 16518892544046) (lf 14955031) (lf 14955031)) (node (lf 64843443) (lf 7049678807921704) (lf 64843443) (lf 64843443)) (node (lf 59093657) (lf 16247776401468) (lf 59093657) (lf 59093657)) (node (lf 32946899156) (lf 8597929704060976) (lf 32946899156) (lf 32946899156))) (node (node (lf 15690632610948) (lf 16521179750484) (lf 15690632610948) (lf 15690632610948)) (node (lf 102083) (lf 25012237366) (lf 102083) (lf 102083)) (node (lf 118435) (lf 7331286930716680) (lf 118435) (lf 118435)) (node (lf 199555) (lf 8389851421921360) (lf 199555) (lf 199555)))) (node (node (node (lf 51726981) (lf 221525) (lf 51726981) (lf 51726981)) (node (lf 8245948290253962) (lf 20432584728) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 62233291) (lf 15420568410176) (lf 62233291) (lf 62233291)) (node (lf 65918635) (lf 7331288541329428) (lf 65918635) (lf 65918635))) (node (node (lf 14177456166022) (lf 217471) (lf 14177456166022) (lf 14177456166022)) (node (lf 8737021485) (lf 12528183700510) (lf 8737021485) (lf 8737021485)) (node (lf 124627) (lf 14522669618212) (lf 124627) (lf 124627)) (node (lf 15195218481) (lf 17617462523942) (lf 15195218481) (lf 15195218481))) (node (node (lf 14868143220872) (lf 83580) (lf 14868143220872) (lf 14868143220872)) (node (lf 24878338713) (lf 8951009304419368) (lf 24878338713) (lf 24878338713)) (node (lf 108187) (lf 5780013451320328) (lf 108187) (lf 108187)) (node (lf 16271069785) (lf 8601228238968880) (lf 16271069785) (lf 16271069785))) (node (node (lf 8104385361822854) (lf 21246262296) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8036632797480068) (lf 55617600) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722597) (lf 8319473013542920) (lf 30722597) (lf 30722597)) (lf 199957))) (node (node (node (lf 70153) (lf 202083) (lf 70153) (lf 70153)) (node (lf 31855040165) (lf 14176645848088) (lf 31855040165) (lf 31855040165)) (node (lf 28105873095) (lf 30096277568) (lf 28105873095) (lf 28105873095)) (node (lf 32408721069) (lf 8315216164049956) (lf 32408721069) (lf 32408721069))) (node (node (lf 6040083) (lf 15419375140888) (lf 6040083) (lf 6040083)) (node (lf 23802239144) (lf 8950595645378590) (lf 23802239144) (lf 23802239144)) (node (lf 60999) (lf 14523744937002) (lf 60999) (lf 60999)) (node (lf 32408720081) (lf 8316179042037802) (lf 32408720081) (lf 32408720081))) (node (node (lf 81439) (lf 26886312000) (lf 81439) (lf 81439)) (node (lf 25145726619) (lf 7191378906877996) (lf 25145726619) (lf 25145726619)) (node (lf 113365) (lf 6907425195051016) (lf 113365) (lf 113365)) (node (lf 65922747) (lf 8389848200695864) (lf 65922747) (lf 65922747))) (node (node (lf 14105727525) (lf 7892864646271000) (lf 14105727525) (lf 14105727525)) (node (lf 14116229701) (lf 34144844876) (lf 14116229701) (lf 14116229701)) (node (lf 27577927) (lf 6203875992292366) (lf 27577927) (lf 27577927)) (lf 207143)))) (node (node (node (node (lf 83589) (lf 215361) (lf 83589) (lf 83589)) (node (lf 31319216805) (lf 27420301336) (lf 31319216805) (lf 31319216805)) (node (lf 31329718921) (lf 7190418176373814) (lf 31329718921) (lf 31329718921)) (node (lf 6489413298765219912) (lf 6627325411094542) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 11286027) (lf 213361) (lf 11286027) (lf 11286027)) (node (lf 14911036943) (lf 7048440515153950) (lf 14911036943) (lf 14911036943)) (node (lf 13040392777) (lf 8459669873934412) (lf 13040392777) (lf 13040392777)) (node (lf 6597710796861000782) (lf 8386821859342372) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 40185491) (lf 22591340584) (lf 40185491) (lf 40185491)) (node (lf 7395364375) (lf 8456229068233768) (lf 7395364375) (lf 7395364375)) (node (lf 23374409) (lf 16246162642992) (lf 23374409) (lf 23374409)) (node (lf 64349875) (lf 8597242509288496) (lf 64349875) (lf 64349875))) (node (node (lf 91811) (lf 16519569137736) (lf 91811) (lf 91811)) (node (lf 25012296862) (lf 17478134038574) (lf 25012296862) (lf 25012296862)) (node (lf 54887) (lf 8174887233413128) (lf 54887) (lf 54887)) (node (lf 67501807) (lf 8601229849581628) (lf 67501807) (lf 67501807)))) (node (node (node (lf 9710085) (lf 218445) (lf 9710085) (lf 9710085)) (node (lf 5372024291182269986) (lf 7190414149841944) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8247326714725514) (lf 8950599403475002) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 17623361835022) (lf 120427) (lf 120427))) (node (node (lf 12336655) (lf 199555) (lf 12336655) (lf 12336655)) (node (lf 45962919) (lf 26885001246) (lf 45962919) (lf 45962919)) (node (lf 30253882057) (lf 15348101308424) (lf 30253882057) (lf 30253882057)) (node (lf 8953355324464302) (lf 6486041387098150) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 14955017) (lf 48842298) (lf 14955017) (lf 14955017)) (node (lf 94777) (lf 14591099699240) (lf 94777) (lf 94777)) (node (lf 63051) (lf 34409070140) (lf 63051) (lf 63051)) (node (lf 33354359) (lf 8317004481071152) (lf 33354359) (lf 33354359))) (node (node (lf 5298136284355380230) (lf 16522790363232) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 13578312261) (lf 30112530486) (lf 13578312261) (lf 13578312261)) (node (lf 124611) (lf 8597924335351816) (lf 124611) (lf 124611)) (node (lf 207763) (lf 17624184446032) (lf 207763) (lf 207763)))) (node (node (node (lf 10235399) (lf 218455) (lf 10235399) (lf 10235399)) (node (lf 14642600491) (lf 7895063669542936) (lf 14642600491) (lf 14642600491)) (node (lf 58041037) (lf 17482160576576) (lf 58041037) (lf 58041037)) (node (lf 16805844557) (lf 8601224480872468) (lf 16805844557) (lf 16805844557))) (node (node (lf 7689) (lf 11566789447704) (lf 7689) (lf 7689)) (node (lf 29647407) (lf 8949633572697118) (lf 29647407) (lf 29647407)) (node (lf 15725791765) (lf 14525085546532) (lf 15725791765) (lf 15725791765)) (node (lf 12955628752379952) (lf 17623904999462) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 79507) (lf 13770115551286) (lf 79507) (lf 79507)) (node (lf 48582808) (lf 23398997036) (lf 48582808) (lf 48582808)) (node (lf 8811378329097370) (lf 6624438387743752) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 13237654830231608) (lf 17624981366832) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 6587436581) (lf 7188490004479000) (lf 6587436581) (lf 6587436581)) (node (lf 54366919) (lf 63552) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 17623897135112) (lf 61196997) (lf 61196997)) (lf 218393))) (node (node (node (lf 10760713) (lf 201065) (lf 10760713) (lf 10760713)) (node (lf 46488229) (lf 14588961663000) (lf 46488229) (lf 46488229)) (node (lf 32132931215) (lf 32244817984) (lf 32132931215) (lf 32132931215)) (node (lf 31869737645) (lf 6486041118662692) (lf 31869737645) (lf 31869737645))) (node (node (lf 7400970914441363) (lf 26212366360) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32258743464) (lf 14177450105886) (lf 32258743464) (lf 32258743464)) (node (lf 114393) (lf 14526160865322) (lf 114393) (lf 114393)) (node (lf 32408707761) (lf 8316453919946794) (lf 32408707761) (lf 32408707761))) (node (node (lf 17055257) (lf 27431573568) (lf 17055257) (lf 17055257)) (node (lf 8740173357) (lf 30110433326) (lf 8740173357) (lf 8740173357)) (node (lf 65119) (lf 6203875186985992) (lf 65119) (lf 65119)) (node (lf 16807942717) (lf 17624983463992) (lf 16807942717) (lf 16807942717))) (node (node (lf 7663276553) (lf 7893139524179992) (lf 7663276553) (lf 7663276553)) (node (lf 5911824443228325896) (lf 54065230) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27037223) (lf 6204150870201358) (lf 27037223) (lf 27037223)) (lf 203051)))) (node (node (node (node (lf 83591) (lf 200005) (lf 83591) (lf 83591)) (node (lf 24876765833) (lf 32252157976) (lf 24876765833) (lf 24876765833)) (node (lf 8177644761352328) (lf 14592978747446) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489413298765205544) (lf 8316450161850382) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 87691) (lf 219505) (lf 87691) (lf 87691)) (node (lf 14910508559) (lf 11566109970462) (lf 14910508559) (lf 14910508559)) (node (lf 25469517) (lf 14596209420366) (lf 25469517) (lf 25469517)) (node (lf 32409245391) (lf 8317002870458404) (lf 32409245391) (lf 32409245391))) (node (node (lf 41758355) (lf 26218102830) (lf 41758355) (lf 41758355)) (node (lf 24878343847) (lf 27692932136) (lf 24878343847) (lf 24878343847)) (node (lf 31769177) (lf 34415140912) (lf 31769177) (lf 31769177)) (node (lf 16807945813) (lf 8386548592046128) (lf 16807945813) (lf 16807945813))) (node (node (lf 5263725831013024772) (lf 15420585984076) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34139102366) (lf 14179597589550) (lf 34139102366) (lf 34139102366)) (node (lf 118501) (lf 6626912288924680) (lf 118501) (lf 118501)) (node (lf 9024756340350174) (lf 8317831799152708) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 39129733) (lf 216399) (lf 39129733) (lf 39129733)) (node (lf 25144679083) (lf 12802256303128) (lf 25144679083) (lf 25144679083)) (node (lf 5984586550283113540) (lf 14595394670656) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28087851) (lf 6626364143719444) (lf 28087851) (lf 28087851))) (node (node (lf 23529856651) (lf 213919) (lf 23529856651) (lf 23529856651)) (node (lf 62742187) (lf 30106239006) (lf 62742187) (lf 62742187)) (node (lf 15421268400328) (lf 14527762571272) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195757161) (lf 6627328632320038) (lf 15195757161) (lf 15195757161))) (node (node (lf 24870465161) (lf 54101582) (lf 24870465161) (lf 24870465161)) (node (lf 16255315497) (lf 22581116968) (lf 16255315497) (lf 16255315497)) (node (lf 113355) (lf 15972903735376) (lf 113355) (lf 113355)) (node (lf 31247927) (lf 8317829114798128) (lf 31247927) (lf 31247927))) (node (node (lf 5299825684776764422) (lf 17484863044704) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 28642218693) (lf 48791610) (lf 28642218693) (lf 28642218693)) (node (lf 117349) (lf 8387367857063944) (lf 117349) (lf 117349)) (node (lf 218023) (lf 17624190737512) (lf 218023) (lf 218023)))) (node (node (node (lf 43848327) (lf 207763) (lf 43848327) (lf 43848327)) (node (lf 8200149541) (lf 7895338547451928) (lf 8200149541) (lf 8200149541)) (node (lf 62241485) (lf 27680349248) (lf 62241485) (lf 62241485)) (node (lf 16805841453) (lf 6626091413294116) (lf 16805841453) (lf 16805841453))) (node (node (lf 41487) (lf 51195928) (lf 41487) (lf 41487)) (node (lf 17064489) (lf 14589757521950) (lf 17064489) (lf 17064489)) (node (lf 32940337861) (lf 16246159497252) (lf 32940337861) (lf 32940337861)) (node (lf 32409246385) (lf 6908254392180778) (lf 32409246385) (lf 32409246385))) (node (node (lf 41760395) (lf 14044994508858) (lf 41760395) (lf 41760395)) (node (lf 49641131) (lf 30109909036) (lf 49641131) (lf 49641131)) (node (lf 32817757) (lf 8383657005292552) (lf 32817757) (lf 32817757)) (node (lf 128635) (lf 6909080904955960) (lf 128635) (lf 128635))) (node (node (lf 7663276583) (lf 10878109891608) (lf 7663276583) (lf 7663276583)) (node (lf 54365831) (lf 32264740936) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 5992632319232014) (lf 62245541) (lf 62245541)) (lf 202021))) (node (node (node (lf 22722974343) (lf 209257) (lf 22722974343) (lf 22722974343)) (node (lf 62218925) (lf 15413595389976) (lf 62218925) (lf 62218925)) (node (lf 8389164252630158) (lf 34124396608) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16524545464492) (lf 8174890991509540) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 9716662359303172) (lf 51199006) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 10770410849977362) (lf 14589768017950) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 108231) (lf 16383600024618) (lf 108231) (lf 108231)) (node (lf 34557239985) (lf 7331841249937450) (lf 34557239985) (lf 34557239985))) (node (node (lf 25461279) (lf 28505319488) (lf 25461279) (lf 25461279)) (node (lf 49641133) (lf 12530315455534) (lf 49641133) (lf 49641133)) (node (lf 130783) (lf 8174200038640648) (lf 130783) (lf 130783)) (node (lf 13378667731269692) (lf 8387374836385852) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 23800925861) (lf 6556270813797400) (lf 23800925861) (lf 23800925861)) (node (lf 31325523653) (lf 55636052) (lf 31325523653) (lf 31325523653)) (node (lf 61197991) (lf 8174475721856014) (lf 61197991) (lf 61197991)) (lf 198961))))) (node (node (node (node (node (lf 5639) (lf 210231) (lf 5639) (lf 5639)) (node (lf 23800925833) (lf 11977621527576) (lf 23800925833) (lf 23800925833)) (node (lf 31327621829) (lf 58783840) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 6908250634084366) (lf 119401) (lf 119401))) (node (node (lf 27022144137) (lf 209261) (lf 27022144137) (lf 27022144137)) (node (lf 8316454742348964) (lf 8953343619162136) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 21274189) (lf 7895894745720904) (lf 21274189) (lf 21274189)) (node (lf 15195756079) (lf 6627328363884580) (lf 15195756079) (lf 15195756079))) (node (node (lf 40184453) (lf 16518888349726) (lf 40184453) (lf 40184453)) (node (lf 16654588003474) (lf 17475986583582) (lf 16654588003474) (lf 16654588003474)) (node (lf 114327) (lf 15349722413104) (lf 114327) (lf 114327)) (node (lf 9023792653377712) (lf 17620147937322) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 18979) (lf 42793024) (lf 18979) (lf 18979)) (node (lf 49110687) (lf 14042147094574) (lf 49110687) (lf 49110687)) (node (lf 9022690991124688) (lf 8174474916549640) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 26267916754014) (lf 8388199470112828) (lf 26267916754014) (lf 26267916754014)))) (node (node (node (lf 83603) (lf 211273) (lf 83603) (lf 83603)) (node (lf 8175442375036068) (lf 7260508016634904) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 20223499) (lf 7473267544726582) (lf 20223499) (lf 20223499)) (node (lf 32407655081) (lf 8317824551395342) (lf 32407655081) (lf 32407655081))) (node (node (lf 88715) (lf 203659) (lf 88715) (lf 88715)) (node (lf 32124526251) (lf 23395327006) (lf 32124526251) (lf 32124526251)) (node (lf 29672017) (lf 17482429036622) (lf 29672017) (lf 29672017)) (node (lf 32409231023) (lf 8390120394250276) (lf 32409231023) (lf 32409231023))) (node (node (lf 78361) (lf 15416559452206) (lf 78361) (lf 78361)) (node (lf 33200369319) (lf 12529510149160) (lf 33200369319) (lf 33200369319)) (node (lf 56994505) (lf 16243057796668) (lf 56994505) (lf 56994505)) (node (lf 32946899156) (lf 8175717235849264) (lf 32946899156) (lf 32946899156))) (node (node (lf 11842341913732) (lf 17482178690124) (lf 11842341913732) (lf 11842341913732)) (node (lf 21998972465200) (lf 15416548180014) (lf 21998972465200) (lf 21998972465200)) (node (lf 120551) (lf 8175436989231112) (lf 120551) (lf 120551)) (node (lf 34560663776) (lf 17623912863812) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 100997) (lf 214357) (lf 100997) (lf 100997)) (node (lf 8245948290520738) (lf 14588952215576) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28105348805) (lf 17481623703616) (lf 28105348805) (lf 28105348805)) (node (lf 65920747) (lf 8385995078131732) (lf 65920747) (lf 65920747))) (node (node (lf 27829018247) (lf 211867) (lf 27829018247) (lf 27829018247)) (node (lf 62742159) (lf 7049402587835422) (lf 62742159) (lf 62742159)) (node (lf 43603) (lf 14523469160462) (lf 43603) (lf 43603)) (node (lf 15195742769) (lf 8175715893671974) (lf 15195742769) (lf 15195742769))) (node (node (lf 14868143221908) (lf 58820192) (lf 14868143221908) (lf 14868143221908)) (node (lf 16255308313) (lf 7895340694935592) (lf 16255308313) (lf 16255308313)) (node (lf 114331) (lf 16799283079276) (lf 114331) (lf 114331)) (node (lf 17487962426550) (lf 8600953361059888) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 24607805063) (lf 5921852599843864) (lf 24607805063) (lf 24607805063)) (node (lf 7473132551373956) (lf 52465728) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625477) (lf 8388192490790920) (lf 28625477) (lf 28625477)) (lf 208137))) (node (node (node (lf 43855495) (lf 220075) (lf 43855495) (lf 43855495)) (node (lf 23801976485) (lf 7473263518194712) (lf 23801976485) (lf 23801976485)) (node (lf 6020121941324106766) (lf 28486707264) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6561611424266754092) (lf 6626366291203108) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 41521) (lf 14040690628632) (lf 41521) (lf 41521)) (node (lf 32392961709) (lf 7472852006637598) (lf 32392961709) (lf 32392961709)) (node (lf 8600133718083732) (lf 15352404156454) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557255345) (lf 8597104265027626) (lf 34557255345) (lf 34557255345))) (node (node (lf 96917) (lf 26221279290) (lf 96917) (lf 96917)) (node (lf 65894067) (lf 12530061700140) (lf 65894067) (lf 65894067)) (node (lf 59095757) (lf 6203737748031496) (lf 59095757) (lf 59095757)) (node (lf 66975475) (lf 17617467242552) (lf 66975475) (lf 66975475))) (node (node (lf 14103629321) (lf 11565289984024) (lf 14103629321) (lf 14103629321)) (node (lf 14114132551) (lf 30118297676) (lf 14114132551) (lf 14114132551)) (node (lf 118375) (lf 8174063404992526) (lf 118375) (lf 118375)) (lf 200999)))) (node (node (node (node (lf 69253) (lf 209815) (lf 69253) (lf 69253)) (node (lf 31317118601) (lf 25004373016) (lf 31317118601) (lf 31317118601)) (node (lf 31329723081) (lf 63608) (lf 31329723081) (lf 31329723081)) (node (lf 16270021161) (lf 8385994272825358) (lf 16270021161) (lf 16270021161))) (node (node (lf 13766483841670) (lf 205711) (lf 13766483841670) (lf 13766483841670)) (node (lf 14911036971) (lf 6133646834028574) (lf 14911036971) (lf 14911036971)) (node (lf 15192072783) (lf 7895482965728332) (lf 15192072783) (lf 15192072783)) (node (lf 17074804271) (lf 7331290688813092) (lf 17074804271) (lf 17074804271))) (node (node (lf 14588969297028) (lf 17480961031198) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664854567) (lf 7189591663598632) (lf 7664854567) (lf 7664854567)) (node (lf 8670640303869078) (lf 15352406777904) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 30729779) (lf 17623906048042) (lf 30729779) (lf 30729779))) (node (node (lf 84643) (lf 14595423774792) (lf 84643) (lf 84643)) (node (lf 66940591) (lf 16516057694254) (lf 66940591) (lf 66940591)) (node (lf 52837) (lf 6626774849970184) (lf 52837) (lf 52837)) (node (lf 67501819) (lf 8600954971672636) (lf 67501819) (lf 67501819)))) (node (node (node (lf 5509637) (lf 211277) (lf 5509637) (lf 5509637)) (node (lf 7931189803) (lf 8949357889481752) (lf 7931189803) (lf 7931189803)) (node (lf 53843595) (lf 14181197185082) (lf 53843595) (lf 53843595)) (node (lf 16042568028328) (lf 8319473818849294) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 105133) (lf 215971) (lf 105133) (lf 105133)) (node (lf 46489231) (lf 24469072926) (lf 46489231) (lf 46489231)) (node (lf 30253883081) (lf 16522770702432) (lf 30253883081) (lf 30253883081)) (node (lf 8953355324476622) (lf 17624978221092) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 6564361) (lf 26218131502) (lf 6564361) (lf 6564361)) (node (lf 48058007) (lf 13766462832680) (lf 48058007) (lf 48058007)) (node (lf 56988313) (lf 16383604743228) (lf 56988313) (lf 56988313)) (node (lf 32946899156) (lf 17617465145392) (lf 32946899156) (lf 32946899156))) (node (node (lf 15691169481860) (lf 28496949332) (lf 15691169481860) (lf 15691169481860)) (node (lf 104131) (lf 47743030) (lf 104131) (lf 104131)) (node (lf 124651) (lf 8175711867140104) (lf 124651) (lf 124651)) (node (lf 201607) (lf 17623379136592) (lf 201607) (lf 201607)))) (node (node (node (lf 69127) (lf 210263) (lf 69127) (lf 69127)) (node (lf 88621) (lf 20433633304) (lf 88621) (lf 88621)) (node (lf 29717011141) (lf 16520084232256) (lf 29717011141) (lf 29717011141)) (node (lf 61707947) (lf 8175713477752852) (lf 61707947) (lf 61707947))) (node (node (lf 14179603649670) (lf 219519) (lf 14179603649670) (lf 14179603649670)) (node (lf 12869165) (lf 12803045880862) (lf 12869165) (lf 12869165)) (node (lf 108179) (lf 15347303339044) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 8177090283216934) (lf 15194169905) (lf 15194169905))) (node (node (lf 15482395) (lf 99964) (lf 15482395) (lf 15482395)) (node (lf 48589992) (lf 7895890450753576) (lf 48589992) (lf 48589992)) (node (lf 128715) (lf 5991119685426184) (lf 128715) (lf 128715)) (node (lf 16271069753) (lf 17623907620912) (lf 16271069753) (lf 16271069753))) (node (node (lf 8104935117636742) (lf 6555171302161432) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 101959) (lf 58769472) (lf 101959) (lf 101959)) (node (lf 26511909) (lf 8600947992350728) (lf 26511909) (lf 26511909)) (lf 205077))) (node (node (node (lf 6558215) (lf 207203) (lf 6558215) (lf 6558215)) (node (lf 49633963) (lf 8951007156935704) (lf 49633963) (lf 49633963)) (node (lf 32132931275) (lf 30097326144) (lf 32132931275) (lf 32132931275)) (node (lf 31871310509) (lf 8385584908751908) (lf 31871310509) (lf 31871310509))) (node (node (lf 13380115) (lf 16518886776856) (lf 13380115) (lf 13380115)) (node (lf 16516476655784) (lf 14040011151390) (lf 16516476655784) (lf 16516476655784)) (node (lf 36375) (lf 14524550246442) (lf 36375) (lf 36375)) (node (lf 32408720049) (lf 6909079025907754) (lf 32408720049) (lf 32408720049))) (node (node (lf 41760399) (lf 26862454336) (lf 41760399) (lf 41760399)) (node (lf 33737762475) (lf 8458840945240108) (lf 33737762475) (lf 33737762475)) (node (lf 113357) (lf 7329637663262728) (lf 113357) (lf 113357)) (node (lf 65918651) (lf 8600954434801720) (lf 65918651) (lf 65918651))) (node (node (lf 7661177353) (lf 11565304664088) (lf 7661177353) (lf 7661177353)) (node (lf 14112033289) (lf 28508203086) (lf 14112033289) (lf 14112033289)) (node (lf 27577895) (lf 6626088460504078) (lf 27577895) (lf 27577895)) (lf 208167)))) (node (node (node (node (lf 99973) (lf 220481) (lf 99973) (lf 99973)) (node (lf 24874666633) (lf 27688737816) (lf 24874666633) (lf 24874666633)) (node (lf 8177645701663940) (lf 13768341880886) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6489413298765219880) (lf 8175437794537486) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 19682827) (lf 215409) (lf 19682827) (lf 19682827)) (node (lf 6319525391) (lf 7259546749259806) (lf 6319525391) (lf 6319525391)) (node (lf 15187876425) (lf 15420575760460) (lf 15187876425) (lf 15187876425)) (node (lf 6597710796861000750) (lf 8597928093448228) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 41759383) (lf 22566174760) (lf 41759383) (lf 41759383)) (node (lf 10915271776429078) (lf 8948810281147432) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 31765077) (lf 16247773255728) (lf 31765077) (lf 31765077)) (node (lf 125557) (lf 6627329974497328) (lf 125557) (lf 125557))) (node (node (lf 84517) (lf 26894725192) (lf 84517) (lf 84517)) (node (lf 34140155054) (lf 7895066622332974) (lf 34140155054) (lf 34140155054)) (node (lf 58983) (lf 8315624722817032) (lf 58983) (lf 58983)) (node (lf 34291445487) (lf 17623910766652) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 18098693) (lf 210255) (lf 18098693) (lf 18098693)) (node (lf 5372023466279846922) (lf 7471889128649752) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 105037) (lf 7473130642643002) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 8390117441460238) (lf 29153899) (lf 29153899))) (node (node (lf 20725263) (lf 201607) (lf 20725263) (lf 20725263)) (node (lf 23533014671) (lf 27421874206) (lf 23533014671) (lf 23533014671)) (node (lf 32401365705) (lf 14525078206472) (lf 32401365705) (lf 32401365705)) (node (lf 8953355323415726) (lf 6626778876502054) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 5047131659050690568) (lf 51213370) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8739122729) (lf 15415736565800) (lf 8739122729) (lf 8739122729)) (node (lf 6237280849675981850) (lf 34418292796) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 31780407) (lf 8598479459878960) (lf 31780407) (lf 31780407))) (node (node (lf 5299825684777029154) (lf 30096277571) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840188786643076100) (lf 32260022326) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124579) (lf 17617454659592) (lf 124579) (lf 124579)) (node (lf 208131) (lf 17624989755472) (lf 208131) (lf 208131)))) (node (node (node (lf 18632199) (lf 210267) (lf 18632199) (lf 18632199)) (node (lf 8199099941) (lf 13764327936024) (lf 8199099941) (lf 8199099941)) (node (lf 62235341) (lf 14596199980096) (lf 62235341) (lf 62235341)) (node (lf 16806894157) (lf 5992772710976548) (lf 16806894157) (lf 16806894157))) (node (node (lf 12852745) (lf 11979106311192) (lf 12852745) (lf 12852745)) (node (lf 12868137) (lf 13765120655390) (lf 12868137) (lf 12868137)) (node (lf 6128983214411523140) (lf 15349719267364) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32409246441) (lf 17624978745382) (lf 32409246441) (lf 32409246441))) (node (node (lf 79499) (lf 15419383005238) (lf 79499) (lf 79499)) (node (lf 95803) (lf 45121580) (lf 95803) (lf 95803)) (node (lf 113245) (lf 6905913366551560) (lf 113245) (lf 113245)) (node (lf 6777679273082794040) (lf 8175717504284722) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7661178405) (lf 7258858749180952) (lf 7661178405) (lf 7661178405)) (node (lf 60658375) (lf 66649152) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 17624165571592) (lf 61196965) (lf 61196965)) (lf 220441))) (node (node (node (lf 19149321) (lf 202089) (lf 19149321) (lf 19149321)) (node (lf 31856089765) (lf 14588962711576) (lf 31856089765) (lf 31856089765)) (node (lf 8389164252632262) (lf 17486992433216) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16524545476812) (lf 6626778608066596) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 76309) (lf 17476664491032) (lf 76309) (lf 76309)) (node (lf 32258742440) (lf 8951007962242078) (lf 32258742440) (lf 32258742440)) (node (lf 111303) (lf 14527771484202) (lf 111303) (lf 111303)) (node (lf 34557252305) (lf 8386822664648746) (lf 34557252305) (lf 34557252305))) (node (node (lf 25443865) (lf 27691621440) (lf 25443865) (lf 25443865)) (node (lf 16794286651) (lf 32257925166) (lf 16794286651) (lf 16794286651)) (node (lf 48671) (lf 6485350165793800) (lf 48671) (lf 48671)) (node (lf 13378667733375068) (lf 7331843665856572) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 14107828777) (lf 11840182573080) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872648) (lf 34145369166) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62771943) (lf 6485625849009166) (lf 62771943) (lf 62771943)) (lf 208171)))) (node (node (node (node (lf 99975) (lf 202053) (lf 99975) (lf 99975)) (node (lf 31321318057) (lf 39907352) (lf 31321318057) (lf 31321318057)) (node (lf 8177645701663880) (lf 15417615614006) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489413298764681256) (lf 8386818906552334) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 104075) (lf 199029) (lf 104075) (lf 104075)) (node (lf 10633245968059406) (lf 23126890526) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 29663821) (lf 8459670142369870) (lf 29663821) (lf 29663821)) (node (lf 32409245359) (lf 8177090014781476) (lf 32409245359) (lf 32409245359))) (node (node (lf 48049811) (lf 13770113454126) (lf 48049811) (lf 48049811)) (node (lf 48590503) (lf 30108860456) (lf 48590503) (lf 48590503)) (node (lf 31765065) (lf 34418286640) (lf 31765065) (lf 31765065)) (node (lf 16808995413) (lf 8597654826151984) (lf 16808995413) (lf 16808995413))) (node (node (lf 10280713976038404) (lf 15420594372684) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740172337) (lf 14179598638126) (lf 8740172337) (lf 8740172337)) (node (lf 120549) (lf 7330599735944200) (lf 120549) (lf 120549)) (node (lf 34560926433) (lf 8599306777960516) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 43324037) (lf 218447) (lf 43324037) (lf 43324037)) (node (lf 25144153739) (lf 8949632767390744) (lf 25144153739) (lf 25144153739)) (node (lf 11687544482993220) (lf 15420031537216) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62773995) (lf 6626776460582932) (lf 62773995) (lf 62773995))) (node (node (lf 27824823947) (lf 215421) (lf 27824823947) (lf 27824823947)) (node (lf 32123999887) (lf 32253730846) (lf 32123999887) (lf 32123999887)) (node (lf 16520780028104) (lf 14311929716744) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195757137) (lf 7331016079339558) (lf 15195757137) (lf 15195757137))) (node (node (lf 24870464137) (lf 55658068) (lf 24870464137) (lf 24870464137)) (node (lf 16255315481) (lf 17477328732200) (lf 16255315481) (lf 16255315481)) (node (lf 128733) (lf 16248990390376) (lf 128733) (lf 128733)) (node (lf 66973427) (lf 8388197859500080) (lf 66973427) (lf 66973427))) (node (node (lf 24607806119) (lf 32263434352) (lf 24607806119) (lf 24607806119)) (node (lf 30789702341) (lf 28502960186) (lf 30789702341) (lf 30789702341)) (node (lf 28627557) (lf 8598474091169800) (lf 28627557) (lf 28627557)) (node (lf 220075) (lf 17624996046952) (lf 220075) (lf 220075)))) (node (node (node (lf 52236935) (lf 211297) (lf 52236935) (lf 52236935)) (node (lf 14642600485) (lf 8458288505067544) (lf 14642600485) (lf 14642600485)) (node (lf 8318658068976836) (lf 27681397824) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805829165) (lf 7329778860313636) (lf 16805829165) (lf 16805829165))) (node (node (lf 21258767) (lf 13424765463576) (lf 21258767) (lf 21258767)) (node (lf 29647401) (lf 16513910210590) (lf 29647401) (lf 29647401)) (node (lf 32939281045) (lf 16247770109988) (lf 32939281045) (lf 32939281045)) (node (lf 34557255401) (lf 7330466860392490) (lf 34557255401) (lf 34557255401))) (node (node (lf 49102491) (lf 14594750326842) (lf 49102491) (lf 49102491)) (node (lf 65895099) (lf 32257400876) (lf 65895099) (lf 65895099)) (node (lf 24422989) (lf 6624850704607240) (lf 24422989) (lf 24422989)) (node (lf 33356411) (lf 7331293373167672) (lf 33356411) (lf 33356411))) (node (node (lf 6587436553) (lf 10878110940184) (lf 6587436553) (lf 6587436553)) (node (lf 8106588688450694) (lf 52490312) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342725) (lf 6203738553337870) (lf 64342725) (lf 64342725)) (lf 204069))) (node (node (node (lf 27017941639) (lf 199021) (lf 27017941639) (lf 27017941639)) (node (lf 49633957) (lf 15413596438552) (lf 49633957) (lf 49633957)) (node (lf 8389164117101710) (lf 7262026287585352) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16317982808236) (lf 8315628480913444) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 18977855382532) (lf 13770109259806) (lf 18977855382532) (lf 18977855382532)) (node (lf 10774259140674578) (lf 15414400696350) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126675) (lf 16795916888106) (lf 126675) (lf 126675)) (node (lf 9023792654438608) (lf 8176266186360874) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 33305) (lf 30107549760) (lf 33305) (lf 33305)) (node (lf 49640620) (lf 7471617203530798) (lf 49640620) (lf 49640620)) (node (lf 114335) (lf 6204150064894984) (lf 114335) (lf 114335)) (node (lf 13378666925963324) (lf 8598481070491708) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 24874667685) (lf 11977606847512) (lf 24874667685) (lf 24874667685)) (node (lf 31327621831) (lf 55638100) (lf 31327621831) (lf 31327621831)) (node (lf 64872167) (lf 8315213211259918) (lf 64872167) (lf 64872167)) (lf 201009))))) (node (node (node (node (node (lf 9735) (lf 198969) (lf 9735) (lf 9735)) (node (lf 31319216807) (lf 11977622576152) (lf 31319216807) (lf 31319216807)) (node (lf 28104297097) (lf 34150087776) (lf 28104297097) (lf 28104297097)) (node (lf 15194181193) (lf 7330463102296078) (lf 15194181193) (lf 15194181193))) (node (node (lf 11565309168772) (lf 197999) (lf 11565309168772) (lf 11565309168772)) (node (lf 89647) (lf 20433661976) (lf 89647) (lf 89647)) (node (lf 13040393801) (lf 8459669337063496) (lf 13040393801) (lf 13040393801)) (node (lf 17075330639) (lf 8175440747327524) (lf 17075330639) (lf 17075330639))) (node (node (lf 55915157) (lf 26213937182) (lf 55915157) (lf 55915157)) (node (lf 16655124874386) (lf 23129511976) (lf 16655124874386) (lf 16655124874386)) (node (lf 126663) (lf 14526162438192) (lf 126663) (lf 126663)) (node (lf 9023792384942256) (lf 8319477576945706) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 20003) (lf 51181632) (lf 20003) (lf 20003)) (node (lf 66942639) (lf 14179586572334) (lf 66942639) (lf 66942639)) (node (lf 15491736383696) (lf 8315212405953544) (lf 15491736383696) (lf 15491736383696)) (node (lf 13449173917031518) (lf 17620152655932) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 99987) (lf 213321) (lf 99987) (lf 99987)) (node (lf 8174891678910600) (lf 7471614250740760) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28089931) (lf 14592989243446) (lf 28089931) (lf 28089931)) (node (lf 16524007557320) (lf 8388193296097294) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 105099) (lf 211321) (lf 105099) (lf 105099)) (node (lf 46489255) (lf 11978412153886) (lf 46489255) (lf 46489255)) (node (lf 28105874121) (lf 16521161138260) (lf 28105874121) (lf 28105874121)) (node (lf 34288293583) (lf 8601226628356132) (lf 34288293583) (lf 34288293583))) (node (node (lf 6565397) (lf 15416541873710) (lf 6565397) (lf 6565397)) (node (lf 48064167) (lf 7893828866436136) (lf 48064167) (lf 48064167)) (node (lf 56994457) (lf 16246165788732) (lf 56994457) (lf 56994457)) (node (lf 64349412) (lf 8316454725253168) (lf 64349412) (lf 64349412))) (node (node (lf 15691170269858) (lf 15421642156099) (lf 15691170269858) (lf 15691170269858)) (node (lf 35395) (lf 15416549228590) (lf 35395) (lf 35395)) (node (lf 124647) (lf 8597649457442824) (lf 124647) (lf 124647)) (node (lf 34560663776) (lf 17624986609732) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 43330181) (lf 217429) (lf 43330181) (lf 43330181)) (node (lf 8245123388097674) (lf 15413589082136) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 54893259) (lf 14183613110336) (lf 54893259) (lf 54893259)) (node (lf 62772939) (lf 8597101312237588) (lf 62772939) (lf 62772939))) (node (node (lf 27829026447) (lf 213375) (lf 27829026447) (lf 27829026447)) (node (lf 8385998717799566) (lf 7471615056047134) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 109267) (lf 14522665423892) (lf 109267) (lf 109267)) (node (lf 15195230801) (lf 8316453383075878) (lf 15195230801) (lf 15195230801))) (node (node (lf 7612489329617032) (lf 83576) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 10981929802813464) (lf 8458290652551208) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 108235) (lf 34421712492) (lf 108235) (lf 108235)) (node (lf 16271600233) (lf 17623370747952) (lf 16271600233) (lf 16271600233))) (node (node (lf 6415535501558918) (lf 6062590089247768) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8036082504795268) (lf 53516352) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625445) (lf 8599298724896776) (lf 28625445) (lf 28625445)) (lf 211217))) (node (node (node (lf 52252295) (lf 197987) (lf 52252295) (lf 52252295)) (node (lf 46488235) (lf 7895475986406424) (lf 46488235) (lf 46488235)) (node (lf 6020685853485732878) (lf 17483234322496) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6561611630827837484) (lf 7330053738222628) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 18702447680520) (lf 14044985595928) (lf 18702447680520) (lf 18702447680520)) (node (lf 32392961705) (lf 8458014432464926) (lf 32392961705) (lf 32392961705)) (node (lf 45639) (lf 14523476500522) (lf 45639) (lf 45639)) (node (lf 32409232049) (lf 17615852953642) (lf 32409232049) (lf 32409232049))) (node (node (lf 113301) (lf 17480968371258) (lf 113301) (lf 113301)) (node (lf 49108635) (lf 8949360573836332) (lf 49108635) (lf 49108635)) (node (lf 115421) (lf 6485212726839304) (lf 115421) (lf 115421)) (node (lf 66975467) (lf 8317005554812984) (lf 66975467) (lf 66975467))) (node (node (lf 7663276581) (lf 7048439709847576) (lf 7663276581) (lf 7663276581)) (node (lf 14114132549) (lf 53538892) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 8314800894396430) (lf 29151847) (lf 29151847)) (lf 202023)))) (node (node (node (node (lf 71301) (lf 211265) (lf 71301) (lf 71301)) (node (lf 24876765861) (lf 39878680) (lf 24876765861) (lf 24876765861)) (node (lf 29180138121) (lf 66649208) (lf 29180138121) (lf 29180138121)) (node (lf 15194165801) (lf 8597100506931214) (lf 15194165801) (lf 15194165801))) (node (node (lf 13766483841668) (lf 209263) (lf 13766483841668) (lf 13766483841668)) (node (lf 6589009423) (lf 22590017566) (lf 6589009423) (lf 6589009423)) (node (lf 25469519) (lf 8458432923343948) (lf 25469519) (lf 25469519)) (node (lf 14925209135) (lf 8175715625236516) (lf 14925209135) (lf 14925209135))) (node (node (lf 14430743) (lf 12529536101416) (lf 14430743) (lf 14430743)) (node (lf 7664848407) (lf 7259960408300584) (lf 7664848407) (lf 7664848407)) (node (lf 111193) (lf 15971284734000) (lf 111193) (lf 111193)) (node (lf 64875251) (lf 17624979793962) (lf 64875251) (lf 64875251))) (node (node (lf 85667) (lf 15420057501768) (lf 85667) (lf 85667)) (node (lf 66940575) (lf 23385374766) (lf 66940575) (lf 66940575)) (node (lf 54885) (lf 6908249828777992) (lf 54885) (lf 54885)) (node (lf 34560929519) (lf 17623373893692) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9703941) (lf 212301) (lf 9703941) (lf 9703941)) (node (lf 14376785419) (lf 12802240574488) (lf 14376785419) (lf 14376785419)) (node (lf 61710027) (lf 15418152484922) (lf 61710027) (lf 61710027)) (node (lf 16524007542952) (lf 8389842563551246) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 27425576068) (lf 217465) (lf 27425576068) (lf 27425576068)) (node (lf 62743215) (lf 25005945886) (lf 62743215) (lf 62743215)) (node (lf 32401366729) (lf 14522662278152) (lf 32401366729) (lf 32401366729)) (node (lf 8953355324476590) (lf 6204154091426854) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14955029) (lf 26218133550) (lf 14955029) (lf 14955029)) (node (lf 64843431) (lf 14041341788200) (lf 64843431) (lf 64843431)) (node (lf 47691) (lf 34409063996) (lf 47691) (lf 47691)) (node (lf 64342228) (lf 7331842055243824) (lf 64342228) (lf 64342228))) (node (node (lf 85543) (lf 28505337940) (lf 85543) (lf 85543)) (node (lf 100933) (lf 27428165686) (lf 100933) (lf 100933)) (node (lf 120515) (lf 8316449356544008) (lf 120515) (lf 120515)) (node (lf 203659) (lf 8390126299830352) (lf 203659) (lf 203659)))) (node (node (node (lf 10228231) (lf 213335) (lf 10228231) (lf 10228231)) (node (lf 6588487205) (lf 17475181248536) (lf 6588487205) (lf 6588487205)) (node (lf 31864494789) (lf 27411912768) (lf 31864494789) (lf 31864494789)) (node (lf 8812479994762410) (lf 8316450967156756) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14179607584394) (lf 221567) (lf 14179607584394) (lf 14179607584394)) (node (lf 17064495) (lf 7190414955148318) (lf 17064495) (lf 17064495)) (node (lf 109141) (lf 14523474927652) (lf 109141) (lf 109141)) (node (lf 12955629021863984) (lf 8317827772620838) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 15480331) (lf 13425310200886) (lf 15480331) (lf 15480331)) (node (lf 48589976) (lf 8459665042096168) (lf 48589976) (lf 48589976)) (node (lf 104091) (lf 6202225919532040) (lf 104091) (lf 104091)) (node (lf 13237654830239832) (lf 8601365677923376) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 8104935922943110) (lf 10878095211544) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 20746823) (lf 62971968) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 17623360262152) (lf 62247653) (lf 62247653)) (lf 206101))) (node (node (node (lf 19141127) (lf 209251) (lf 19141127) (lf 19141127)) (node (lf 62216875) (lf 7895888303269912) (lf 62216875) (lf 62216875)) (node (lf 28105873039) (lf 17484844941376) (lf 28105873039) (lf 28105873039)) (node (lf 32408717997) (lf 8596691142857764) (lf 32408717997) (lf 32408717997))) (node (node (lf 47000211) (lf 21917397016) (lf 47000211) (lf 47000211)) (node (lf 16516476655784) (lf 14040012199966) (lf 16516476655784) (lf 16516476655784)) (node (lf 6165082517612825622) (lf 14525087119402) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557254353) (lf 7331291494119466) (lf 34557254353) (lf 34557254353))) (node (node (lf 15277104901262) (lf 26894700608) (lf 15277104901262) (lf 15277104901262)) (node (lf 8809037429298330) (lf 45645870) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 49759) (lf 8174062599686152) (lf 49759) (lf 49759)) (node (lf 17488499299514) (lf 8390123078604856) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14107824677) (lf 23125317656) (lf 14107824677) (lf 14107824677)) (node (lf 14114132489) (lf 30118821966) (lf 14114132489) (lf 14114132489)) (node (lf 29150759) (lf 7329775907523598) (lf 29150759) (lf 29150759)) (lf 197931)))) (node (node (node (node (lf 71303) (lf 222127) (lf 71303) (lf 71303)) (node (lf 31321313957) (lf 28494047256) (lf 31321313957) (lf 31321313957)) (node (lf 7614145052117128) (lf 14043220836406) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489131342348980264) (lf 7331287736023054) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 73355) (lf 216433) (lf 73355) (lf 73355)) (node (lf 14910510631) (lf 7892865451577374) (lf 14910510631) (lf 14910510631)) (node (lf 21273161) (lf 27412983884) (lf 21273161) (lf 21273161)) (node (lf 6597218146260130862) (lf 17617461999652) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 40185479) (lf 15415754145832) (lf 40185479) (lf 40185479)) (node (lf 10915271776422934) (lf 44073000) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 23374361) (lf 16383601597488) (lf 23374361) (lf 23374361)) (node (lf 16808995443) (lf 8175442357940272) (lf 16808995443) (lf 16808995443))) (node (node (lf 10276865685341188) (lf 26894727240) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 34140155038) (lf 7895341500241966) (lf 34140155038) (lf 34140155038)) (node (lf 58987) (lf 8597099701624840) (lf 58987) (lf 58987)) (node (lf 66975471) (lf 17624179203132) (lf 66975471) (lf 66975471)))) (node (node (node (lf 18106885) (lf 213327) (lf 18106885) (lf 18106885)) (node (lf 5372024290913567754) (lf 7894101596861464) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14649955909) (lf 14045636759616) (lf 14649955909) (lf 14649955909)) (node (lf 28628523) (lf 17623898707982) (lf 28628523) (lf 28628523))) (node (node (lf 20733455) (lf 211325) (lf 20733455) (lf 20733455)) (node (lf 32123999911) (lf 27690310686) (lf 32123999911) (lf 32123999911)) (node (lf 32405562061) (lf 15349711927304) (lf 32405562061) (lf 32405562061)) (node (lf 8953285932850350) (lf 7330466323521574) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 20574972553) (lf 83520) (lf 20574972553) (lf 20574972553)) (node (lf 8739122713) (lf 16515252387880) (lf 8739122713) (lf 8739122713)) (node (lf 114397) (lf 16795923703876) (lf 114397) (lf 114397)) (node (lf 31254071) (lf 17618538891312) (lf 31254071) (lf 31254071))) (node (node (lf 5299825134215644166) (lf 30115950688) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336398889988) (lf 47771702) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 100003) (lf 7331836686534664) (lf 100003) (lf 100003)) (node (lf 209815) (lf 8390129521055848) (lf 209815) (lf 209815)))) (node (node (node (lf 37556871) (lf 212315) (lf 37556871) (lf 37556871)) (node (lf 14641550885) (lf 13764328984600) (lf 14641550885) (lf 14641550885)) (node (lf 58038981) (lf 15420836846656) (lf 58038981) (lf 58038981)) (node (lf 16806894125) (lf 6203878945082404) (lf 16806894125) (lf 16806894125))) (node (node (lf 21241353) (lf 13423691717656) (lf 21241353) (lf 21241353)) (node (lf 17064493) (lf 14039999610910) (lf 17064493) (lf 17064493)) (node (lf 6128138514200037396) (lf 14527769911332) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557255405) (lf 6486041923969066) (lf 34557255405) (lf 34557255405))) (node (node (lf 95899) (lf 26221248570) (lf 95899) (lf 95899)) (node (lf 8202774059) (lf 27425544236) (lf 8202774059) (lf 8202774059)) (node (lf 25475669) (lf 7328125834763272) (lf 25475669) (lf 25475669)) (node (lf 13237654827085880) (lf 8316454993688626) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 5513169417) (lf 7469964983286808) (lf 5513169417) (lf 5513169417)) (node (lf 52792967) (lf 28506630216) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 17624970881032) (lf 64346853) (lf 64346853)) (lf 198949))) (node (node (node (lf 19157513) (lf 204137) (lf 19157513) (lf 19157513)) (node (lf 49636013) (lf 8951419473799192) (lf 49636013) (lf 49636013)) (node (lf 7825252091006094) (lf 32567360) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16524545476780) (lf 6908253586874404) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 18969802318852) (lf 11841668929566) (lf 18969802318852) (lf 18969802318852)) (node (lf 7933290003) (lf 7895889108576286) (lf 7933290003) (lf 7933290003)) (node (lf 126681) (lf 15971283161130) (lf 126681) (lf 126681)) (node (lf 34557252273) (lf 8597928898754602) (lf 34557252273) (lf 34557252273))) (node (node (lf 33311) (lf 27669333568) (lf 33311) (lf 33311)) (node (lf 16793237037) (lf 45674542) (lf 16793237037) (lf 16793237037)) (node (lf 115423) (lf 6626087655197704) (lf 115423) (lf 115423)) (node (lf 13378667733375036) (lf 8176268602279996) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 14105727497) (lf 23393754136) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877871624) (lf 30120394836) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64869095) (lf 6626363338413070) (lf 64869095) (lf 64869095)) (lf 212269)))) (node (node (node (node (lf 75403) (lf 204101) (lf 75403) (lf 75403)) (node (lf 31319216777) (lf 39909400) (lf 31319216777) (lf 31319216777)) (node (lf 8177645701662856) (lf 24459116598) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407670441) (lf 17617456232462) (lf 32407670441) (lf 32407670441))) (node (node (lf 44899979) (lf 200053) (lf 44899979) (lf 44899979)) (node (lf 23802500775) (lf 8456090287101982) (lf 23802500775) (lf 23802500775)) (node (lf 15192072777) (lf 15420844195918) (lf 15192072777) (lf 15192072777)) (node (lf 32409243343) (lf 8317827504185380) (lf 32409243343) (lf 32409243343))) (node (node (lf 41758343) (lf 14044991363118) (lf 41758343) (lf 41758343)) (node (lf 48590487) (lf 32256352296) (lf 48590487) (lf 48590487)) (node (lf 23368217) (lf 16383602121778) (lf 23368217) (lf 23368217)) (node (lf 13096848487663700) (lf 17616928272432) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 10280714512909316) (lf 16520106008652) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17070649) (lf 7895891256059950) (lf 17070649) (lf 17070649)) (node (lf 124645) (lf 8315762161771528) (lf 124645) (lf 124645)) (node (lf 34560663776) (lf 17620154753092) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 51712645) (lf 221519) (lf 51712645) (lf 51712645)) (node (lf 25144678027) (lf 13764315349016) (lf 25144678027) (lf 25144678027)) (node (lf 11688643994620996) (lf 16519547359296) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 65919723) (lf 7330463907602452) (lf 65919723) (lf 65919723))) (node (node (lf 27829018251) (lf 217469) (lf 27829018251) (lf 27829018251)) (node (lf 45960847) (lf 41480222) (lf 45960847) (lf 45960847)) (node (lf 16522794081484) (lf 16246152157192) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195757105) (lf 8175441015762982) (lf 15195757105) (lf 15195757105))) (node (node (lf 29173822089) (lf 55674452) (lf 29173822089) (lf 29173822089)) (node (lf 8739115545) (lf 7191378370007080) (lf 8739115545) (lf 8739115545)) (node (lf 113307) (lf 16386429344872) (lf 113307) (lf 113307)) (node (lf 66973415) (lf 17620149510192) (lf 66973415) (lf 66973415))) (node (node (lf 23532490375) (lf 32263436400) (lf 23532490375) (lf 23532490375)) (node (lf 28641168005) (lf 30113579066) (lf 28641168005) (lf 28641168005)) (node (lf 30724709) (lf 17618528405512) (lf 30724709) (lf 30724709)) (node (lf 222127) (lf 17624191786092) (lf 222127) (lf 222127)))) (node (node (node (lf 39657095) (lf 213345) (lf 39657095) (lf 39657095)) (node (lf 14645748269) (lf 14039205845016) (lf 14645748269) (lf 14645748269)) (node (lf 106063) (lf 17482429013056) (lf 106063) (lf 106063)) (node (lf 6561611630829422668) (lf 8174203796737060) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 25097) (lf 13425302336536) (lf 25097) (lf 25097)) (node (lf 29655601) (lf 21237891102) (lf 29655601) (lf 29655601)) (node (lf 8600134121530564) (lf 14522670142502) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409244369) (lf 8174891796815914) (lf 32409244369) (lf 32409244369))) (node (node (lf 49100435) (lf 15419384053818) (lf 49100435) (lf 49100435)) (node (lf 33738290859) (lf 45150252) (lf 33738290859) (lf 33738290859)) (node (lf 32815701) (lf 7328538151626760) (lf 32815701) (lf 32815701)) (node (lf 32831035) (lf 8175718309591096) (lf 32831035) (lf 32831035))) (node (node (lf 14105727527) (lf 8947708622027800) (lf 14105727527) (lf 14105727527)) (node (lf 102985) (lf 52492360) (lf 102985) (lf 102985)) (node (lf 64342693) (lf 6485213532145678) (lf 64342693) (lf 64342693)) (lf 207141))) (node (node (node (lf 27022135943) (lf 200045) (lf 27022135943) (lf 27022135943)) (node (lf 31859235493) (lf 8952244107526168) (lf 31859235493) (lf 31859235493)) (node (lf 107089) (lf 7895344989902920) (lf 107089) (lf 107089)) (node (lf 16524543891628) (lf 8385997225615396) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 18977856170500) (lf 14044987168798) (lf 18977856170500) (lf 18977856170500)) (node (lf 10774259677545490) (lf 15414401744926) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108183) (lf 34415137834) (lf 108183) (lf 108183)) (node (lf 9023792654438576) (lf 8317003675764778) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 49689) (lf 30115938368) (lf 49689) (lf 49689)) (node (lf 49114799) (lf 7893829671742510) (lf 49114799) (lf 49114799)) (node (lf 115297) (lf 6626362533106696) (lf 115297) (lf 115297)) (node (lf 130687) (lf 17618542037052) (lf 130687) (lf 130687))) (node (node (lf 22726658697) (lf 7259958260816920) (lf 22726658697) (lf 22726658697)) (node (lf 28104298121) (lf 34146942036) (lf 28104298121) (lf 28104298121)) (node (lf 62770855) (lf 6274931931766798) (lf 62770855) (lf 62770855)) (lf 197939))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442db060e8883e0fe842e6bc96026e08bda0da997611a4f6f3db9109820d1663f150130c6901144ec4d244e5013126901181fc31a0258bc20d5607b0c68bbe021835581dc2ca6af60733d78fcd437cb323db90dd80ec83e6c8831a126a07280e9b0581cc49a20f9b220c68136021835a2ce8bb61249b8612f86b66d5606f134848d81acc6e11960633939b8d817ccea816cc7e3208aa57e7c49a7e7605713e9b55814c64e580604f3f191663fd603b129a0176e180868155feb0c68bbe389835a00886097e7c46665ecc6e1409b8565dcfca45a8fe120fc83e65cc3f644f51430fd831a14f91420d48b362cea04d450c01a00783962d2848d44fc4e644ec31a404c0860d24f972ef8e3d3dcc31a0d6483f20f9b8e2ef84e638fc31a318c0860d6483f6bc84e60c6883e3189b82109a061318c4e638f9b3a185a03a6d18f626d5830e2f683c63188ee66e19b922ed8de233b8c6631e8c866e29b0614b8e466ab81220688fca3d68fe211c86ee11a4e4715685e1318c4e680e9b460f18bda3a68b7e8149abe3e58c321ef9012391913a3d58fc63184f630c6a015318c4e680e9b463a68b7e8149abe0f18bda3e58c321ef901239191423d8903e30a86221878e2a65e997265d913e3859b6e1d3806a1f587c21dc89de4288f7241c91928178c625ac8cb26e14e171d480962f0878d318d10e4338d722f68b7e0c3997a2ed8cf23198c7a3218b326e29b063188e160688f0234c8846232513f8149abe21a913e6db874e01a877144fe05265d87520258bc21e48ad22718a4644f88b26e1513f35c8d766e49b8a43bcf263d3501326789a66db8f9f1d480962f087913e5c4e680e9b463a68b7e8149abe0c690e63d6913e39189a63e5483f6bca0526af84e680e9b463e783a21099b822df8e9a2f6883e26789a66db87520258bc21e487be30c90ee3d89016816483f6bc84e60c6883e3e5db6e0259fe920fcf9e1099b822f684e680e9b463a68b7e0e8830e8149abe01a901235c8c2a43890e63d58f5a3f18f9620f800e07e50138149abe01a875e1d38f9e1099b822f684e680e9b463a68b7e0e8830e7e78f563f1836a81690124058f5a3d8903644f90ee1db8e4681a8c29816e05a6d1606b139a03a6d18e9a81a9b8632b96bd81acbb633b8c7a3218c617e7c74e2df9032438913a1dc8c2a391886a7e74f9f8149abe139a03a6d1a0326db874e2e4806a269a06a6e08e9a2f683c681b8e463e78fc63d59032438877230a886a35c9f9f32a8cf66e14f9f6d183c62f6830e6af836a20f850e00385da35c8c2a4398f5a3e59f9e07d4f673d98f9d81bc3c62f6830e44e913e3d58f5a3f190e60da8c2a1438d72176606b139a0670c6a0632ea834d817cad6272500f4598fdd38fc30e8149abe139a03a6d181da386861a17e8ffe3d5903244e900e80c9b6e1d38b9201a89a638f876e3a687be6e09b9237b8c5d403c4e680e9b46186830e386a0526af81da17e8ffe3d5900e0e884266e08e9a816df9e1a46053139831a023a0526e1a0572ed8359400cfca45a9001814c08e139831a0d68bbe8149b066e382ca6d58ee612c96c1814c4e60c69f9604d8542123604f0e5802e123604b292a0472b589c5810d14a40e603b021a03980fc542121603b107a0370c6834980cc31a0258bc20d4602f4528fb580acb8e019833d809cc9a0518491435cf5e4358b31808cc92123601f331a01b3f7916643e60171ac860218180222cf835933fcac62918b0d141c50633dccf62ce8cfd068c312028852a0db419f067802e06859073898e5563ee01663e9902242990563ec93a24898f94f1c68219c86864f16017251892e245991d804d43a03a97b9803c09e2f6836d573c1462a950572e88e493dec13e32184953ddd1564569025307cc1e54995d230695cd276d15e4588f763de90563e987ea27682696ddd13241556036bc9b221449b0554dd56655f8c1655e4c63318852e6e287ce6dd4c636c187ce6c04c1f30795363059531307cc1e3089601317cc622cd8c5d802cdf617960072bb898e2918a19800c3be0e99add7ffcaee254885223b5ffb0a882dd7f2caf27f25a136849a0e2865ff71b086122d684957fccc961234edb1b78ed73b68ed62dc483f2f6837120cc83e27a88317fbc31a7facbc20d64c8f14381667fa4c8b3238c8a2a95feb4e4816e4ea5fe70a982aa0145fe329682917f7d0be30ed1764214c3730e8b1a30d5fdb21188797f5c86223e4f132bd8a1a3c48aa541ecf7a41e5fd32bc87a6214894e23b5fcf2bb895a7f2c7a623d5fc71e98aee25688ed7f0caee2598aca2c25fbf21488b935acc921254d6735a8b4a3594297121848e0ab8c963268aa50a0c29627c82817eecc6e3305fb72f38c7234b5fb3161839d7ebcba23135fab290867a3a95fa73608d7a7c45fa37e883060bb95f97e8d5be0bc98d55dbd43a5e8866e5db5f9f6af825e6d15f9b6e29b8635f9b2104cc13204e8aa57e5cb622ce9f9302383597e3c1de1825f8b0c28335) (ReplayFast.packedGroup 6 0xe083323eb9aae459858a4009b8913cc4f21be5b8f12686f93f1c0066b6832215085766c89b8a2f7a0ba3f191663eb838212d84ba6d59b861ad835b32181360d641430508aa56dbc13680f5b3b157a0ce6ce43870c983856cec0066b6830a143855a11a81226ab5abf2d68ced65ecdda2e78bf61038c51400cc7240056036e29aae3fdcc7214c812211a4fe31548bf6103a08d0e0c0066b6830a0e04333028852a0c28fe20db8b1a2c983323fd90413f8c30a3f18fca459916a3eb8fe20cc8b1e410510b02f8a1943ac1de180c3261805043048852a11a500314b8bde8304fff37285e5271cac62714f6304f8f613fec1360574ff74038fad3f7d0b64104f63151848d3d7e0823eb4f5b22588b62a94f572eb8e4d38fcba23934c6315685e526ec7ae014483f1d389a61db47970c28331117c3262d28b5a0e78032184438700b803e0e78b4e18443830e09b8e0e19b862e383310e1c0066b6830a0cb8bae0019ada015806e0199b6e6af875226e87950e0c30a2e583310d6c4de12443472928a190afc0ce0e6400720f9b223ff80060fe9b460d19b561ce82be11784026e0a0be6c1831280e83a20c685026e18c6e3648b7a3fe85c23b98ff66e38f563f7a0d67e79b3a1aa864e38986050d1c4fa11742bf117a0be6c1883e0d6a0526cea08631882be5dd434304b81910afcc623ff80060d683820e1883e82fa0526c19b221459aae11783420d1831a49c84fa04b82be3b64c6320f9b223ff80060fe87466d1445f3ff80060fe9b4620f9b221d1845d13fd14a43a435b001a0be6c1883e6c8831a0d6446331e8ced0afc2be014445f80e96a90d6c51a1459b8a6ab8bfe0309fb1001c83e6c880066d587423ff83a280ea0be6c19af220f9602117842e6e08bda0d6a0c23d58ff66c885c23649b861408ffe117842e6e0883e6c883a280ea0be6c19af25808bda0d6a0c23d58ff61708d866e28d926e18c7a2ed8d7233b400713e800611786323d8435b82f9b0631b9b862ed831a318a0be65e9b05001daf26ce8ffe0e8a0be6c1883e580845e10b9b822f680063f88f5a3f281a26ab8fde3d58ff680e9b220d684621629b8a36185c21d0a055118cffe0d1a0be20f96026c183126bc83a2117842e6e08bda6ce80063f88f5a3f2836e003800a3f98f5e40184fe6d586ae17f8e12442435b82f883e580a03a5a99af23ff83a282f9b060c4883e580845e10b9b822f680063f88f5a3f281a26ab836e00380023f78f563fd8f9280e9b221629b8a36185c21d082fa6d581ee81d40076bc8ffe117842e6e08bda82f883e5809b060c4a03a0e8831a83584621aba0ca6d58e3e3f18f563e4900211a800600480860b2835a6af8bc22ef81fa7e69b6d400e0be6c1831a31ba01538fdaf23ff845e10b9b822f6a0be20f96026c1831280e83a20db81a20029aae11a858a83344630c484661188b2e00280120db900217f445f82f883e5809af26c183123ff83a26d184522eaa0a61179b3a186836a3f28f5a3f88e3e835e0be6c183128219f9d834cbaa38f5f9b2699b8d117c45e6d1a03a7e696a9830c3123f18fde0db800a11a5f9b20f9b221ce9b561ac86f9117e0a66d1a0be20f96026bc9b060c4a03a3ff83a26c8845e6e28c72830836e002846a3f78f563fd874682f8ffe20f960280e83a26c885c21409f99830e03a3ff83a220f9b223f18f563fd84fa1409b567e6873a170445f3ffa0a620f9b4682f96026bc9b060c4a03a0e8845e185836a3f28f5a3f8a0d26ab8122835445f20fa0be5809b060c4a0c27e7a0de117a0d9837e0be20f96026c18312830a03a835d97a11a60c33ff883e114a0a66d1a0be5809af26c183a26c88fe23d68fca0689aae8309b561cea0d5830c58a0c686b21818b5a3579b91829c83e6d19b22830a0a61cea055836e0be6c1831280e831a7e7846a1aa81221819aae38984fa140858a6e39b566e18ee65bc60a76bc8bde6e2a0be20f96026c8a0a6835c58a5b760d382f883e5809b2216287465b760c3021883e3ff831a1148baa0d660633f9a072068510b386a06113fcffe10b9b8282f883e5809b060c4a03a6c884fe6e1a0c231b8d9244296ea1858e0e3c986f61ca60cf31c9b89832e03a5a960bf134831a82f8baa3184d5f2fa8dba35760c72ed8ced81bcc920c6813e15ea06d830c83e6c88ffe10b9b826e18d920fe9af26e28e0214896e982fdb8280e883e6c8831a134808604d835a2ce8bb61239b8615d8d9238096b982ec30e143836e02885726ab60b73618c2982ccc962a960af452910182ac49a38f60a706c9aad828c7521e5c8b21e5607b1d38b9226987717e4c31a7e44fff021a0793ead1663ff4f7f3df8fa9451cf6645143570c68baa0d5607b0d29b5681e9b8e0c6a07e0d58baa2ed9b8220c9b863b996465ef8c22606609f3a69641826c31a0d560971d48795824c0ce2864d5f3c98d5d3feccc21708ffa43f434b0c6808613e8349823c0c20e54ffb45a8ff9822cbbe0d3c31a0d360871aba055)) (q (ReplayFast.packedGroup 6 0x7ea914e454909a30e87c626a5ff72e19f897fbcaae38e8ade7f789b17ecc2360795b6f2e9878d1f8ce9e27587e1462c84623151773aea0b945ace16115516701d807e270515b091915702e8a1928fcac62c2423b08e8051276ca3e27642970c882951fbca261fb51330219fed447c3267fd511b257a0d50cdcb9a0cd510f2bea0c143fc4ce6db50430c390413ffc55e3ff50f70eea001436c3ca80350cb0c4a0692c0c30a80a43670c3836517ec31e7ec43170c585f917fc31617f45f70c585f50dbc30e0db436b0c3836911ac31211a446f0c4846d119c312119476b1d387691dbc74e1db47731d387710cfc30a0cf48cb2b888c926cc98a26c49ab26289a92b7cade2c04f032b98f013c1cae63c14f0f2b98f0d234cae223448c72b888c5233cae2233433b0c283390cbc30a0cb509f432909d42ad16a42a503745a90353ecd16a3ec50d345a90fd418d13241849df45689dd433d15a45550a345d90a1417d1764174fef45d8fed429d18a429501b406911d42dd01a43d504740690453e1d0b63e1501744690153e6d11a3e64b334598b3142cd1664434b334338b3142bd0da2cc50ab4348b3129ad0b229a50a742a8a69428d0ae29a49df42889dd427d0a62774f6b42789dd005cf6a005618b2f683730c3837124fcade24f4f0b2b98f097eace6a7ea4ad32638ad181ec06a81e4ff70c48ff53d8c3223d8608f0c7a08d301c3223015ffb2be9ff93dec3223de5ff30c89ff17f5caf27f54d6b0c88d691e1c7521e147931d48791079c99a07943530c683510e6c31e0e6439f0c7839d121c3221214b172bb8b152c3caee2c34b0b2bb8b090e5c31e0e543930c783910e3c31e0e349cb26389c9270c98e27048671d688651e2c7521e2478f1d4878d23bcaf223b47bb1d587b9125c322125448b0c88489124c322124448f0c8848d23ccaf223c48eb2bc88e923dcaf223d48fb2bc88f93cdcaf63cd460f0c9860d184c326184460b0c98609181c3261815f8f0c99f8d0b7cafa0b760af294a0ad0d6c3220d64fe30c78fe1809c322809514313291417f0ca527f06187014a03e08982851fbc92e1fb61832b38b132bb8a522c4617f2b38aee29489722c3617b29e82d185dc7aa286617300c821985bc072043616b2858289859caf21e98a19855c80228660af2bba15540ee0ae40e616346090674329065857d092460504f1e79fda1f9904e417615b0d89d957e7df9e1f861572b289662c3615345c8ef1853caca25488b9852d1523a74f773dd8749414d15a41461473ab9187453914b4628ae64618f01401d14a40160533b1a0511fbcc2203b87621fb614341a904926bc98a26b613f2bb8b1184ec79e1fa512b3699156456912984dc2820a182321a660d71e9a0d584cca120a1612f2519e71424d0ca424612b2bb8a562c4506b4629069829c322829612781d91211ddc98e1dd512f3088a3a03b879e24587e940bd13244b4ff340b8ff1846cea645ce11a45c61238089021847e10e3a9611b45d9151845c20e08c8a4e0a261132628e3a26c610f30e9151842ce667e6604b263a049841c98a1d889a9840ceba81460ff01c815d402d18a40260572b5a05583ee076453509b462909a2776047263a04583dcaee25c8a522c2502b40b902983cd19641dd13241d60ef3058caa7c460eb28e8c163ab60bb2b9a0b924fca3224f8b01839cbf631560e304c8051271c98e2714fa34568fa1837ccaa7e060db46185be462901e1d260d735188e93b2cece3b28b71833c53279460cb2e78ced26fc98e26f50c743290c5830c23e047c7ae286411b046801a04760bf3af86ea3bc60bb3448f056e2cace0b450876e29085829cc86123608742ea0774629185815c20e0b460532b98e723c0603f0828202014603b1e98839808d17645c60171fb9f9f421904f45d904d422d15a4225f9b2b98eba6b68f026e3d1726e2d1764635b4708a82896cec2320a25af343190ca4585adb3ae8ef133fcaee33f433701b83352b4ca4a2b589c11ddcad21dd89c1301c13615ba021300cc063008a190afc31e30182bd580cb622d280b60e54fa745890ca3e950033ea8fad3f3cb9e3144fb72e88c5113cc49a33b44732d38e4d0e0cb5a393437714380066b6830a0e083a24009b063ed849e6c8854e156855e6bc9aae6e283aa028812231c8bde6d184f211c8fe64528fce0dd44f30019ada4009b063ed84ae6e1849e6c884aa6d586aa13c50030e080066b685421599b220e99af13edc3820019ada0c28fb64528fe66ce9b220e99af2160857e5804fb70e083a214380066b6830a3f38fb6153855a1579af26ab9b8a0ea80a22f79b460ddc3763f1c6161a64fb70e083a20019ada6c883ce0e99b466bc863a1a643830019ada0c28fc66bc854e159858215f9b226c19b8a6ab849e3fd8fe64528fb60e04fc77e69b563f19b0614380066b6830a6e386aa400849e6c8855a1579aae6e2812231c8bde81884717e6cfc66c180066b684aa4005b8f6e390033f19b060019ada) (ReplayFast.packedGroup 6 0x2bb8df63d2649f2fd8dd23f3649b2088115925cbf60e6649302d80ae163648f0528051922d5b61d895a9921cbf602d8399920cc6e11a647f63682f2570601b8068ff55cecd0e5ce647b2ff839191dc0c20e3647305a970d91bcc6a331646b2309fb5919c0b60e5646302d838d587cd12343961d589d6263489691917cf5e90e645b2a28a862bd8afa1cb873611d86dd915c09e90c64532ff8395913c09e0dc644b1f78c2d905caf22be812e905644731c84698d2cb863618bce8d28795910cd8690fcbce30b643b028853690c643714ba4332f7836d336ccda2dc642f04b819590ac0a22f6836d909c13e35a64230dba41f30ba41b42d8fd9905c0ae065552f905952e0bf9389905c2f20b893d5904cbfe823640f0f583e26c5640b04f856a12364070179f89900c80e38563ff15e848d2c6cb1a2c98cc58fecd223c163f71e7890e23242f70ba82f652263f32858f362ff8582196839d8fbcc7a33a63eb2058ba601f8791892ca2689263e728c890e2b763e328c8ab62b763df04d84958f6c07e2e988161e363d7152848d8f4c20e27063ab8ea9d0e72f83c26b763ab8ea83aa0f69af58eadb4a0eb9d7d58fc7be313563358f8c1658c5ae76b983d60ef83ee6b05ae78ea83e20ec9ae58eae3aa6b263cf8f39de2747849e79263cf8f384a212d9cd18f3dcf612a9dbd8f2cc928a163c707786118f0c25a03c63bf0ec87958eec3b20ef9ce98edcdaa3f363b34db8c164c763af22a897d737dcde75384a674063ab0f29cad8e9c42280d63a32ed834d17ecbfe17e639f2b18a4684f639b24d894a52e63972ac8add8e4cb462da8e4d8e3c18605e80518e2c9768e1ce0e2398dfd8e0c31e0c6844d8dfd57e39a95598decb3a35863772b589bd5abe37632b8caa5ab63775f48cb25b0637329988c53d5ce263d5636f3938bba2704777260877625f636b21880511ddca4a1dd636732088658d8c08202289c18d7cd221e78846877635b1bb98098d5c1be79662eb021a2e98d4cebe3bc634f04b81998a3c93a8a3634b30ba34742d8fc18d0c2a22b682d18cfcb5a395633b89887697ecc2b27ec63373a991723be63330a882d18cbcf8643c632b239897d8c9c846233610f08fa10d8c8ca2a28e94a18abcaca8ab55a33af8caa3bd547756882e251d624b2ae876289262e38b897ed8c7ce6a8ae631b32e8ef58c5ce3a5fb631312784ba12d9de58c3c4aa12b9e4d85cc01a85c630b023a3072ef8f718c0c01e00f821983ecf0a83e8ead821e0862b762ff2ae89b12fcc81a1fe8a192fbcbf22fb8a198becaae26c62f724aa0158bccaba220a18e26c43130c4849e0cd62ef12a84b6773514b4528add8bacbb61408f718b9c2e250c62e350b82ea55c62df399a2b98b6c76226b59232af8ac264851873ae91858b5cea66bc8add8b4e2d24ed82f253d62d30bf82e257e62cf50f82e256062ab8aa94398b2c2e257f62c71d8a2458b0c9622c562bf137a0a58aeca2a8adce3a2afa1e98acc08208662af25b8b158aac2e255f62a7454a0223bc86e20b462a3042869608c9fe11dfc77e0858ad189ee27a20a629f3db8cc5452d14a42e629b38e8ea58a5c01e044629304f8051036c18e23e401743780da005628f32a8881831cc86831628b3798b098a1c136123628325588f189fc0b685b56d724d89425b5627b01fa09589dc75a2a9627335188e989bc9ea23a4c470de8449310cc423118b7142bd0ae3f7876989ac55635862670cfa2634118fc1724de6e2699c91354ca568954d4f3548d4e2dc625f2ec878d0adc2b605e82dd896c7ba28662572b3a13d894d16e3ba624f05aa1a9892c9aa8638885891caba7f6a18e26a50a73af90a5890c9de464623f3888e4d88ec22e04562371e988e988cc0f608b828588bc846429622b27b8a160a162270228789888c08a2ee8791887c79e462621b05d818201445fb03085f9885cada7f982d17efc9567ef621323481aa368620f2f0a095882c22a7fe620729c82d1880c22a0a461ff299888187ec22e86161f71e9819587cc98e2a989c2022889286f61ef41d91963c260171d88aba80589ad87ae11e26c51874618ea5879c08a1e361e38578ee9458d16246561df231a0f23c361db0619ff9875c12e05761d30909ff9873c8822998ee9872c07e044411f02b811102fc0be04761c722a815d870ca663c361bf04c815d28fca4628f619b31a8b7a30b8cc643490e5458d076233509f3998eba277909e464917a458a19986eceba86dce663c34b4f2e89fae2d38e4986cc072057802e04461af3b18f033998f0186ac79e23261a730a90aa43961a301f8789867c8562a9423b0918239866cf0e3a78eea340a1973028ca238061933ae8ee97f7dfde26a487721da18f418908d7e7c8d283c8f0544dcaba1d89f9e26b507b41e9135843c23601460d7399a0c33ae8f0182ec2de0ae872981accaa367602b27c9ff9803cbba1e3600384389a9397c85223a4e533978b3e3944a2f2b38b0d1f1ce6a28b898a38e8abe))) (q (q (ReplayFast.packedGroup 6 0x9a5c4d28c266932d18b560c7831a313844987aca2a87a668f006815d9a2c12e99f6687420908e81d90623c08a6621e486f29681150a6caea0a68ebe21b6683139a3a599fc0ae064620f025a20d29acc8612549df2778a6999ec67a5dc66772088c5d99ce30a385a4fd99bc38e0e480ca300666b7c99e9612d9d4d999ca46271a00e2705ee320391661e35edb7b89e3a3649ed9998cbba879665f0518495221c4b6754487f21f8a5e221665b945917d995cd7230696316dbc80a6db66532f09f91844ca2a844664f2378aa5992c2c22a965df2a98c8a97766472d28ce9990c08e086663f3b99f7198ece223b766371eb80fe20d43832ce8381729c0ae0435ba3729825a6e865033aea50198cd4ee1d894b198bc25e7275edf78c9ed23619edd537c2e253762531338ff9195cbba022a095194c6561948a19429cebe429a251940e502835662b13d8cf5279c9e62a966272bda02604d8aa63b38491988cb3e2d68ce9429caea429590b28a8a3a64262e78b995760bf9395987cbb63dc62e70bca2e53e8cfa209a661b2efa099985ddf277384b673866131ed88f9983cad62a9660b8e99d2d8dbcad68dba045981c18a0146603417887997fc50a05765fb1169df197dce3a5d865f33358b71966e59a78365d738ea5d5864ce3a32ea19197bccba2206553257a55197aceba4525fdf1028ea302d811521be02230e8ac228a8e3a26a886e3a8492724987627f78add979cbbe39365e323c88fa1e98985977cd5621965db38e97f121bc86e3ba65d7808905e2b08cba873653b293a539974c20e962a5cf4598285972d17227465c71a19421970c74a8488eed96fcd168c9907a36765bb24e8d168c9907a6786327345a32596dc01a007819180eca52256a03944ac5b616b960d3abd12a3ab61ff298a1fd96cc206085805196bc6ea1b996c196ac32204d8051969c2e256a65a38ac82d1770dcfa8c39dc1967ce6a39998416a1d7a638e979569eda2669e8d866a15bfb57082e25265bcf70d9bce12a9bf9966ddd63a69e15965c4922ce8f71964c7562648a19963d4920b895b9566d45e0b895998e0cb462d58c4e8e0658b8f48a4e803a53987ec9f287e658727889fe0a15cdf737a58612e849e78565877a584ae772658308981e595fde4273b84c2799616b27889fe0a249ef27ba1691eeca967f98a1a2d587b9198c3260c7866195ede4279589a671e613327aa13178fde3e1cf87467965e3f78f87427b2657720e882e2e9a09595ccad6293a53d95bc3065fb656b02ba56701c8115958ca5a0a1828a0428699957c3060bb95fd956c2ee428c30655d4eb3296a3d2083880e0a14ea32628aba42849d33a889d23ac655724a8c168056553352a235953ce66343a54b3c2a54783ca325800caba28a8c161d8a0023ac50a70a690a57d5ca2a7d552134849216014654308b80fa0a1653f8f4a53a2eea3621e3447f11f8476057653b083a04594dc6ea94d633f2cea33d94dce662ae8e3a7e66533294895a2c3553f32a8cba54f652f2b0a11f1d8a11d94ac2ee4ee652727a8b0d4e3c2ee4e3652316b86e61d2651f2aea2d98d2c3d68d255a32b095a18bdca268bd6017289a01544dca2644d4eab2908ea9903c3de903423708d82dd8efcb868ef630f127a30d81acaae81a627f102a27d8edcbea8ed63f3032a3f18f5cc928f563a701ea3a58c8ca428c8511b2bd91190cdc30a0cd50ff0c890fd270ca46270651b343a3723c1636b23d88f21eda369945d02e36943472638345847ce3a84789a9944c90e1e788c5846ce668469ad93aace6a19e8ea9943c2ba0b764ef1d48b662d08ad693b650b211a3f5941c6ea568529b7819e761289f0549fd27e38e9299940d18e8088ee98f4cad68f4614f1d4875a853514f3a7914e81da0d593fca462b189bd93ec7522d98b422918ac693b64f738e9f7993cc7522d98b42293a4ef39389bd93acede2a963b30568ce97d5ce3a7fb5d737d49e7235f9f5572fc4220d45af74788c164715ae78ec936543ddae675c90f672f83d26bd46cf1b38aa5939caf626487564d8ce824d863d3293a3d18ffc75a1d5a27175cdae66c99cf60eb9d718fbc426819536308c8a194d2d2e61d892f54ccd34a4cc87624d861e38fb8cea31f8f3581aca222b75fef2afa1e226c59e324ea069270cac62704efb16c99e13bbceee2988ef9678ccae36759ab28d9fed668c13e324a3fd666d9a266a99e212d999966ac4a266a59a368299a212a99d1933c01a931c02e05759bb93199ba12d84c268a59bb66884be66e60a30228bb28284d4393399b134ecd4234e8b71938d6725998e3a59d63af2bc8aee8eb64df2fd83f62ea83520068395936d8f234898b58afc1368af64d70c983221b750db0c390d9400d00217f64d302d810d933da1a12d9a4566ac49e66a64cb0218051931da5668284ba66a64c392a833992fc13612164bb18ea4b72fd839192cce1a17f64af2ea843201e8351921c41a92164ab3e18fbd929c43e37c85e9928caf6) (ReplayFast.packedGroup 6 0x35ac6c235a67d3135a61d0e3c57e0fe838d9f3c2fa5aa665f326848d950c03601081918c9c9068c962fb288a2f9642ca36642651f289a51d427ca5a95042370ac8235117cc9a997438719385661b0838611784952b9cae64276213248a21187ccad687c47c708787c58d7c9028d7504f240904d941cac294167cb3b99b2d5cdc16a059973587ecd4687e67c710385e5990c1de9905f932ea9f919f0ceba3bd651b26689961824f0b3c289d694667bf214a61105cd61205c96619eec03a011875606488ed87ecaf2214895687e8e5d9bbe6ee50767b71a1942524cc93287f67b30218ead9c3ce2a94e9a8589dc99289d46831a0a70d88fdfe62a948937c99dee1299e551e0e53a8f4878288f88919ebd15a04567ab7ea941d97de5f65dc503f3e6903d9e9c99a2658611224cada26388919e8cc4a20a6283214a281981c8aa22588e905fc17e981679f40d90e5353cd4e23e679b214894e88d679719d98cd89cc852255a2719e4d26e49c9fe56e0db8274e83ae76660e327f822e83847b31ec8a199e3c37a111678b507868a58b6787017a7832e383399dfc6721a194519decf7683a67774068fd9851ce668516773023a0359dbc6821a193c19dac3ba915604b96ca0499d9c08e986676308898a11f9c79e24087e59d7cbb22eb89bd9d6c1729d5cd1641e67532d28ced9b5e6d65aa674f8359086844674b2d88ced442c0c6442674737b8f5144dc92a44d674302b80518a6ca2a8a649c738e89c594bca3a94b673f9968eed9cdce3a9b262d7295a2d59cbc05e0ce6703228a2259bdce3a82f66e72d080519b7e6f642f4b232b2896e2c345ff17f8b220cf66032e6833d176c556176652707aa2b921dc76221da21d283e6de351896229d8a7a23a8a0e3cd621f240a21d8b5caca8b562ff07aa1132afa1118b5e12a2c3a24f25b8f4187ec9f62a961932afa0bd800caca254a52639748932a988928f452f32958b0d4bac15a1be52d74068fc1429cab628da2d541ecda241e88d1423c43a31749d33cea2ad271c92a96f47ef19c868650542239c0a732088820e21a8ace9b98a56083886a8f48ace2c389c62ee9ee21d4898e1df8a560a1822e2b38aee1fb42230bb82225e547ef88f8e4e2da9fe687e429b1c385e5088c2229c0a7323548f420bb82221fb899e9c0a7322958ace2c389722589a865e989d20a6918e840983298098290a6e7329c08a562b38b0e0bb899e6a197a623fa2fe0a697751fbe7029cc82223548f429c0a73208c8a5642986660a480d60a281ea0bb82222ae8a2a2678ace2c388fe25c89626a189b2420908e422906a6dd917a27487ee03d92d61d887e61e798ba4ba92f280052d72ae8a2a07a89b2422917a62192d64b7a003864a03e05296a91fbd78a89387ee59850a74298e669c082ee088a7322958ace2c38d523d08a2a26789726a18ea64548c3a9cb87625e250a70bb82225ea4aeb7f99b89274c972258988a62f876289388779aca72d19dc7629cb422326782ee6a182ee9cca7023548f3a2ae898a2958ace2c388fe5e9979e32aa5be08897765e290a694c88465e442239c0a7322958ace2c388fe3548f3a0bb89d25e7a5be5e98caa2ae8a2a2628aea8bf91528008e6a08886763a7978a3da962e302a5321e6810a20d97921d7884621da72d800e00260a65bf2ae876230587e1800e53260c816a96f870e5bd49d30bba7329c08d523ce8aba28a899e2958ace2c388fe08c9a8627486660a281ea26c908e41897a65e78caa87f9f55274c99e9cca7020bb9a8608c8aba2628a562b397a69cfa00232a87065dd829a3af90a64549f5621189d207a8c1a0a286969cd673f9c0a7323548f3a975c2ee5e762ff0ab8a2a30ea5d68bf96aa07aa73b1bd82d19cdd65a94c96619ccc2ee5e6672f28a8aba26a672b96080519c9c69658e67238c5980985dce8685d569f16d969d3abc4d23fe467739a85ba30686763ab61fb2a9813a87e47e328e87e1848e1221d2671f39aa3359c6c7627be631b2b086f28c667172b0a0bd9c4c16605a93fd980caba24288461d8a24e980906d9bcca522568b09385ce169bc878d1f8c9aa4238c3a6dd91521f867030bba7019c3cc1a274670b32688659c1c90a232624f24b884689367030b8941d9bfce3a5b865db29189c5605e5da60566fb29487a6256882d26ec75626e66f78088eed9bccbb214261cf417a02287366ef19e975996fc93a169a5bd8b6e576022882d44dcaba305a2da44d8c3a275915283a66eb2b3a6e7291a362999627b25687a6294a27a80e66e3305978908ec14a08e66df3cea2c19b6c49e74b66d71bb97759b4ceba3af9861573d5ce0a566cf19ca2b99b2ce6a19c8ea59b1ce3a3bc66c30df844d9afcaa604e88659aecfde1db66b70aa8aa59acd07642344732cd84719abe4ee8d89fe59aacc020e666a72d08b5231466472cda6453a2cb522d98e8a96464eb2d98b5e1d6a4e99a8cb422d48c4d218c75a218a03d9a7ce3a5ff669b30897b12d5cb462d58c51)) (q (ReplayFast.packedGroup 6 0x99d81e21a68e5245199936879bfe68c426f3548a5666481e2394826e01c86be045822e02e9bb209ea0b909bd9923548a562bd9a32723820a09b8f2228680ba0455993a1e8d523cea676203a3d266482a239482c27209c8e9eb86be0bb951e306957d664ca56a1e880e8f48e52256a0ae1ff8d523cea6762b38af67b899927209b8a723a5de9eb9c8635d9c8a3c58c8a9af5ee3394826e09e9ee21afa0bb0b29a032bd8f222869a021cf9a057b8caf668c9a85707c0ae706c12e704e34e1c881956ffcc1e6f5c2ee1af5bb36648af6456811609d80ba6a1cf222864e972cda751015cd520158f2670646bf6a197a107ccacea2b41e32b3a87a295a3d2459880e228a589015c0561438a562b3a87a0789c1e394899e8f4820e8db8bba3899bfe07c88a27b841f36ec81da0929a9e84d828201683a207c8f923e6a0823eea4566f584160fe9c12a0f9bb9078c0563408d523ce8a5638aa53a9eb86be838871a6a78e2a94ea70e82e9c0207881ea08282727fe8e95078c1e20a160e3295805638aa53a1afa70e82e9c0249f998a09e871a1a6a2320409fe60af9b8982ec6721c6a5f53a5cd02143a5f61a68e6a0e88e966f5858e9158fca3ec9c0a6ee842e9f49c1235d9c15702cb969cb4e9719984167048e960bb95728ad9581078c50e092823297d8672700827209d869a6ec870e6a781e20e8805a6ffa8263e48f9a8208fba915a8426f583fa6ee46bf1af822aa2f598b0c7832216346bf7fea8bd015d98a3548f3a2958acea1e8af601582ae0af87123b48aa6701a0560b4a4d689d8e5208282028389c1ea2f888e04e998a9c3873e700a0ba28688d626e8979015d98a3548f3a2958acea1e8af6a2e82323a0a4e67fe8a1a3c98f1a70686be394a116707a6fe9eb8d16a2fa70e01582ee07dce3a55c405708c998a09297e61ed88d62a982aa7f9a03e0159bb20a2828618c807e01e9bfe7029bba2e681f5a2fd7a2a2dc2ee55f67af60598119bfc31e0c89bd614b9be5845ce5270796ee5bce6fe5bc46bf08c8eb2845820e08486969eb82850afc6e2354a87a2b38a560af86bea2d86f9a2ee8b27fe8725a2dc2ca6628af60548f22a2c9ffa0a2828628687261a591461ff8115a2cc23208a8725977c8aa14142bf662a8aa0b182ca2bd814a05684da054a5de1638f1a3c8871a0c7a276a2b8c020a2828610482bda2bc22683865df2bd8f1697768ab1c386f9236cc8a23688651afdc061bd8ed22b38af60ab998a2a98d523cea87a29586be6f982ca223850687c9bb286f9c16394808a0219c1e7029bba26984ae5ac68a7080820a09e810a03da69201488622168979a28cdf6178664f0b6a64d573c2ae1b495cd7e9e8a27e99f0235d9f05a28df0a7c58d8e7c8630fa28a3128c39db1a28dcea74884a6732663f98f9f79a27df323a69f1d34dcd3688d6497105a495a26c05a2df87da269876e9e78c31a23c27aa236897017a44e3d79f891afc2ae1af95cda24c4e28e9688f01d8436729688b1488d2da21c22a9435163348816e4588f0d462d06a81d918a2758f0d5b6ccba32a96d9a20e80e968619f8678b71a1fc41a045687b2958a2da1dc22e03e9fe1a1cdf2a74b84ae77c686f8c0a17206660633c99a3542bc74e42b50033b486f93c7c5628ca88e62c1a34e359897a3c780bd2cbe0624104b1f2c78b2e400833da1acf261628d65a19c56a2fda08d9aec8721f487692c0cb8e019a6ba2c0686337c8bf2317500727c86460af45ff3f9a02e40185fda17cc6e11b439b209a1550afc2be0e680ca28666bb3ef89a69ae682f205a82d917e45e0ce60bb1908a163c8873782e8735a16c6421108699007c02e007810da15cd7e91b685335ea46da13c64a921684b09f882604668472068c5da10cb960198339a0fcb860ce683b0ea8339a0dcfda3faa8330db800a11a682f2e98c59a0ae51e9ac88c9416d05a220623b02ba34d21ed05e21e515b0a2a23a0a051472bd8e824564e4308c820e2938ad60a89b460b786321c5828608480ae0ac41f707689a638681f64518e414e3c2fa4e3682707681eda08e55a55882f25e6681f6da87da7bf681b011802a05768170108026057681301b8fb240d833632c8769a03c03200f8199953cd863649f7d241c90695341e318090ea0788285a02cc5233a88363208c7e2808aa5a01e07e8268baa20d680304f84956bcca2a28d97ed24fca36305893e6bc8e9d9b9c31a9b9a0999ffc07a0d543635d996e60d89639995c13e1215633995963230897b5973e5ce7a38d8279f65cf3628d867d642132938212973487b1d888799fecb7a2f687de3638c2d9fdcb82436a7f31daa7ef40d8fc99facb9a99fcfb20ce42b304b810e014a67e0aca58188fcc961244a0b0a0829208289fe282822e88f67e72be82a289d48cf41aa07623367e323a88f21ed81919f7c0a2147836d9f6c9a65f1625b300a25998cc7ee5db448b3258489531e6325314e5b263899639648cf23488ce275a1c10e3c63a0e367d71f68769) (ReplayFast.packedGroup 6 0x2bac15aa284a0b05685e9180e70e5e986025d6486708a82dd1eec16e9d546031648e6a5e297923058e9e4579b7640b912e3698da258b8cae34596aa17196dd09cca2a28e81f261d405709c805649b8601015c2720158d523ce8afe82b87ba218d7a20b1c2c65e3479b626822256e460309c80563548f3a1e686011eec7225e785a65b7479b5e7815a16c96a9180c2723548f3a2958acea1e897a0af97a209c978e2bf82720b1c22255842bf2bd82a208a82de05e8f223c6a64e061a592266a03e01480720a1427301585be0158d523ce82721c8859e5ba42733548f3a0bb9579078c2ee48241035489672088965d033d12a5aa85aa16c966d015e87a2bd81f2180963204080560339c1a078888e04e88662d8a03d078c1020b282c208281ea2958af607c860235486be0788f3a2b3a87a3c68aa61e689f67fe9a021a59361033c05604082ca0b0820208281ea2958af607c860258c8d521af8f3a9eb81e22b3a87a08b80f60a4869603382727fe9bd63b242730318f120bb8eca818872268b96365bc8d165f98e3a5f640cf03d822e0a486962a380cd015c1020b282c2080820a2958af607c860258c8d520788acea1e827208b80f60a4869603381e2295827203d822e0a486962bd81f2180810207a86be65882ee0698eca061805509ccaf629581f2180a87a256810207a963235486be3ce81e22b382be8e0a03e218812e0b1869609c9ffa4d842c73c68a090afcaf609ea8a69a4a03e3c98f1a04b88fa27d8131040ca562bd81f218096323548f3a9eb8e520788acea1ea2320af82860a28102042842a11082c62da87ba254a1a233d815ea058bc60aa813a0b4900204c89f62658d4d1eecf3a2b3897a2238af63c98f223c687ba2a989f62ba4b6ba1e812e057895270442c729582be0a281e20a184420428af607c86023548f3a9eb8acea1e815a25e84da0b188de23988e22ba8a966a14aeb0b48f129779a1e68b8d7668944db0aba7390b1c2be7fe81e229582863548af607c86020a28696104810288c96323c98726163998a1368ae90afcd523c6822a27f8a56078a2322bd81f2180963235486be3cea7ae2b381320af8102054815633d82c60b486fa1c38b6a06480552dad6ae1adc1a66ca42c705581520ab82c65ab9b2e79342bf0898a5688c8ace96aa8ae2d1831a2d882be9a482768e042bf27f8ace04ca87a82b895a0578cea0af82c614241f32b3a87a295a3d293b820e94ea3628db88a29988b6a38881f23ac46030788d522958ace39499921ad92660b09b3a18052672958e521ad8d522b399924999a320788f3aa1e8af66e2820a3c68aa61e6a8a60a452670788d523ce8a562bd82ca0a0a2320a2810204282269a481f2014814a40046b72958d522b38e526649a320788f3aa1e8af61a5860249982ca977a232624826e7a78f1a04c8aa668486fa1c486b61ac870e772a582064805614c96a6737831a9325a132bd9a322b38d523c68132a1e8a563cea5de7a582ca72381e288c83a212684da13e9dca74080662e39f8a3eb900e3fd80562379c11624caf6056888e4008aa5499ca5635481e23948ace66486961809a32a1e9b8a082820209c80cd235d89208895b5033caf63c98f223c68a1a04c8aa622388d6219a70a2ce8b4a2d88b5a014860a03380c63b6858ea2e460329582a20ab82a60b082c6180a2327959e266849b2e96a9fe677286ae4995b2f054a5ae0bb955d684c2ae9e497a6054a6d5664c03a00a99920a891f60bba791664caf63c6a27558dd7e234596ed58cd27e4a453630bb8ecb556a37e560957e9b39571236c2ee483426f2bd8f1604c88da2a941e30788d523ce8a562b3a87a2bda136082826e1a682920b082ca3c6879b27fa276a2b8aa62d1831a0c88b622238cea142a1bd0afc9fe89da8ae04c8aa62d8886509bca56078a136080820a09b831a80d82bea01814a26e42bf3548a56078a136082826e80d83560838e520808f3aa1e814a9b9815a1c7897a1ed99924d8426f3548f3a09b8a5607882320a4a136083a87a3b293623ce8e5231782c21e69e8a74082be6cb479b2b38f3a9eb871e1e68eca31788fe2bda8be58c8f1a18e871a2a990f65bc88d6547a75a58d4ecb317999e6589a1e0afd6320f8964109bca5635481e284d820e394820a3ce8acea1ea0ae09b82c21c782be68c86be2fcc2ee2c0d58207d957d0afe4e63a082322bd936285d8bf21fc87ae0af8042052813233d8bc63b242bf861815e2d18322a02850909bca5607882ca84d41e33548f3a295a87a99d826e07a81e21ef87fe203a0ae2568ad23949bfe6e29c1e0d282be9779c8208c8e824d89a1268c999e689a7ae9f68cb22c05c8339481ea958869a08a9c82556958255f9572547957a558866a38e9ed9720c2ee05a97916ffca5609b81eaa1e81e204180fa1ff8af62a58aa20a89362958a7920bb9bb347c91f607c53632bd9361456d8c61d89881451c22e45541e395a8072a1e811608b9ffa09b81ea295915a3548f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc22a7fe871605d8182563e03e95855377fe8afa00e80463a287160665363a1e9362258915d4d8d3224138a5608a9ffa058915e5ef97e62c8879e54d97d14c8d81a413e87a23f8ace295822a7fe81624578b2225889729749322563904e1999b4607aa74e4d897cd563e87a23f8ace4578a562c8896225c822a97493220159ffa058981e5fa97d65f0879e54dc84654da6b29c153235e597f64c897c5413e87a457897241397ba562ca2a461504f2af8a5608a8ace4578b22a1e8972974896223f9ffa0588a2646197ce5f893621d881ea0a180d6413518738e8e66461555b0a88afa264a7e61aea4e954fcd7e3649a7d0acc0ae01c82b154dcace0158a561d88a2a2ae886a08a9ffa947867607a8e3a6d18286035807295a812e413869605784da1ca818e5f9532354d8ac25f697ae1e7884628e93225ff8eba399a1de34896e27e6914a1ba82225de870a55c532321a80565fba39642f90c280890ce4c8a6ca5de87065d855372b08e3a5f697ae211879e0bb81f608a9ffa05888ca41a907642e91968f9a0d68c580569a753635fd97e25ee879e211a8294c8e71686497c54a5e3e634890ba41aa076870a5114a3c6867b2527b245a1a9499ca3a38ea2c5457cd520158f4144bc8e635950032e0a7d53b2cbde31c852ea0c4e23820900e0688b264104da73699cba0f29b81369c32a0f89b81355c36e9068c29353dc466ab87da7104c1f77d87da6c14aeb3488e6683e4a0b7cb9df214b9d951a0cabe180ce3a84242bf1c086ca9468aa50a6c10a7f841f308ba1d9040e0263218142124405702f81020158d523ce8a562b3a87a2bd829a0af896607c97ba5fd8a26180981a2af978282f82ee460957e42482a226c81ea1a042bf02f81025f3a8b602f8a56606928e3548f3a60480561648acea1e87121c8871e0afa8ba5bb8da65f846031c4a8b50a6c6022958e2a94e8d523cea7ae02f80561648acea1e829a55f822a1c89ffa058928e5f3981a5bb82be96e97e1180c0be040a8b6a1e8d521808055010c036010819902fcaea0a88aa202f829a0158d523ce8a562bd81560b09bb22824aeb2958d52a1e8ace3ce805602f8682040829a2ba872208381ea1c68ec91a0ca0a0b489fe62440bf0a680be1a0871255a46833078af607c8681307c29a02f810219c956a1c7975d1a0c68202f8102015859230786ea5f18e3a2afa12282f4c1f1a0829a02f8056354a87a295959e61a87221c7a00a6098bc6306ce6a949468302f97d10a6c2ee04040bf2bd81f23548afe088886a0408056a1e8f3a2958ace02f895a0a68e521a0a00a317872207d8c1e353820a1e28c19353c1f621aa1368688c1b7d1879b559876255c46831a0a8a21e684daa2c828610d82892f1c22a6d184360a1479b394886a23f8af607a820a1e28c1a1e6822a0af9ffa3c6a64e2d18b6233a927a38e9a8a69b8caa1d893211e6cbc61e64c1b080820a08c8e829398696198829203da48d2f1c6163b2468321a88fe1c885c61c6879a54f86721a081ea3b246831718cf63558722388868210d855a84c88fa2a7a8aa0b4468354d9ed10a6e87a02f8d522bf82222958ace4a582be56040bf3548afe088886a04080563ce8a56a1e897a2f1829a185867239a8c1a353a5625fe820a07a886a2bd86823b297e61c487227fe90ea5e18f263c896f234582ca894a34e02f99f669686ae68f4d4f354a87a3ce81022f1829a3068e6a19c88fe2358d52a1e8f3a01581022bf82222f1829a306886a25e8616164a56207a8d4e3b297da1c89ffa5bc8da7058a5b9353ccaa19c859255c871297086ea5de4c1b39a8672185886a25e981695881ea5fc86832aea1e90a6c29a3548f3a1a0871e5da46830a68d523ce8afe08895790a6cd523ce80560408bc62bf8222164829a1a095721c89ffa1c796fa058a5ba612468357d871e613429b2bf82220a695821c797710a6ca2a3548f3a0408bc621aa87a25e8caa38e829a1c4871e95881ea7fb8ebe5d5429b38e8d523ce8056040886aa1e897a2bf8222556a2a20a6951e557868245ca5052f1cafe088822a08c955a08aa87a2bf822223f957a55c8e6a19c822a56088d72ae8caa8a68e3a87391511e6d58e56295965648e3a96f41032bd81f204097a109cc71e95841032bf8a56354a87a3ce805609ca0ae25688d62da8e522f18222040a56208a9561040caf608c8e828a88286802a6761ff8722286879a0408c1a6a04bc709ca0ae5e348d72da88fe07a820e5e8978e5e982222f188462354bc762c95b262a8caa1c49f563af9859235c592235822a1c89ffa5b7816296e979d235c79a2358caa28aa2f109cca56354a87a3ce8ace09c897a49b82be5e78a562b38d523cea87a23f8bc62bf8da62da8d4e235a5be5e34e23317843a10f8281369d86e08895a9353caf607c4bc72da989e63898ee6208caa892a53e631427309c97a1282c2860a284362824b6b38aa53a1af46031c88ae909ccd523cea87a25480562bd82725e788fe180871a) (ReplayFast.packedGroup 6 0x563c99a2638a96968555b01d82194d8c0921e25323257a2354a0c0820b4519f0be93e9466cace2c551632e78daa33b46b31ac8605431e7e206750af2289b6d429cba6879504f155a4511a4c6161a4503f098805a03c4f8f286864a9aa4eb32f38c2e438a08214b90d939cd0b234b4e4337d8f512dac3ca2da4e3782090f23e2a44e30c867a03c4b6b2f687da0188b8a9fd90da32ca41d20fc06a20f47a381e806a26987a12bac0b209d810d2aac43601c831e02da27e09d827e9aa8636192a5829648051299c3b22f680a29084a63203876e04449ef103a0e5273c1da92c49bb9fa90e526ccbda35549af01e9cbd233c07e897484f30ca32e03c47a340f81fd1e0c7be044476f96287890d8cb9a1db80e38988335005c0e2005421301c8111082c2fa0419431073e10e28641073ac8212041979905dc79e24588d1041c2123ac81764a2928608a9ffa080820a886820e04183625ec81ce23f8782603812e29696e65f7928606689ba02ba87620e866630298066bc8ae91e0c1763ac821208381ea1e041cf0848eb26028eb204182125f789ee1e889d6273836205d928a4a1822a7fe8202082a21a5b9859e08397ee4a081ea0588abe298980e3488eba23391623e39082211884e26b89b22e48e3642b80620734a633ac817608382125fb89d60d897b208a81ea1c79766298a2ba6014a63199866a7f8810a58e49ef0848eb205d822a7fe820e5fb81065f781ea0588a62234906e30e89ee6024a633ac821208a9ffa04197de4a28176080820a4a1a21a5b9820e07a8d2260387831c797661e098090d8c2123ac81764a2928608a9ffa080820a88696e608381065f781ea058879e24583625df980a3af893e603871e5d9878329891521e04a635fb8c3a27be112601493f3489f9d0d8c7121c0980e5d98d2239ca1ee234427319c8749084c1760838eb209c8212247a06a0c1817607a90be30e8b6a8be42bf211a5ed084c106084427395b979505dc1063ac822a7fe816209c97925e697a249b92720d888765e281760af487728d890e21da3f641a907642e91962b78a623c0436308a9ffa058827204197923ac979a4c897aa1c7a5625e2836241a90ba243a3e25e94363942904e5e342730418eb208a9ffa05882721c887161c2a5620d8830660343630c1836121dca363998a6629791490d8d7de60197b25d9977e245879e19ca052465919e41d902a232a52221196b605697c909cceb2041822a7fe82728d380ae0a18a4e95b427324f82720418eb20a888760b486e20c1836121dcada0c1899e5f798065b997ca9c897b2348887524fc10608a82be7fe4363601868260242bf427a34d09cc3063ac980e0a88eb2601822a1c7a5625ec976639a86720af82d27fe812e1c496e604197de2be859e24582728d3801a02ba232293a5860a8836262489750d8d04e5fb97b25f2815e889876213b9e5d0afca3a2aa8ada2b597ca602a11e5fb427395897b2601869a91d963a0d8a16a27b9d7a3089d66a189d7d084c3065e441073ac822a7fe82a206381f205e82723bf8106084928a4a1976680f8e726028eba830918e464a022433872a5e682be5f2a31a5ad86f681587836019af28c5a6c9084c106084830624f42bf08a9ffa05e81f20a88afa2b688528d082be55681569ca421308a82a22be8ad6083a53a8f482129588782803493f429810609c822a7fe817a07c975a49c97a25e58e7280f8a362aba5625e297a6250a5e9041ceb224f81060c19285041d0c61c0827208a9ffa05e81f23ac82a2466928a5dfa03e3b19b460a19806199869618ca726390a5826bc805285181069a6519b0c1893d431c93e08a9ffa05e81f23ac90c680f83064a250c724f8eb2431830660150c7293893e1c082723ac83065fb90c641397c9431ceb21c0977e94d9809413c15a1bea34124fc70209c8eb25e697763b197a23c0919a431893e2938a5a5e5978a250a06924fc2723ac979a08a9ffa05e81f249c926e80f97a228d87025dd8ec60a89b460a186661a58632851962e9608c2201481065e2427309c97aa1c7827224f822a7fe904e05e81f249b958d4c8c7125ea427324f822a7fe904e05e81f23ac83064a1980e80f827124fd04e3ac893e4a190a70c1926d413ceb2409d28a3a9c30649c493f413871e1c4822a7fe817a07ca03e24f8ea61c78eb24098ab63d483065e2975a5e88b6a28c894239a90a61999b4627a8a4e5e5a272249978d24fc71e1c4822a7fe817a07ca03e3a9893e409c3065e9493f1c4871e3a9893e0c197a124fc7121c78ea62ad82a20c197769c3978a5d68ebe2508e6a8f890a624f90be199979e80889ee3518ef23cd86e285e4ea708a9ffa0638eb25ec96e65e6977e5d998066028a3a16786ea39a86721d290264338ea638aa53a8c5504f3ac980e0c197a93acc05641398222958eb22c8915d3acceb24d8904e2b38a5608aa5d25fe4eb34d89322a1e8ace08a9ffa058a17e82ba5323ac97f25f189065f653634d8959385f915d)) (q (ReplayFast.packedGroup 6 0x2f527f9dba78949dc06e1dc52733c3a0f205d526b0889585486c26203c52172b68ad682552132e6a33a0cd520f02d904d482c92e2518cc5161c58690452032e39f8947fc516048a48147ddd0e0f29cb1474dc927a951c347091d273c83be74e51d30ec83a679c51c37669d6e0f59cb946fc9fe0b751bb8e694f224e94b5461c93624b94a5409cb8e9014eb70969c7d0afc90a0af4e8b15ea425293c25e1a345c3170a04e0da491357b95fe38e95f9234d5c256d8e3a56f47c747493710c0df5a7d88d767d941e3088933902fc1e202f82d623492762d980462d0803a0c087c64c392fe604a4fa3b48e4a4bd8e3a08881964b9816a71c8f4225ba87a714891224592dd078c1e249a47c70bb80bd0c0c2f202fc8d202f81e21f191be29083024af91f60a88ace9f98eb64ab8686293871e4b2a4fa4a792ba39aa2b62af8e3a8a681ea8a94a4f07887c647d830263892bd1f1c7c60c092891f1d1f61c08a4e27c87c689598123b48f411f1ce8a49d88d202f8a4e27c8ae22c887522d98b4200e891293b92de39292f6470930e4a8934a0848e3a1f19b793a2c0be1a788d202f981629389f23a291863d09025461e4fa2c8802a0118ace057802a013821a13650272d98b428e78e4a49f9ee53a2c68619c91b9293d1f6011803a1c2819a94340bf47d8afa08a80be4098a4e2959201293d02647d80be08a83022be88d24bf93761c092aa3a286722878a4e4d491864dc502747d871202fd1f60c088d207880be4af487739a821e426430347d81e247f92ae0c081e247d91fe4ab88d228d92761d4822a8f49ffa4ae81622ab90264aca3e621d90c24b390ce1c792ca9cd929d409d02647d51ff23492761c491fe0c19312399930e2ada4ee29292de4a59209480c7023a251ff0c188d24808b662d08e4a2bf87123d192f64c38e3a47f920b1c29235480c7120c1931147fd2762d78b521438d2235b9f85468d1a24c643030c091bd47ec3ea0f79ac9476d23e1d89239475c9a672751d338e9351473d1d238e91e546dd35638e937d468ce3a4cb505377a9dc612d9cd940bddde76e84b67334b130568ced078d2720788ea60bb82fa2c49206475902761a8a5a40b4b130788ace2c490263d081e282b92720be88d240982ee01591a247991ce476a4fa61a86ea2b08caa474963646e502f011803a2be822a7fe920a3a248db236a6f52b7c6ea2af8a2a3af891b38e9a01244c75200a875600e8a52664897269b48db45ca299234d27223483064db48d349c88d2478805660188d9234c2fa49c41e34a48b662d081e249c90263d488d2392a6a22449ae64dca4f64d449132d98b42078927649c90263d488d22448e4a9a8891a4cb8c1658c9f79246d27649c902607888d2244891a6428ab62b790be808963282f49134c9937a4d9937e4d5890e81a8e3a5fc90bd234cad6234a4f246d48d30c09289078caee1aa89922b391fe07882a293a41e3409927207891fe49d902e4ca9386483879e244984a343919641d816a234502f47f927648091fa486a1ae3439192465905241d902e5d852030bb927147fd27247f8056471932a290a4fa4cb931a0b98e3a86491fa45e871e433a6ca4a951ff40992722b3804600e91fe9f99202482c72206652037fe89f23c6a25547fc05600a803a044a6a249d8b660118b42065a4fa39291fe0b9920e485920a48080ea3058e3a6e651ff2d98b42392a6a247991e246891da474816a6bd8e3a718502749c9276011803a40991fe48481960158f3a2d98b4293e8e4a0be91e647891d24688e3a05a9c71484cf3a011803a89589f261351ff2b386aa2d78b6693e8ede9f99a862368ace2d986aa2d78ede9f98afe00a804e011803a47f9346088921147fcace2d986aa2d78ede9f982ee47f921a94d92016a1cace2d986aa2d78ede9f9896ea1e82fa0bb91a154ddb8e9f040bf29580be54d5a8377c9e5a1299f2969fc2fa4755a6f043882d613c7226135a3338e92f5684c9c28c2a4fd680cef2808a1495d8c92228e8c161e79761664c7521d58a5225ca7a1662c58606649272888925638cb5e2d98ede2b3a7e5624cd2205b9ab561ac242011803a1c5984f0669ff9612cec63438f05609c7521d6981b2b688b9605ced2604caee2b382ae89d580f0ab872d601ca5654dc22a54d57f3808a1915fbc4329ff57eb321a4095f8d8be3459725138c4e28224cdf337a5f15f7c55282357db4068fe95f4e05a83257c32df87da20f578313289ad5dec42a986476f228876d5dcc4ea8fb5763884a1395d7db1a5d5c1b26a948cb04ba68e8d347e71e7876221187e685088c9437c30e2f790dd5bedad20ee9cb55bcd19641da21d5bbc66e19c93e95bac79e2448d0e8dca1b55b8caa6223a1bd283cf3a2834f0b81d906a34389223c256af15885e1462d18a45b505b3ae8ac232a893a2118d0e46290595a9c97233f566f9f393dd58dc67228a8e3a9c7562f3d7a4054d8d362868828157de092896559f151a655565c82226150030189001) (ReplayFast.packedGroup 6 0x20d8e9a1f69881195c31666f817267d9192657925609799de59099f267f8dca9f199ee1958d0636399ea4e18a4d341c31666f817267d9192657805e0f6832e3f08f6e2e396262c98cc1195d25627d825e67796420c599be05c99f6464995e0f699fe372a7c667b805e0cb8fc23db8fbe3f799f226389e23b999fa34196262c6886a19599e620d87da61f4d072638d8e32a99ea40099e62288655184cf2635941734958a8e27d8d0218482d667f8d0605ca00a23a819d05ccd061848d02495825e677831666f8a8e27d998623e8d0a67b8bf6919995e0f68171342c9f62a38d0223e99863418612495825e67783de05cc73e05c4d0767f92560c599be0e8840a10399ee2f396263608d7667a8d0667c461367f831666f89f62a38d0218488fa3f899ee2f383de23a9256802840a5898d7667c925627d8a8e23a8d0713da8a1184cd1a4958d0667f8d0a65783da184969658a8d1e34596a25898dee67b4613342995e0f68d0667f92560c599be18499ee37ba4b61c7951a54a8d1654c4613342995e0f6805e34699fe495825e677830a2e18bce589a83e3eb8fc242d8611342cd1a34199fe495825e677831666f80b6919a4622fd99ee0f78d0a1c7873e5484d0b5a5962a34596a237d99ea230a34e6614d0767f831666f840e67b83a2102995e017a83e3f090b63eb8bce2e18d1a495825e677830a58986131cf8bce265899a4828d0a5c392325538d062cc871e1c496f6184961e5c04d0b265899a3428d164bb95b22cc871e1c49832184985a587c5f2675520b2f3972662f8d1663a8c2e37d87de67a4d1b340925609799de0c599be1998a8e27d89fe27899fe34688ea37da00a1cf840a657829209993fa3449491346d9fe495825e677831666f961e67b83de2f38d1a4828d0e5a4840a1cf96115a4c3de589cb862639625482d25609799de1cf970d346d61e67b8bce0f78b860c599be2638d223468d12482840a589d95e017a83e3f090b630a8c2e3a687be1f699fa88899e5482c3de2e1825e677969237d8de267a964267c87963f08f6e42d920a30b561f495831666f8bf61038dee919995e0f6961e58952570c5854e66f521f208a565415c7be1f687de679a70267a468f0c599be8d281aa67d8586661425f0b2998e09782ca199a16a1a34e5b67ba09e67e468f0c599be1a3995e0b2998e263942e396840a4f083de67ba3ea67989a617d99f9396c31666f868e65780b60c7899226699ce0f393c21068e5a49599f212e807292393dd1a3c2ca663831666f866626389fe27880d60f682620a393c250b868e67e89a66798e5a10399ce02290ae1984e5b67e99ee3a694391a3c9e20b2866627f80d60a3998e09883da4f0831666f832a1a38a4f06999851a3c0d60c7899226689f627880c204b805202299e61a38fe267b88361f694211a3c996263905611545f72e88e590c5c31618699d626586165d843175de8fae3eaa0820ea86660ca868e67785f62938316657a44e2f799f62ca99ce13b8dc21784b2b06f995d198c1c667a43172938662673921e0da83662ca800e028831666199d60c99745487c51e148998667d80ae8d388e607299e9293c50e0da83662f780a267d858a661466313b843e175850e157836a2f799f517dc35e2a58a9227e89fe29c99ee2f6a18a913836a026800e028995e143998604b9746066832619899d648785f611286aa13b872aa05a1fa178468f5de8fba40583aa263899a1cf8a4e1a3998e092a2b1293c73e293584b01998130b2998d5dec3aa263977a601cb762e58e5a67e57f382899f15dee83a1e5806e01999e6663a0a259082ca677576326686095d1c072264899a04ba741590c4c212a99f1279c9e227956370eb92632f7a43a497e77634b525b37d8985495cbae396525319f9641490c942252990148fc98e983523b76a9f7a0f29bad48dca26841520f24e894a63f419300c803e06451db2f7a895119cc7214b846546bcc7214ba45665d84691b3c6d21b35193102920d3bac59e16f97453a7ce9e4944a372ad8a36821a1b919dce3a19d4e9f02f87561d691ae25888ea3408a0e4988b4233f925a49792423998eba86e8a2a38e8abe463919230ea02243389aa3ba8e9e3288c0a4a9a27a47651af02f925248e923e2548aca2c38a5648d82fa46b523b494925602f925e4968ace93ea53249089c648e55ff1f69b85494d2520c1923557ed5fa4c085a648d55fb16f859e49555ef376a6294e1c12e23980c2662537f373a329401ca164015377018a7f54d2cb9aa0452931699291484c06e48442bf2b082bd0d8c06e0d8531b2e2a6b9249cab224952772e6927547fc4a647f44d7135a0c5458c3da7024d3731e91611acc6321ac485f2178d352e4c442a12483f2e4883d105c41692e4d6b15d8d694a2c75a4a252cf01e97794b2c4e68fb52bf140a3a1051c1469c252af051a65d4aae3fe02f52a785380bd4a8c59e16696a94a7c56a8238b4a90252979b2a7a944dca2a44d529305ba5b94a2e7ba))) (q (q (ReplayFast.packedGroup 6 0x665825a82283166578172665825a8c2998e01683a20fd841e10999be67699ee0278bda0e599e61f6921a3e0a0820dc86161869fea675439705c9132665425b0c5817266599fa0968396107842667699ee3a6a65267b995e27d89e267988361f697b90e5c1729dc9995096c1726658396676841e096a06667b425b66381726658396676841e80c99e6269831627f89e20a189f62788316302883665799e61f6898e09694a10e5c316657998e0168172665898e27f89e219982620a383960e883f610999be67b809e2f68b7e3a6a89a6798f9e1ef884d0e5c316657826205c9996263a03267989a64f483c20fc99be67b854e937431705c99968e981721399995076c07a263899a09e821905cc98e266817267683160768456663425f3778ce9076c5f666181da06c99cd076c1da05c99da0c5843617d998601985da67b825e66f83b20288b963ec8fca3f1a189097c25e1728172676831610d8fa9076c1da67e831605c99da29399be15380b610d899626387920e54a4f05c99da0c5843617d998601985da67b83b22f680a22e58fae820836e14385e5264cbda9f747932cd8e5517dc1da67e8316265898e2938e55076c25e126806617699ee2e1833e3f090b63eba0820c5817267681da67985f666f879210d89911e4c5da67b8bda0ec831601f8fc242d8fae820898e673a7de6618a4e1e487be20381fa36699e9293cb465d1499317699ee2f683b2264998690ea7de67d99ce3ff99fd264c31601f85da67b898e02b81161ef880e07e99ea36397f117dc992266831601f831e02d8052052825d07ecb860ec8bda30b41db097849a01985da67b8b860cf8fbe3f78fba3e68fae820831605c99da265899a269883e1ef8a4e0e8841266f81fa00381da86299d61858609176c316097849a05c99da26384428fa99e601b8b9a176998e17d99fa269833e3ef8fde3d9883e1ef8a4f046824a07f45db0c5898e05c85da67646632a5a205195c7be04643170c599ea070995d0c5c6626738172676831610e8df23189986069995d0c5d95e67b890e67b995e01783e22e58fc242d8b8619899ce0978a4e67a865667d8bce30b8d760c54a4f657805e0f88b963f090b62e18662673825e05c99da06b998613d99f2363a7fa30b99be2f284065f746576578a4e19899ce37399ee65783e21958d0a8ca466365786626578b0a06a99852c2d95e341890e67b8b0a36f87be19588e62604b0b6578d0624381aa2c29985341d95e0f481aa661865634199ee3428b0a346cdbe8ca4b0b67b995e01783d22e58fae82081726768b0a67d4d0b097849a3424d070f4805e2e581aa6618fc242d8fae8208b8691099f64e199be2f690da1698c2d195c656341995d342c86a22892126794d0706f99cd2c2c6b266f857e10546b3148a769195d95e017825e05c99da19586b20e8843a1018b9667b99be3f08bda42d8b0a67aa7fa0c54b0b67f805e2e58fc242d8b86195825e13d99f22438c2e35d81a667d9986239a869195c05e35c865667c8b8e2c299ee0f88b963f090b667f8dca37d99f667a8bce9124b0b29c89e237b8df22c246b365785e61ac83e20eb99ee66f8fe229346b30178b963eba0821ac8a4d2e5c25e12698067e246b3143856215499f691599bd0c5c4f667c425f1ac83a20c599fe0978a722788d0617a46b305c99da2e5805e019995e1ac998d2e5d9fe09781726768b9667b8d0a17a85e210d8406143995e66f90da3f28fb2a0f4d0b0c599fe0978a722788d0737d8b0d2e5c43a37b85e9243c98e41546b326385db266845709e95590c5d9fe097a74667b86b23428d1e67a8d1a3d199f267f825e37299f631a8d8e05c99da17683162e58efe444845659099de3418fae3f090b242d8d262438c2d115c4560c5511305c99da0e883b20f899be657854e3eac63a9184d1f67f825e37d8d1b3d499fd342c25e34299fd1acc25e67f86b2342cde23d445db2f68bce66f99f61018dca1764d07a1098111acd9f20c5980a3b999de05c99da09799fe9d199ee2e5830a265898e3d48f4635c8dca3bf99f631a8bce1ac99d63868d0a2cc90aa3eb91123414d0b4da8e3a4d34d070c58b960978d2a14385d60e8984a0ce49cf1f69375195ca722788de28a2431767e898e394425f263825e39499f9097d9ce05c99da11584ba67c83160f583a60f499ee09799bd0c5c6562e5831605c99da265833a3eb8faa0b286fa66386aa27386b2675468f26997f9115d6c226396be38e96b10c5d9de12d87425aa425f657863a92141730c599be05c825e673831e115998606f9746657445706a81ba65799ea0cac07202d841a926425f05c99ce0f3825e67784b60c599be0c786660ca868e142960e34184551a3c172673831666f831e1a3995e341d74606c9985195c98e01b86551a3d9ee05c99ce09799de12d86660ca898e03584561a387da195e0a2679417309799de1cf831666f817267d91926578bfe0c7899626489f6278865631e8b722e78bae2ec99ee67e99e6) (ReplayFast.packedGroup 6 0xbe93a5456e2e68e7915a860a226653515b65da39e860a2267bf822245659770b89481657d8fa25e9f0d653d85a7bf594b56b8caa570590b06c9c3d63ade5a639c1be6da58e3117a0b11a3c68e625589b2de89b161acb3e6af491b3998eba246585b92295ad52ed48a38e949532cccb25418cba52e4cb332b8cb2530584f8578675612d84a32b8cb2628584b6398cba626581332ea2495c6c0ea03996595c3d71a3448d0e5c3571b62c8d225c6580b77c8e8a7cb5807348890a05ba5495fec16e19f57f73949f31168d926168972d17edf2e17e9c3d5fcc05e03ca4aa21b57c331c809e2f7852e0dba77634a439391e839291d8e7e0b78aa23cd577b3a69e495d8ce3a3dd4da33058da15d4e2267cf527b39a88d93ddc6723dda6c9210c84249e573b2488c161ee57372e683391f8ce3a30589461f8875e22e8ca29cf56eb39a86722364da33438da2448906a81d96e95c9c2ee4e5476f022876d236cabe23657032f7a8895bdd2ee8da4b0b2de8b095bccabe9bd45333608531563ca72563500727f90055bbc3ca9fe40db1d580d921bc05e21b531b01893190e3c0c20e350af02290ad217c95e217487b2ae88795b6c14a33d4f1f3738f1d26ec06626e4eb30f28eb1499caf299348772908875299cb86299453314ca469369c0d636949032409265293cbce293564b1a19395579c8c214d9261554d736554816e579460f1838c4d3a1cd2259247b32bc8e861ec467f211867d036cb422d980d923ec7561d688f919fc90286a466b19f8669590d6425b696c15a7c5be5a756cb3739f0d5afced686756a334896f28fe564f263a75e817467f19b867e59356238168ced1f9ca2624087e534ecae288b40db34e875a03680bd3c2c5b616796211e6c79a55a4d9f2488d0e3c28d9d339c9523974c572e98c55336cce63365697701a0ce76c569322388a62a9568f515850919ad45219a93d5594cd22242a54686e564b05b81751eec79e1ee56435b68cb2653562b978897d589dec212e9d09587cd8279247bb16987b923ec8fa02f55f73489271556c2be858a31954cc57e823552b0ec9ae9546c1461b3465b196865e57d527749d994a345975149dcd125ce4d072958d05038c0e249d545702183554f8db6a74b83e27c7537749f976d494d27e50e92525e8536b1279ded40bd02e4dd84aa4da53774dd9d194f6c4aa76d53d36c684aa6be53c777a85266fb537740b84a273c536b777849e791534f985934e9b69e594d3e2ee1289d054bbc7561d688ea02f52cf8c392ce4bb84a212f9cd54bbdcfa12c9cc14b3e30e8c484c2770525710ba06548dc13612452332ae9235486d21a7429dd21279e29486d21a76b84b6731521b12a84a2739520b72a9cae1289cb5444d112758849e75a511312d84aa7574d3b35280be34e487f24a876221f505701e83fe80d4fff2fb8c593f1c4028194fab01ea0353e0c0ea5494f67300a4653cbe39e3548219396c17a7f54d9f4488d9d395c94a24d968d355ca9a3cb88f9347cd1e0f683e673d4d1f78b83d27434d0b3d08b15341c22a0a14b972548aca2c54b2b2af8eba1a18e6638ea1528a6499326493c62ca446f11b96ee5b24b2b19f866a5154b1f15e80ae23989bd2c2cd7691b4a4f35da19926fc13e066499326493ca4f193d9264c992592867a59c499319b93c6594490f239897921bcb860f89f89213c08a485428380f828118fc63e28647932a68a7a89b8b0d1cecbda2cb45f717d9aed1a3ccaa634461b00c80220a2886e0a0460f2e98ba226f460b008811517fc0a22f6851e35545f717d9d8917ec5fa76545f70f89cb5176ccaa996a505170c57299541db14881d911bc6865bb93e10a3c5220a344570ef89910f0c8e6371a8690e5cbce2df83ea3a6a0b50dacbfe160839d0c5c3fe919428f0ed861a076cbde0da41732c785fe11b408f146a445016c172665805a5fb8172665805a01e81da13ea30667e808e67999ee263834a0b2842a66399da2698e9a5fd408f05c99960768bc20c5405b05c9996076808e676805a10b8349016d9ee01699ce65783ee05c9996076808e676808613e890e0d2a2ea0b28f728c191320fe99f26638b7667e99e666f8d925f08bda096e79e30b408f657817266589fe2788666023998e0a382620e599ee096890e508439705c99962ea81da0c5c08613e8f71076d9de2a58a92265899a07686de1828616193863266f805a67399da1ce83b605c99960c6a2ea67c84be0c597ee5d199ee6618d922f6851e170431705c9996021805a67399da1ce898e266995e0a4821a6638262507429327f89e20a441db265899a18399d601699ce0768b29096c98e27d89e220d883a228a20d076c05a67399de05c99968ba99f212f80860c697ee5d199ee6618d9207699da1ce83ea09683fe66f8bda147861a170425b01699ce67b83ea05c99969868e59076d9f26778172665898e10a92ce076a07e67e998e6798ee61a3408f263899a27f89e20238292086405b05c99961398172)) (q (ReplayFast.packedGroup 6 0x5c693e24f2417b456817a1c5817a143915a07c822a796979a116818e162857215f9f2e77c836a765445b70f822a0e4c1b2796436b31c8bde16d85ae07281bea0d9f0e6da90b625d87be20388227bf9f1e2e0a4410adc49a057422b15685ca173a20a08a866a67c422b59a948e0399b6a007a0fd05ec22a07c915a1ca817a796836a0ad8f0a78f869618e8bc6765852214498090adc36a637989661785fa07281be7c39b6a02b80728d3895e047417b45681f208a852635196e60be810652d946e53f8ec60ad817a0e485d25678c250adc1620ad893e533417b51b817a217895e1259f0e77c81c21169b6a32593e5351d6e663798966178ec617e948e3558d4661e99f603a85d20a04d5705898ae0ad893f60189d624f4d47617817a217895e1259f0e77c81c26799b6a325c5d22a6c07272945fb3b182a281598c26358aba86b918e808a6c66364527456822a0dae1d21ca428386c9b6908ad15a1c7915a1c8915a0a881f2325822a7968f0a0a0836a149859e2f14527815a2267bf859e2a6436b7968c4a0da8bc617e9df23de8e8a37f436b04298e50a0dc3e8829ffa2f1823e149851e7cb836a765422b3258d560a0822a25d9f0e0adc1c288e9b6908acc96355822a2f182fa51b82b6174a656309e5fa4f942b7514a47685693d508ac7be0a08c963558efe0a89a6208aa05629682b63098d46174829a99584062824d4791d8a0a26f869aa1d4c273cc910e8d342b71648d725cb924e49196fe5cf97322429f0e4df8de637c9f2e7ca9f1e2de8c6a2f38d2a44584fe4358c2638c8a2a3dd42833258d56351817a06182b60a082fa52d91867c38de653e9f2a32e93e6174839304693d65299b690a0c2a208aa0568899efe2a690fe282831e0e4839e10284062d482812a6d72e5ca87625cf42b72a6924a3a78bc608a82b5355dc3e8829ffa2f18a122858ece3518d563cd4ecf0be816e5334c975c58c9679685fa06f81b277c9b6a70fa8023a280ae2d29f2e0e785227654c975c5985e3258ece174a65667b4ecf60e971691da15a59a4a9b35181864468a9a1178f362828e7e0e742b70ad8186446a03e29da331325dc3e882816e06998ae6da8d4643fa27e282492b12685e91a3e81e7c741f34569a620a881f2895919a2b38d5227c8a4629482d20b7a226020812e047995e243815e6da818e4999f2e126868e1ec9df21ca861606f9e5a17984e613d85a20e89d2e7ca8b8e4769d969f19f1ea0797b51eccc96a00468f0a88ace0b4808289589f20b7812e466815e1268a522439f2e698995e499818606388be354811e6da8efe1c78ecea009df231c81be79685e613984f616883a274b9f2a5f090267658fae0e790b22f28d25168c49a17984e613d83a274b9f2a4098d763eb9f1e820900e9f1999507cd98e45685a21ec98d2649892a1c58eea79685e6178849a07c9f0e24b990e1a3a2a27b2995a1a194f107cc7b263485a224a87163ba9e5a178849a179898607c87be53c868e4a3995924ad8d21ca818e88282fa53c47b34be87161ec9f0e24a92fa4cd8eea79685e68a882fa46e492b63f892a48352fb16887b27c393361ca818e88292f94cdc93a62547b316887b25e6818e88287164bed2fa9df82fa51b945253fa0da81447b316882a21ca824207c82de2f1a32a7cb8d1263782fa53f41f3168872a0908986698a20a07c8a5a05ea32a8a8a1661ec85e682386425d39e3e5c545a316898011a3c3a210e843610784067c79b6a74b9d962e1a4068d181f9168c5a21a39f0e46e99920be98951a3c5a21c8871e2f193361a3a32a50198951a3c7221688bc61c7898623f933605ea32a50181861a354077cb8bc62648eea79692fa9df9eca10e84067c78a0a35d8f7a7ca52fb0be94f51a3d2fa4bf983a63598da5238e6a19e8a421a38ac28cd88d638aa04a630533726187a60a89c3e0b78d568fc9d96147852a79690fe77c4bc75c582fa50145a31c881f208a82b6168974a66445a362593364ce85a263fa03e7968a5a2f185e55d2c22a0ad871e07c82a2815a20a1c89a6223f89868ca8a5a8598e6239f839e5d3974a5cb574f7659f2e8828a0a1488322a009e5a2d785e680f8bc55d2d7165d296fe5d3973e19c88d5663c97e7c3998e649890a64e598f25f9f0e24e998d664c93a7c3515b664915967fd47e03b93c93e0cf824e880ee4e259fb4e9892e4e84f830398f81059d9fa059a47167ed5b205b954d67dc11a5c69b69264c99267cc6a27b259ef6799df1664d992354a17e8e7a2267bf99ea675d9d661659eb8e7a2267bf8d520bb82fa66259e75c5845a5aa59936649575677c6a67b259db06c81be70fa56a6da54a703b94a5675c2e2673d482088949566fc69e7b245fb144851614685f9456d15a66f8d5255d59bf4568d5266459973b29d95664d9920889fa1664c2ee625598f25f991a2489f0d63fc98663f89467c3598b4e993ae1d893a1661ce3a972515b8b9a39e45682ee860994e0be93ba4ed93b24eb89c64e8594f) (ReplayFast.packedGroup 6 0x2f48bd6330909a66aa29a09481d607b43577ca9e5a74b84ba0d59f0e0e48e0e1cec93649043938f69efe21c894248443572bf898625d9f2a01c9e5a74b88be0d587f60e49c3d0d5cd7212ea3da36f9efe7cb833631a8fae42c970276580b6a1f43470d180860d584e61ce8a330e8a0351cedb6a7ca92ca7c784e6021a2520579df204b8c6e70f873a65c9d9614a8b6a26ed1327bf473b58383f6172c73a765441706b9f0d0d5c3460219b6a05e9e5a10583a20fb83567c7441702184161268ffa6a04477126a0d1105de5a6da8afe17281c67969b6a11d87be105885f7ca9f1e2de9e5a364808604b815e1349df231b881276593867cb8dfe9108bce146897e43888be39c48131448bda30b90b6a0d447779684766da47f78e28985172de5a6da9f2a0719e5a6da84162bf9b6a172881a1fe87be42b9efe01880863469f2e1fd9d96100a8051fdc09e1ac8fd63e187f5172c4162ea808626189763468d7222f9f2e31a85ca765840282645cb1aca7765c043476da817a0d1a35511dc98625da386105c1aa70f41c70719f0d0d1dd2e6da9f2a0d184ae77c84764f883ae0f69d967b2853e10544777ca9d2e0d184ae77c8136126a3d67cb8b8e6da8afe11d87be1729f0e89480820229ca27bf88127c789ba33c4813894808a7bf87be04da3d67cb8df225f88be1788c6a143854614f9c3e765963690e934a3f245cb12b9df212688fe17281ae70f45cb04da3d63d88546326a23623244777ca8b8e2bf84767c3a25226180820229ca27bf89ba172447704da3d611d9efe022a25111dc4767cb9f2a35e88fe21c931a59f99024118dfa3e2a2522e98082728434774b8b8e6da8afe0d19f0e35190262048fae3f090ae02290b23db90b67c7a25277c8a321ef885d28ccc6e7c38afe803898625d9f3235c8dce22f9fba7cb8ab63b88bce33c8c2a3498a323a39149351dd2e6da9a6269a83a24f883ae0f68df27659eca25f89862fda84640187a6286864a153a66d217ccf27cb937e2174cf335da43d2e9c40e10e9d967b2809e40f48137bf9f0e2bf9b6a2e383363f090b617289861ef897e1e988127c788362969f0e2bf81a670f937e0c182fe7cb8d7652448130cd8fbe3e1805e2049d963f8885d204c09e1fdc2fe03c45cb35c8df23739f1e7cb87da90f434774b9b6a6989a6a23f8cf27bf808a35183a24f883ae0f690a62e988121fd9d967b2a5762fd90060d1864a314a66e9aa85ca9314d470228b8e6da90263f08f6e19ac936252a25219a8cc533cdd2e2e39b6a017a2664c64c97145851270f9d960ff8585316c49a44c49af2ed84ea26b4c27126a3a52f9cdb28ca4bcb4df919270f9d962f1c3b227bce223eb8335264c49a987493f1f3876919bc07a02ba38610c811519acc6e77c45271268cf50eedf0e7ca8e0e21c83b911fcbb287944771f787d27c783bb4299efd0e7ccf2321934d0a0db6a74b93e20eb8b9e27b9d9508ac7be10f840a2039f1e7659f0e36381f905ec5263548ace05e839e11da0f60469b6a08a83ba19b9e5a19a960e0a092be4d382ae2b3928211f466b0f483e60fb9d2e7b292567c742837ca9e5a14386aa583866a0a0466f19b8de6466466f0ee8d522b3a0f60469b6a7ca866e24f854e765493f0eb83ca74b92ca7c7466f6da960e19b9df212b9d2e819a0327c7a81e5a08cba59f466f583850e35c853e151854a7659c3e7cb8c6a90e92623f288c23ec9f0e37c9f1e2da9efe80ca78674b43bb172866d08ac526354839e2b3817a11da0f60469b6a08a85d679683ba58384668af92be4d344676989a6a1199a81217c1a670f43bb0f483ba0fb9d2e7659f1e2fd8baa316422b05e85260e7847608a866f7968ace83d99d908ac4f63548ace83d811a08a84e66da8d5274b83da677422b13384e67ca9df21268d522b3a0f60469b6a1aa9d2e4098fae403a85e0489c3e2c5a2c208a819e1c0899111dc47617a893d11dc66e217847614386aa13d9df21268d527ca90ca3f9a02e860849a0469b6a1399d2e4098c5e4f8493f0339e59217c5e619bde5a86099d919ac4ba74b808611f42837ca9e5a77c9a824328fe680b828274ba1b20219b6a05781aa16dc12e70f42834098281119c1360a5439f149817a119839e86085b5180dd9631a926117ed64a55f45b7354a39e88999d67bf45a310884261a344670e7a18267a439f0e88d522b382ae895919a1c489f22918a521c082d2889a50e1c2812e020811e057839e258a80e086439f1269b6a7bf86aa6989a6a25e912e06188de7cb86ce77c81be79684e61689d2e2e683363eb8fc240390b61199d969f1839e7c78bcaa078c2d149e82205e8702a08817a14998960ab98d616da0561c498c26378aba18098d916dd8d660e948e19e99bd149e82204199be50c866e5d940ab2f980aa0db445b1159d950dad896630876261e41f35a798d216e966905ec1f245682a205ea2564668ace354a17e27c8a4625882d27fe80820479b6aa20855a8d5422b6da8df217484e6))))) (q (q (q (ReplayFast.packedGroup 6 0x21a88a6228888e02981da12683126a041db2de9e5a364886a0769d960ef8bda0499df2134831315da3c9076c3fe2ff858291940a77bf9f2a7c78b7a7968d9201e9a5e6999f2e37f8c6a0c49d96029849a6a08466076842a80d41db04d9f2e7969d961489f1e0ef9a6269a9eca15c9c3e17f92621b3a89e22f84929a5a33e6848775029c5220ef830e2f38c6a1d38b7a3648a4e2c287d61f090fa440a08242c8b3213f81da0db8d2a39b8ec230a80a68908f010c4c07a7ca9e5a02d83fe045810e1ef806a08ac49a80d406b2de8a4e2c283ea4409eca810827a01a41d700297ee63a41c702b8115049cc6e144a29ea0d400b796800a1fd40e331ba01e47f40ab2ad9f0d002df2a7969d2e12e8b8e63a815e21a88a27bf806e0029f1e36483d648080e23f0899e3db90b62c68cce30a8e3a5fd400b74b806e7ca9e5a12e8b8e6979a66302832a76583a648092120388fae3f08a26820900e3dba8567cb81c677c850a144960e92080aa110800a0499ec9071c8fe0359a5e69981362c79c3e14780a29f780aa0d98be21fa904a426862635a9eb105ec8aa057412ba0790029e78cf1049cc6e2e28fae3ef8fc2820900e3f78f6e0d9a48243287723328622187812604a8abe3af89dd057c17a075831213d81c601c815e04b822a7c381b670f422b0c481c601c82290c4e2ea07183567c39e5a01c8312057812e2ad431307183567c39d2e796807212684de0529df20c49f1e36683d60e787be0e49efe1d4a0a22ec92160ee845a76543bb0f585120ee445b0c780b67f9a5b20b443bb2e18bda07e90e2439a0823ec836e0009f890e7c3d62339efe1f383910c4c4de77c849a8f69efe0c49f2e36a839e0e8a3b50e7c73a1efa3da0e49efd0c4c0726989a6a0c487be20088260e483a20f383a67b29d96a138aea286439324d92110c4c0720c483a20e9811602d9d950c4c3123eba0824038eca3fd9d9670f841a95a435774b9e5a01c8afe0e48ffa77c83567cb8db233d43932bf83467c783d623f8ca212684de77c83567cb8db28ca898670f87be20385160489efe0c483624848fae2aba06a40390be11a905e31d88810d5c3467c78b860f583561ef880e9109efe4398fb20c4435714683467c78d860f5897623388be7bf9fb64b583110d1cdd656541c78ba81c50c5c8c2498422b13d8de65b6815d071dd2e0c59f1e2e193e208a9f0e6da81c613d9a6269a834620c808a2ec921686f8c7e33e43471f78afe1ce847e4838db67bf9f2e2f38c2e439903624d90010c5d5ee071422b0718de698a41c78ba9b6a79681c66da9e5a74b83d20178afe08a9f1e2e183161ef833a2e183d23f090b606aa44270f8be67cb431774b8b866da9e5a0f4898636c9f2e11f9efea07a44243890e68208fb20cd81aa126934e70f97ea1ac9d9508add2e7968b9e375822a126839d08ad0ae7bf8b9a2bf8dd626187be23f83d2328a4060d892123eb8aae81aa08240390be06a905e70f88822f9884a7cb808e1ac9df2765856a8af41d705e8346075a68201ca25277c9f2a2bf9a6269a9d2e12b822a0c59f0e0d59f1e36383de0ec9eca765831e464a27e02d8dfa4bb827a7f98aaa05296b90d5cafe74b83167c383a201ca25277c84ae2e3a3da7bf806e21c83561ef876a3f7910619a43578f69efe21c80728949df231b873a95a8d723709c3e331a01a7cb43170e880726989a6a0c59f1e0f783b27b29d962baa27e02d827e045a6aa1ff82531928a1908adf2a01ca25277c84ae2e38afe0d59f0e0e49f1e36383ba1ef822a3958dfa4649d9607e90e6434866908ac3567c380728949df212b87be0949efe2e3822a4398fb21e543bb7c79f0e7ca80728949df231b96d61ce85d237ea56a46485ca70f435701ca25277c84ae2e38c6e0c59f1e0d587be2039efe2f283367cb8fc242d8cf10d5c3167c780728949df22618dce7cb8bce0d5a56a0459c3e02d8b2e765435701ca25277c840a1749d960578b2e16d431737c9595075c3467ca817a2bf9e5a07583160d587f501ac76a01a9ca10d5c3a201c9a6269a8eae77c83567c783be0fa9d967b280b60e6caea04587fe2078f8d0d5cc6e208921e261897695a80b635c8dbe22f9c3e7659f2e47f97da5c043177ca9e5a2bf83167c38d9601c8eae77c9a8231b83561ef839a7c78e0e2de881239583fe765439b7c39e5a7caa3da10c9efe39588723818c96247961a35296850d5cafe0c59f0e1ce8e0e0ee8432250967d0c5de5a01c8eae6a083161ef882221799090c5c0723ab9df27969f2a261897622f866e70f835647f9f1e37f8fe634f8d4a81c8316116435735c843292b921e36f84d202d9f2e2828601075de5a0d19a6269a9d2e07583a20f383d60e99eca7c79d9602da486a1386460e6a565075df2a7969d2e0d1817a0d581d62884ab706e9c3d288de5a1fdc1ca7c3425321c9211075c7be12e8b8e6979a6623f880e2089efe7c7806e0cd83623648fba3f08a2281a8f9a3db90b642e90c230b8c364338b26) (ReplayFast.packedGroup 4 0x240ab7ca9f2e002815e02a9b6a10f9d2e2e38c6a21a812677c81d670f8ff63fa8f6ea148cc67c38d7299d41d72e380ae95a921e1ef88167c39efea14806e40e8769049dd2e2e38c6a21a9a6269a84ce04d8ada0a5850e151853e70f9d962f781267c38d7aa1488c239c90f9049c43e37ca67502add2e2e39f2e00280aa77c81267658a0a02783ae2f7962e0db41270178b8e3f89c3e3fd8fe680b833d02acb8e002815e21a9a6269a84ce02a9d960eba4063eb8fc28208f6e915a43aa14850e70f9f0e038d2ae99588a61b340ab00284ce103853e583a4b60f6863a7b2400b0028a21000d0e2439a08240d836e0008769029c49a34d400b05e800901ac41aa19400b0299f0e7ca81d67c78b7a7968d9200298ea057886a01a80aa76583be2f680e21269a826688ab5038c1ba0499c3e81b9df102adf2a79683fe1618bfe70fa46615b9df26a080e101ac1d60299f0e7969f2a7c78d9200298ea0579f2e31a806a1269a824159d960ef85220c59c3e2b68572119406b7ca9f2e31a80a60759f0e7969f1e36498ea002815e21a80aa2c290fa42c806a76583be5c08916293406b02b9f2e01e886a0ff811672987be01aa07e7bf40a7075800a63a815e7ca9f1e)) (q (ReplayFast.packedGroup 3 0xc5c07a1089a6269a914202d9df23fd9c3e5f78552729811691882322968c010c4c1d67cb815e21a8b0a440a04213f90fa820800a6989a6a4009efe0c49d960f296ee436a43a7c3850e2829c3e222889a13286ce995431300283f6139a031075df2e057886a2c2910280b90fa403a0820029d2e21b9b6a0759df23fd9c3e0769d960ec8ec9076c55210280ae8d3a79a95a41d7057886a2c2910280b9d2e21b9b6a13f90fa8208d760c881d676583b207e920290e83361ef806670f9efe04d9ca202b875280fa1c9075dd2e21b9b6a002840a14f9602049c4ce8a140ab02a92ca) (ReplayFast.packedGroup 1 0x35d8b0a43e910240390b281081d60c49b6a0c5833e77c8a0a3fd8d2e70f88be02b855a8d3433f10897821328bbe2f09f327bfa07a9dc9ca1))) (ReplayFast.packedGroup 0 0x1d722b829502adf2e7ca8c6a002815e21a80aa7c78bce)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(1,14315832778760),(2,34409111612),(5,276136600307031752741229577),(7,22588495497),(16,27694548623),(21,66962073),(22,55399466),(26,16034633162377),(35,10492577332614666),(41,32140284461),(42,9023586214901804),(47,105667),(51,32257429553),(54,16587612308639),(56,2051378983513409803919),(64,2310120247737564354731),(65,81561),(70,26887663753),(71,13764333998724),(73,31453437099),(74,83201212557460007046691495187861513),(76,17209723298955),(80,4511425704497862283),(81,27702433451),(87,34413312060),(89,14179607543823),(92,535875863533840765956),(93,22967089926670),(94,17624050530364),(95,3735818307338051204),(100,23395378831),(103,27694546063),(104,10351220562611727),(113,13766481482372),(115,595841864647958121852769412),(117,2051378842226165634698),(118,8387991850262153),(120,7895344325378079),(121,12252775786643),(124,16522783277105),(125,7469961369152030),(126,12674084645129765),(130,30106501185),(132,26883461766),(136,16265550367),(138,22591899693),(141,41756302),(142,6838367111687812),(148,2051487104609281724054),(150,5858627394517110824),(151,9058701609640652),(155,2375008709303050016922),(156,11267322865020464),(160,620105577147258136126584873),(163,10351840919839271),(164,28368253576),(165,4006951485453719178),(166,13837355266710),(172,1792546871731911990921),(173,27416660013),(175,22831664241197),(177,14040011423808),(183,21381065870),(189,14588955633695),(192,4620076147974136400),(202,31327604361),(203,20072003291652),(204,1551072688359951),(205,20075359784997),(206,20079519484420),(208,23395376774),(209,8354737942796425),(210,49631397),(211,30646816933),(212,15691170269828),(214,62223531),(216,2960444330364965),(218,4042698398648797760),(219,10351220965264902),(220,10351222039006726),(221,14317174956040),(224,125675),(225,47011495),(227,24874142351),(229,12674429056479793),(230,1050306038854765380963460),(240,34556715663),(261,9021518154571273),(277,20217631886863),(279,27295046827),(280,16524814698668),(283,6415395888329260),(284,125671),(285,61164077),(287,31863181509),(289,12805221734026),(290,17273598859435),(291,16103756617354),(292,16105367230090),(293,16105367754378),(309,32274470565),(310,29577009812),(312,16861685436581),(316,16524545476653),(321,32274487485),(329,32274487341),(332,12885122160547343),(353,32122162831),(360,2364720690390707245628),(368,25009673871),(374,1154960796321025652272),(381,2143214871364120891942),(382,10878095487518),(385,32529542323),(386,13766482530950),(387,4331669436036655816),(388,17693180533934),(390,6485489911146643),(399,4439367835580986039),(404,7825802248416947),(405,22588494409),(406,4006810752267677351),(408,55408788),(413,11971292707461705),(415,22962928652814),(416,8744182524476),(419,4619862287038059068),(420,10990115877048344),(428,20218437193225),(429,8315624722817039),(431,55634496),(435,7826077127374507),(461,17479220407438),(462,16520107311697),(474,11406618723912196),(475,28104034969),(476,11406619798702596),(479,55939717),(480,10463783487561),(481,15696548434117),(482,14595962014340),(483,15695473642116),(484,17280591569103),(485,20079520534565),(486,7473132541086238),(488,8050397425685),(492,17273598858895),(494,3982991629783599),(497,7895894081202784),(504,139699554167935770028440492996656),(505,2996110820121608),(507,12527377613369),(516,271300924698901486188122151),(524,15970888681608),(527,22280832846357),(528,22979572175374),(531,59882181),(536,27421884480),(537,21381067406),(539,20080191621641),(541,7444210364093853209),(542,14677735074206793),(543,11688991352199753),(545,4620000814746067501),(548,2254760801820231104557),(561,11759150178276422),(562,14183638325391),(564,14589766172702),(565,1155105406359131167288),(566,2256065243031828024),(570,16383207118022),(571,14321487285390),(572,16383207117966),(573,16383207115918),(574,62490254),(576,4406372997044809),(577,4476745499318798),(579,8460701361344655),(580,7895889114087454),(582,1173624312962461248060),(585,7984500742729),(586,32258740269),(588,11689679224095309),(591,5840366358980758020),(612,31852922925),(618,11970670340647492),(619,31856085641),(620,1108825958292836601350),(622,9020141645105212),(623,14179610992262),(624,30254925972),(625,4406376756714057),(626,16797136160916),(627,3699591022661129),(628,34288812749),(630,3479087575113048270856),(633,17209454072986),(635,1244544569842616847),(642,4620072841106716719),(643,34288812751),(651,59093200),(652,23128770601),(653,4477021459104336),(655,34418830032),(664,7367579016694916),(665,2021311946117892623),(666,16311526184586),(678,22588497545),(692,28641167508),(695,2256065245587210811),(697,153009814998457154985993873951766),(698,12735691428484),(704,28495637022),(707,30256771280),(708,16524545476813),(709,34418833616),(712,32405565645),(714,2292234983697578009),(715,1913118077396995599),(723,16868545243336),(725,32273420451),(730,1967268544432590345),(740,31329710729),(741,34418826957),(753,1893942594608318991),(763,8213862748890262),(764,28495637057),(769,32123213479),(774,5251077638484023),(775,1921998196476869644842),(777,23799861805),(782,213845),(784,4367733621030212258),(785,4185826977996690084),(789,8460291862006440),(790,51726893),(791,32273436840),(792,32258740367),(802,8425243860378778),(803,7258858741051407),(812,8458288504265240),(822,4367838968524921506),(823,4367980190405057186),(825,16385488820934),(828,6489096433257451560),(831,59091664),(833,15483263068296),(834,17487018440912),(839,4185826495331062281),(845,32140284588),(846,7444245411029359130),(848,4024542159935938605),(851,2143576213353649967630),(852,67224217),(855,17693045019310),(857,17487022103726),(871,8742568500784),(872,2292093695785996848),(873,4186670233060135433),(901,1885177719484501546116),(904,13689750181400079),(909,132011080019599662562564086046133252),(911,64349417),(912,34552783537),(913,32258742415),(916,125652),(917,8458290648621608),(918,16383070518923),(919,16383207119558),(929,22969371628079),(933,32274501292),(935,51207214),(936,13766487773828),(937,99937),(938,13237654558633497),(940,1035020967602979360265),(941,3753197520692457993),(946,5378642594998538279),(949,8847113526539938),(950,1088250721305268557792410),(955,26130208839740),(958,12956454058762285),(961,51304526958),(963,26267917806702),(964,1216004116748851499054230),(967,2374719880105242485391),(971,17622424167556),(981,64346803),(982,8812409389685402),(983,151333),(984,16104159270543),(985,2051487102957728377993),(986,7498148007314492438),(987,208749),(988,30646815364),(989,2183829662863486512),(991,221977),(992,7048440536120329),(993,207625),(997,64313509),(998,204565),(999,28506688165),(1000,7587161848887650312),(1001,193305),(1002,23129574025),(1004,201509),(1005,16868545252520),(1009,31317905061),(1011,16524545215656),(1015,207685),(1016,31319215759),(1019,213805),(1020,221999),(1021,20493313791503),(1022,27425592964),(1023,2153160793249573589142),(1024,22279223282185),(1026,211767),(1027,199467),(1028,44124717),(1029,204601),(1030,208751),(1033,10281332988987913),(1034,222017),(1035,3753621669412905005),(1037,201541),(1040,10492233063878159),(1041,208709),(1043,16447755603590),(1044,2198555455845058501162),(1045,23129311881),(1046,8744180424269),(1047,213837),(1048,217933),(1049,219981),(1050,211791),(1053,217935),(1054,1044226288683509637134),(1057,196437),(1058,215893),(1059,16523999670961),(1060,219989),(1063,27017947271),(1064,30106223134),(1066,7083676930625537058),(1067,61186757),(1068,199535),(1069,208745),(1073,4294759099380866698),(1076,201581),(1079,7335878853892539431),(1082,25012299413),(1083,34556993248),(1085,8174891275718697),(1087,48849579),(1090,8670640303840903),(1092,3392911073873251365),(1094,17555867407561),(1095,6415879905289354),(1098,23129522737),(1099,8953355317894287),(1101,2183723905202810900),(1102,44912805),(1103,46485669),(1104,23801450149),(1105,4439367835569164935),(1107,2292234988140154968),(1109,4439367835568378503),(1111,63029913),(1112,20081805642249),(1113,15147331818117),(1114,2143504300283139281544),(1116,195449),(1117,26267918590511),(1122,6867962645929041485),(1124,32124522121),(1126,67224272),(1127,11840182583852),(1128,7472856982415944),(1131,2001149307240846345),(1133,8458844034624112),(1135,28361700494),(1136,4186670920545378345),(1139,7472507613669912),(1140,4620284497895664176),(1141,2180107722959275461180),(1142,1025597638926957038089),(1149,2143142813759340562441),(1150,3176313734648058376),(1154,1737170469839078444068),(1155,7895344994361928),(1156,2678969353654309),(1157,30659676804),(1158,3393192961734897709),(1159,16039733695110),(1164,23380213668425),(1165,31455795371),(1166,4620286970451519529),(1167,17209721459866),(1172,44118073),(1174,9057804894703793),(1175,5318195852086909998),(1177,4511354648426004111),(1178,8947705131089997),(1180,2292129227782001166),(1181,8951010109219439),(1182,2256062972603166775),(1183,22588486201),(1186,27968494750),(1188,8605121944111),(1189,13239785536663607),(1190,2180469422367125315629),(1191,11842745355919),(1192,45113903),(1193,31734471363),(1194,34288804035),(1195,27291900075),(1199,62214309),(1202,61170341),(1203,8316454741559341),(1210,53836474),(1211,62496963),(1212,30256767129),(1224,16593392080073),(1228,4583130353959238725),(1235,9020142183335981),(1240,7473132551368857),(1242,2253895473235128244773),(1245,24471744569),(1249,32132910735),(1251,11840996278828),(1265,2198555242800705986090),(1268,1737170467761924885000),(1270,1810957439385584294437),(1272,4619861734061013033),(1301,61165733),(1309,12803068983354),(1326,7469549051215896),(1329,2346562741221358864920),(1335,7895888303269919),(1350,4006951489757083307),(1354,1700095637231528856072),(1355,15415752863784),(1356,30914203279),(1357,13484358689142844),(1359,8389851825363505),(1364,14179607572495),(1366,4406440910684717),(1378,8744182524472),(1379,55408792),(1380,59085465),(1382,12803068952634),(1384,13378666515167291),(1395,4006951487199074475),(1401,2021525393510518287),(1405,2292129223619665422),(1406,32263461937),(1407,2180467588098120782405),(1415,2143215219699798538288),(1416,2217886738614036551834),(1417,2180108992820036002349),(1418,4331844944100693134),(1420,55674485),(1423,16524007557193),(1424,8458840944453709),(1427,2217886527369828997274),(1428,2292234982895410702),(1435,45166636),(1443,4259608949863830696),(1444,8811376986659482),(1445,2198555455842092605487),(1448,4476809654866479),(1449,32405564105),(1451,16524798941327),(1455,300138674135202012910626620570),(1458,4620181901335109692),(1462,32274487435),(1464,2309849960703845282948),(1466,4406372993365559),(1467,12673878489058825),(1468,13378667591008827),(1469,4294759441364491396),(1470,1736990112672209195556),(1475,8458428900761152),(1478,13766460715529),(1481,21246280216),(1485,20075358734852),(1486,8330244035119),(1489,28362481289),(1492,4619159426394267716),(1493,6624438387761672),(1495,6626775675205640),(1496,1155104348901133545008),(1499,24467533881),(1500,31870771877),(1502,2143215220250354151984),(1524,2217886914535896995994),(1528,4582917176188788288),(1532,969752651428557492742),(1534,22962928652847),(1537,8743231986223),(1539,34139094171),(1540,2255887052760715821),(1541,34284603067),(1542,16245767640260),(1545,31730014915),(1554,16520083439661),(1555,13413851963103817),(1558,3826243861036171294),(1562,32677943980),(1572,4292432389008547336),(1574,1108826099373922340358),(1592,2171499380147937171098),(1598,16520376848465),(1601,32943220915),(1608,14595942314077),(1618,7188484778655774),(1619,7188490004496926),(1629,14039194304543),(1630,31870771879),(1633,13413851968088632),(1634,1959036856861661084696),(1638,7859057904404525),(1640,32123213455),(1646,8318861535430701),(1651,7188070168280600),(1656,12956454058760752),(1662,3681985048451759128),(1663,7048439707742217),(1664,591423245649162930270268),(1668,15490522110117),(1676,7472503989791296),(1694,4295746328354415212),(1695,15419375140929),(1696,4620002473168893997),(1718,13378805574973500),(1762,30248350868),(1768,4403826936893200409),(1779,2180108500249846241806),(1790,21246310464),(1884,2199422119911302156368),(1935,17617467301953),(1975,2199422118262034716728),(2005,4406446555965972),(2018,10280714513697284),(2019,32528492181),(2020,31317904021),(2021,31586339477),(2022,4477021058021436),(2025,4295746327954907708),(2026,25854794034713),(2027,16868545252552),(2028,23932512403),(2031,8495681052187332),(2032,34418825929),(2033,15489718391438),(2034,16383207117454),(2035,16385488818830),(2036,27836912270),(2038,11687544483519044),(2039,13767695733380),(2041,13353362459780),(2044,17271987721866),(2045,10281058111080964),(2046,41757838),(2047,15489719176334),(2048,32002907853),(2049,16935246204054),(2050,17689003515048),(2051,16863704746628),(2052,26883452937),(2053,1876493624525727752),(2056,213885),(2057,27295045803),(2058,56966798),(2059,203557),(2060,26486067365),(2061,23129574020),(2062,15973171958408),(2063,6836921314907270),(2064,203589),(2065,32805857940),(2069,28637738137),(2070,8354875116201114),(2071,2217886738614036568218),(2073,31317905573),(2074,47270111824),(2076,203559),(2077,211839),(2078,22280833894933),(2079,51728549),(2080,199463),(2085,15696548432516),(2088,62236869),(2089,16309915047562),(2090,59853357),(2091,59087561),(2098,16524545479340),(2101,51304528505),(2103,4620287239821255245),(2106,13237654829437496),(2107,1116621703383083115647548),(2111,27425576073),(2112,51304528439),(2115,6836922120737924),(2116,23381431069204),(2118,1173624313787094956088),(2120,26190860546096),(2121,196465),(2122,34418833561),(2123,4186670913416106544),(2124,26749511816),(2127,34418833624),(2129,4476815299096632),(2133,2273154701721233337481),(2135,195413),(2139,22588494470),(2140,28494080647),(2143,63292105),(2144,67224265),(2147,174925),(2148,13378666919920187),(2149,8495816872352361),(2153,290681581417453893118873634),(2155,51304526395),(2158,26267918594670),(2159,4511425704498387076),(2161,16314612651140),(2162,13770376155782),(2164,48053902),(2165,27425578628),(2168,4620674970575816908),(2170,2183901959383445524),(2172,4511425430014735508),(2173,7085755209684102),(2175,22831403409485),(2176,14868144796296),(2178,41759374),(2179,28507736741),(2181,3699790403672804484),(2182,3500961729889246852),(2185,28507738309),(2186,33191962760),(2189,16383207118025),(2190,27694538377),(2191,17273598334602),(2193,2092772303757417028),(2195,17695055913677),(2197,67224280),(2201,22347263265284),(2202,4331880818486633127),(2206,4187377981426866377),(2208,16593392081550),(2211,11689816658844234),(2212,3500820990655270020),(2213,13764332950150),(2214,13237930111314488),(2218,41496696),(2219,34423030477),(2222,4406377427791892),(2223,62217387),(2224,17624591612111),(2226,15414401744921),(2227,41496700),(2228,30106267768),(2229,34150390425),(2230,3898583486015310984),(2231,4477021452529684),(2232,15421658443860),(2233,58801304),(2234,121509),(2236,1071859813390835029012),(2237,2039292057778137096),(2239,23384653361749),(2240,28494080651),(2241,32928516740),(2242,32928516757),(2246,13378667723129389),(2247,4406372991004180),(2248,14595412521561),(2249,11759356201950734),(2250,8460703375923343),(2252,29577264788),(2254,10315903189158404),(2256,27563998868),(2259,27694538374),(2260,13378666921752635),(2262,15406063711789),(2263,2292129223620727343),(2265,16314218419850),(2267,32537422484),(2269,32805857988),(2270,8460704186473646),(2275,3735817413582200452),(2276,125603),(2277,24202298040397),(2279,67224277),(2281,23801711241),(2282,4185825808144715817),(2283,32274497233),(2284,16524545476781),(2285,32140284584),(2286,3392910653373043239),(2287,20080191622693),(2288,4758337232893643780),(2289,16655125669525),(2290,32123738283),(2291,4185967233640484909),(2292,55937177),(2294,31326309001),(2295,31455796395),(2298,31328406153),(2299,31319218341),(2304,14389802781321),(2307,6486037373407781),(2309,58531465),(2314,10351427123695119),(2315,27690344070),(2316,10351839440555526),(2317,10351839037902342),(2318,20218434833935),(2320,6489096157701104168),(2325,10351839440555529),(2326,15349724046509),(2327,2003119425784651268),(2333,12530342776463),(2335,30106253376),(2337,31320526473),(2340,8385998717784711),(2341,16036516155014),(2343,17692776288423),(2344,34552521393),(2345,16039736072329),(2347,31317904009),(2351,25010198699),(2352,18224093612548),(2355,53565575),(2356,11567326368388),(2358,8951002858029103),(2360,14591108349992),(2364,29583836825),(2366,59091651),(2367,32808217284),(2368,4477021460682844),(2369,13378666515169851),(2371,25140472974),(2373,14961137961443376),(2375,23376050819604),(2378,10878110958104),(2379,2256065243034980920),(2380,30256766665),(2381,2292234983700726331),(2382,64072345),(2384,23396695183),(2387,9023586195264049),(2388,16589230019247),(2389,2183723905202792456),(2390,58801217),(2391,30106253377),(2394,26887659145),(2396,28641955993),(2398,2254040225876890908720),(2399,2180253249584195723309),(2400,12252776573075),(2402,14664681468548),(2403,16513920720960),(2405,6556135953077380),(2406,2254762350482360162346),(2407,17479206497856),(2408,7755155661992082),(2409,13765120655385),(2412,7507624615810182),(2413,23395376773),(2417,7047336037483065),(2419,9023170136826479),(2421,62971935),(2422,32808217236),(2423,32274490045),(2425,64349349),(2431,2180397364773102097540),(2432,20075359783428),(2433,16387099433670),(2434,4618312866848864292),(2436,16383071558791),(2438,32927468164),(2440,32677944012),(2441,4601426637877237402),(2442,32274487473),(2443,4258022895184278041),(2444,24467505721),(2445,8177644760814215),(2446,17488500085946),(2447,4620287254184906813),(2448,14592597373077),(2449,32274501324),(2450,8811378329097365),(2453,12805221734031),(2457,7931148401453188),(2458,2254760801819425822765),(2460,4060747981550340757),(2461,16524002021513),(2462,12523619512857),(2463,27020186634756),(2464,46484105),(2465,6147386634414365252),(2466,23395376777),(2472,32273436867),(2473,32273434280),(2474,2051487103507484191878),(2475,7755433897440902),(2477,8811378329097355),(2479,2310066204542041168026),(2480,4185544952321740935),(2481,6849877880154925628),(2482,13237654554444343),(2484,17479744419392),(2487,24274782967868),(2488,13760165368384),(2490,15490524221588),(2491,12527377612857),(2492,17622442811081),(2494,15489718126728),(2496,28509049029),(2500,7259958248484879),(2502,2254040221745264497212),(2508,58769439),(2514,16524543875235),(2515,8744182524436),(2520,7186149386780703),(2521,32927468181),(2524,23129574037),(2526,1118157696342854496304),(2528,20080727443972),(2529,20080727443977),(2531,3321100183997335688),(2533,1607951164167086025249344),(2534,31998188233),(2535,185157),(2537,28368792755),(2540,53565093),(2541,7188073526886969),(2543,16383072345223),(2544,13378805572876348),(2546,2253678104809418547208),(2551,10351221367918095),(2555,166695),(2556,10386271933336068),(2560,16105367754383),(2561,3898195765886259332),(2563,27694540431),(2566,53577388),(2567,4618595092899598908),(2568,114846),(2569,18973426985476),(2571,16042559885449),(2574,10280716258265604),(2575,20080190573060),(2576,20081801185813),(2582,33212953225),(2587,7473266488846991),(2588,4620002472362014765),(2590,59089049),(2593,25140474510),(2595,12736898866825),(2596,25413634697),(2600,17689003515052),(2605,41480257)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30269,get4 s30269 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30269 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37b8de23ce81d614596760709f5211a8cba59745175aa85d614581ae7d49d3a36984ae14f9e01145dbca71683ae12b9be214f9bf5075cdca3788df613b96aa26f85d61438bce282922a488967626e8b8619a89de7128c6a12b8cba6fc853e6f7809e0db8b6a0758fca7109c5242a8bba14549df1f7965a7f39662242a0ae597446b8b5a17e11a49bb37d89de37d84ee26e4a0b0f889ba277c1c26f149bf13b8df637289be0709c4d26fcdf626ec66a1754977386a1a5191c77625d425319182511cdddda71d89a677b447b0c8873611e872926bc8aa0d149777c09b561f69ee9250c2a2603493f00ba295233c13683f48c3140812e87148af06f837517ac0260128219106c14e106439f17a839e75a489b387a5e5116c45a5a543bb0ee9cea6c683e2792488b100882201e8ea1119dc361299bed038d75e11980e1220c7be261485f0709f05212c0b2455481f2e48aea2fb47ff03b988517ac39e17a9ce91fdcc8a2fe8f2a35647eb7749ec212b9d091f5c946483462303089bd17dc62217d9ebe0ea9d1d1f0dd2612b9de91e3c0c28d347771dd9eee1f79b511ddc7ce1f49b59189c6267c4466f6b49b5e12b9afd17dc5f618846031809f0519ac1a606d837517dc3c60ec9d090f2c3ca17d45ff17f9d8d189dd1e12b9de10f2c6260ec83ca6b4464b6f084ae6fb46277479b5a0eb9d89188dd8a72d83de75d460377784ae74645ff72d84ae75845eb0eb9b19172cad27eb89c911ec47a84345b744a92a216a9611168cb362ce9fbe35b41cf2be81cd161e10e7fe4583810883d14ac2a2968451f01ea4d1145ce123934513021815a80d44ff16b930113ad00e3b2446b5c693c9119c1be5d5445b4f1851a1459c39106e03e885441712e9f110e6c0b601c83990eec3ba6b483ee74743bb0f583d26d6439f5be83d20e99aed0e4c7be25e43670729f050d5cbce2f79d890c4c1b270d42832b6829507ec7be1e3417b07481ed057cbde497a45504ac3223b5a23d038c1a670140ab0cd9ef1002c00a02a80e204a89ae13a8bb66daa3ee7c7815e0e883ca0d49d96006904d057c00a038812a05789ae6da886a22c92ca4af9efe7c783f610785a22e080624009d967b290323f790460278bda38d412b02a800a038815e74b812a0e8817a6da919276583b28ed9f1d068c0722ba417b74b8c7a36d80d60eb93e20a09d962fa8fe27f4a26904ac0e202a800a057812a6da817a77c91927659d2e13d81fa70f8d367c78bda0c4a7ee06841fb13d8db65ab412b04a81c27c3417b03880aa002854a8af412b05e80e302a800a0579f2a0389f1e04a9d2e13981fa8e99b6907ec12a74b84e621a81fa76583660d59f0d0d9c1da77c886a2289efe273852a0c59c3d0d5d6ee439903640089b90c5c56237385e107ec5560fd858670f81ae5b285dd04ac1da77c8c6e21a84ae04a9b6a4649d960ec91927658bda0769df212b8c6e2de8b2e70f856202ba34e2399f0e3638cc6440a02e1e5412b2de886a21b8fbe3f08fde3db90023319efe36388a27c340e302a800a05780e27658bea3709f2a4b29d2e0769df231b84ae07e83a20eb9b6a0d59c3e4108fe604a83167bf412b01b81290d5cdc231841fb4b29d2e0769df212b8bea37081fa70f8e223eb90260cd9b6a7bf843e0c5c81631541fb370856207e9f0e0709b6a096c43e17941fb15892ca74b8bea370886a22888e67bf8d624848b3a58f41db1528c9204940e302a800a370815e155840e05685dd02ac00a0579f2e02a80e226b9b6a0769f1e07e9d960f28bce6da886a22a88b27c39efea078d822e0825a40041fb00280aa03883f64af41db00280aa5dc80e302a9f2e0579d2e0389f1e0769d9622a88b20c49f0e7bf8fde36087ce43c81f90c4cb8621a88aa22c9f0e7bf806e24f41db7cb80e27c78bce74b8b8602a800a057886a0c49df222a88b27c39efe360806e1f3876a40c8fde42c90f214c8c2e70f81da4f843130c580a9038dd2e03880aa7cb800a057886a376997a765831228288aa22c9f0e7bf833e6da843e17a433f2e6806e0eb809e1f4a7f290c4317002853e8af431300280aa37680e2321a0c904ae02e98040e302a84f600240ab002815e7ca80aa12680e204a9df212ba609075c30e35d8bce31aa43226c8fca43490aa38b8cbd04acada12681366989a6a1508295038c0aa1269f2e7ca800a057886a6da80e20759df202192ca7c78b7a35d831228c81290c4d2ca7c7a03222883f67c39d961f78eb1075db6a7ca8c6a002815e21a914276583127c78b7a35d83ca04a9a6269a81d50c4e3ee00240e36da9d2e0c480e276541d722881d67c395e670f40e37cb83ae7ca80aa12b9df20178b8e12680e29179c3d038c00a0579a6a69881d615192ae0389819075c54604d81d5038c54603843137ca80aa74b84ae77c81362e39b6a1269f2e002815e21a9a6269a853e0c49f1e4f881d604adb6a04a9efd0c4c0aa1269f2a12b9df204d800a14f848e2d28b3a3f8840e70f8c5237c8415) (ReplayFast.packedGroup 6 0x3b486f62bb82ca1418a4687c45070b296aa16c8cae1b886be3948c022f285066e84bcb5aa85b232b8ace2bb815682b8c562f29789315e5de6a296e130dcb1e28886fa0568afe01589aa308c2e25584c032bf949626a94ba82b8eee51f917e2518c16945491b66189191adc6b67054bff343979126ec9ba63c4bfb5c397e12fbc2e25274be754882e24f24be36d381be78e49db2518c1603a89da83a47e32af87e12f4ce3a5f14bcb25180ea0dd85e26c84b1f2f280ee4578f421b888421c7a6322c7a0ae0be943a505942216f8e6a9de4b1f2c780ee45786e22f28bd22108f421c7a6320be942650685be2f5e1225684bd303b8f421c480ee45788412f2c0ee4578b252b4cad20b28ba71df8cfe291a4fa263a5da8db89c2052a39239e87f20734b330be94252c9c2fa50d4b1f26f80ee4574b0b0b995d918fc64218f4b0353082224ee4a2303b8f41145c51662249df25b8cfd236c96e4a982c736b92ed03bc2c603b97a10b1c0ee3ce82c65ea451738e867630e908a454917a7ea891a61087029b442c703b8516a1e896e0418afe0b1487b9d895c1145c0ee3ce86e221ea17e14597a62b48791145c6e225b8cfe14588da25b8cfe85f89dd21ec0ee2bf887a288956121ec0ee21e9561288c22265d487b25b80ee3ce86e233f82e214540ef03b8f3a2888b0aa1e959223f896e258991664c994621182ee582a20a95c816221e9955288ca2203ba17e2c2a87a25b81062c04b1b5a897412c0c6e295c8b1a64882ee57695f22c09ada85792312c6c2ee5744b0b03b8ab70be9439288c0ee288a87a56488fe25b8962644992e65088460bb9606882a572058995221ec67e21e906d288c0ee1e6c2fa54340ef1e680ee0b28d0503bc0ee3ce865b0be944103bc9be1e6a17e03b86e2288896e2588dea2c1865a1c0a6322b482fa2ad4ad30b2a6e92adce665098aab50ba52e508465b0be8aee29d898e2aa866649fa63219684512aad4262b08a763ae8e6650a94226018a3a8519f9a4fb8c2238a87164f0a3761a7916929dd42650ba5365064a2333f8a21236c6f64ba479b3ce8afe1e688daa1e896e293d26a5f548db1e68f3a138479b85f80ee210a87a25b896228ca57207dc2ee39481f623686661d193621e69e69236ce6629386f655788da55c4a4f3ae953a55a955a55b4a330bb9581289cac25f148430bb82fa4e5475f0be93a903bc75e5e8875e37d8f3a03b86e2a1e8cfe145a17e21085d25ea86e214589df1b886fa1af8e521c0869e1e4a67a62180ea6d347938358eba463a0222469795145d49e526868252240ef2b38df6a1e875e03b8dee3728aee2bf8516067a5b680ea00226a8cfe2c3879221089e2174a1bd26ed5c608898a5210d71a21049ab673939d145cdf61d78dca173851685f971a0dd82e256a891624b95ae80095b1210c6a649f86be3949b4d145c5ce37da87a1d78f3a1b8949e52693ca3998eba33fa17e145948a52ea3222af9a011d7c0ee3728df63ce875ea1e88420be9511210c84285f82fa13ba87a54394aa156940a16486e24fa89aa1d286fa1c0a63126aceba407902241aa0223a1a31a534a00252f4843a1e87fd1d7cdf603b8de23728f3a26e8ace2c389eaa1ea17e33fa32205885921b889de28982fa52c94ee28c8e3a2af916e460906a424867626a97d61d78ce622e88425364a3353b8e3a5bc8f7651e87025164a270be9515277e87a33f86e22778a231a08a0b0be942d277e87a26fc2fa50f49bb26e8df6a1e80ee37b8de237289be174819e96da03a4e382ee0be846a33fa00267e93a6662878a32e9f3526fc9ba13b85d526ec55a03b44e30bb82fa4ef446b0bea52903bcdf63728f3a03b85ce11a84e1246cabe9b144e3a1e868a13888f756f82e252544e31a2a87a138949e0b895c5138e87a1a28e6685f84e205988f60b895c256a81d656c8eba49c48f752693fa51f94863ae95f51a2cace80a8b0d11ac0ee1738df63728f3aa1e8ace11a84e22c389f27fe81c206982fa0bb9c4e4ea939234893bd11acace37da87a03b85ce3728f3a1388b0e27c9ffa0be82ee4ea939262493bd03bcdf637b8f3a03b846a2b3a87a85f8b0e27c9ffa1ff868a23cc2fa0bb93891ffc2fa0bb93b51a2c68a0dd81b60be82ee6ac8c224e8468b17586f61cc44e313888f511acdf611aa87a4f28ace2c389f27fe82e2548446b37d8f3a3728dee03b86e285f8acea1e8cfe2c389ea27c88f67fe846a0dd88f2145868a1ff48f306d9ab111ac1666ad9ab214584691ffd88224b989d1a2e2822c88a56145988224598b5145cc22145868a51f453f2ca95c9138c8f227a8a762c3446b936971d075d5b25718d2255340ef03b8df685f8acea1e8b0e27c9ffa0bb8f8103bc4ee37d8dee3ce86e207584e29dca032976883214f80ee59d967259e96665968a3a2af891903bc7fe03b9876622846a620453f14fa4e259687de1f69f3914fc0ee0fc851761d988a62098862af8e3a28aa11911acabe28a8919075c4ee5aa8df6)) (q (ReplayFast.packedGroup 6 0x1b8c9461ee468305b965119cd112482460f0eb91d913bc18e02fa2190e0ce6a19ea2b907dc0ee8b941775e7a6e25e840ef07d80ee354838205d88f60e0817603b8d521ff41770e080ee35481762bf860d0e0c0ee35483821c4871e860893e1be869e19c976e13b8d522ad46730e087121be80ee8608d5224f871e19c86811aec2ee65346831a78bca13b46731fb82fa50f9416506927a50b460f2f882e2210956117ec2fa52a45170be93a1141c2fa53044731d8947d0b2cae20b2438303b8d5203ba39e0e0817611c989e63180ee86098821d8949603a82e256f893e8899b7d11cc38250780ee8e7838211c817603b8afe1b8a18214189ba63d851663345070e086e21e497a511cc1765e343832ad83820be944203ba39e05d8a7650f438303ba39e0e081761bd919a86096aa1af88fe11c9482526948a604947d11cc0ee2b3a13e27c89e246683821bd81760b895627fe870a1ae926623243830be943a50f944203ba39e05da18239988421c0942698c8aa905dc0ee2b2a12a05d42cb1e7887505dc472507838211c82ca05d87fe03b9fc211c83820b281761418c16183a52a0bb81764e685fa07d93ad17ecebe1b885fa246460f03b870607d8e5298c869e2fc9ee505dc0ee7f0919a895871e1c4895227c8a1e2919ffa183872205885be1b8817651294d25359762532417716f86e219c940a345817641f902a98c874919ccc165ce93f650394024fc8e6a2b7460f52b94aa51194625ba94a10b2c38216f847203b9fc21b882ca18385060bb8aca4ed93ba4ea89522148a3e1f893ad183c5be03b9fc224885060bb93be36893b5141c2ee4e842cb0e0847203b9fc21b8919a8958b2625489f22919ffa0b294d253594da1a094c90b2c6e2141816216f8d720b2815a39142cb1e788fe35c9b320b288a279b87da41e9e8e3438b4e47494ed141d4b252b94aa1a094a10e0c50611c80ee1b883820bb80ee1834383466a2561c7871225b8a465da950654094725388e6a19c8381183e2ae4ec450711c86e203b919a895896e291950654294e21a0950111cc2fa30880ee8958a462c982fa11c80ea39486be6eb447303b82fa7f097890e0ce3a2afa29a45ca3510d8c2fa5e741f78e780ef0e0836207d8ace03b8afe11c8f3a015949252689aa520893e94c94864a487224fe447311c8a221418472a1e838207d80ee2bf86e2457959225886be183887a26e8a266b6916e460a076424a0d6627988248c98c5183c6be035a20a058860e289a6d23bc916e460a07642487e62758b0263ca7966224b03835a10260f49d7882871688e47e7629989e86b9855183d8ca62198ba1f998a1141c1f61bd96aa03b8472a1e83822bf86e245795921af8962275887a26e8eba2898ef246090664248506183989e0af98b5183c2225e3450730d95ad11cc3820d881f603b8afe26a8b0a3d043830d881f62b380ee11c8506015949652483822c08a46459a0ae044811e51f80ba2978c167ff8e8239f94862f2869e183816a70a4b034ba836207d850601580ee11c94922c986e21bd8c025aa48d702e9ffd141cf4211cc36207d86e23ce896ea1e9496526949e27787910e0cb264e743630b88c5607d8506235979e5588ace29180ee2678c623158bd609281f60358aee0a8871e1c4893e33f964e2f2869e1be87be94c8ba6203882212681ea93f8e2a0e084721c88d622c08caa7b39edea2485e674483a20d84b030928bca6278b0260b48d73158f41141cc623158bd607d80ee141979e558824a2b3871e24f8bca5e88a522c388fe5e5978e5d68e6a23545072f58c622898c5609281f62b380ee1b895625e3893e342a53223f979e32a85065aa86f69b497aa5e48ef62ff9189141c5065ea4a272af8a25318c2e203b824a2c981f65584c5703b824a2c281f63084c3723495b648c95a92f5c1f65e94b2782b893d2c0c21e0928a4209a8fa64a544e32c0950d07dc1f61388b1f015884107dc0ee138805624fa0ae07d871e98c87121b885be26f82fa5098bd650641f707d84e20158b25138cf4207dc1f63ce84e229595922888b225f58b1e60897fe60782ee04195a6575984e5bc4b1f07d8f3a0bb958603b84e2a1e8962275c70a88ea885138c9d63ce81f61384b0b85f893d28ccb0a52f469708c86960a241f707da8b60418b1d07dcefe2c781f6288e87a2958ace03ba53a8f49166203a24e80341f72c7a87a2958a223bf8f425648b2237d896207d8a312c7ca222104a5f02c80ba8014a230418efe3d089d785f80ee24fc93e00e821124fc21224f801a00d80ae16148c754da101199e33a0ce450723189225e440ef14186662c780ee2b48a221c78bc921ec87a63b48c73ae8cae2ff8efa448912641aa0768088f0e9f089d62978abe23198a9300d49a16c8cae3004be34e582225094bcb9bb976d2b4ca56880450703b8a221c780562c787121a786fa13b8ad203b8a221c492e913bc6be39484ee2f840ef28880562c780ee96380ee2c78a220158c360ab9bfa) (ReplayFast.packedGroup 6 0x49b84524a1844601280260368f2e14a850a33f452b01280260368f2e0a88ace03ba5a2a1e850b37d8f41114c4524a144ff3d1934d114c3220c680ee0b18ace0d88a5629185ea036926e111c2ee47c43632d88b462c3a13e22a825d0b1c50a4b3820d078c2fa46c414b052820d044c1120d89435044e5d60419579036cace03ba33102fcb368de404f00a83228a44047293981d00ec4527e4844500ac02a1d4a3d293e8ea669f92fd00ac0be0368046354802a00e8ace9bc81122d08b520138c4e0788b9613f852a03a82c66e78ba64e0452b01180be0368ace9bc91a24ca42c707884fe0138b9625180ea0b144ff01180da35491ce47842c707880be0368046354802a00e8ace9bc811201380ee2d78b426e49b6a2548ee633a9ba5078c0be0368046354802a00e8ace9bc81122d08b520138c4e0788b6639287527de9bae7d387da2d3404703680be01184fe25882c513fc04613f8b422d7a3b1011c0da02f8b5e4a9804e14aa6a2256804635792ed14ac1e20138f4203692a603b8b662d08e4a02fa27a14a857a4c9932a4cb8caa46898167c986ea4ac457b03692a601381e23d0852a015981615e81e203680ee1d485961ba867632aa0ee7bc87624d7467703680ee2d98b4239287524d58b969c645974b092c627192b914acb4203680be89e81e203b8b6639293461f193424cf93163059f1a1ba98164ad404f02f80da25892ee352928a03b804e2b3a87a14a457b0be91e513fc4fea0641e3078930d13fc0da2d78b424a984fe33b41e30789a324c144ff236a2ad078c0da03b8b662d08e4a02f87521d681e213f89624bb8d4a4b98aca23692a61fb9f327878ce236d820e1289ea513fc1e213f92e603680be2b2895234244ff03680be1d5857a3398f2613f457b07892e513fcb2603641e321a81e216584fe011cb422d78cea03680ee02f875200a875a011a6fa2569fc689e92ee158857a9a9843297f45972d0886a2d781e233a80da2d98e4a02f87524c084fe32aa6fa89e95fa9a9843e7a544ff4c192f64b789c64c041e303680be28389624bb8d0207893064bd93124b7a1ba4218675078e17e036c0be1d680da07884fe4c393064bd92e638e89264b788fa44693223d18d0216548fb13f930e4c192f638e81e24b98b662d08e4a2d78cea3d4a0de4c047c72f49341165c1e20368b662d08e4a02f87527d385967da8a362579331165c93603644ff0c180d9078c1e22ac8e9e056820e16680be078895660996322b141e32d78b422c496323d48b662d08e4a7e0802a2d0815a08384fe7a985e223e9e1e12b8f7275640db2d98b42392936e4dc87c603681e24d98f52165815a7e08cae08345974bf81e24d985be4db87c62d98b423928f527a98b5e13d8ced078c0da2b6936e1f192fe02f87520568ab27ef820e3a785962b140db4d4936e1f192fe2d98b4239280be1d4875a078933a2f280da3a7859e2b18bd62f88f4644692aa4c7925a1d89e692f8c0be1d49f4e21c87627da895e4c74ac72d98b423928be22b19ea52f8cf4637792a92f5cb662d08e4a7e09e963d18df64aa4bcb4ce936e1f193722d98b423928b5e4d98cea3d4a0dd2e9cc164684b9746d93792dbce9a7a54b4f0be91c5078d36e07892052c9cb9602f47472c987421d19ec12c9de4e1cf9e312c2db2a1f69e652b8c4c27414ac73798db64bb4ab302f895635292ed13fc5b213f49c32ac9a8277384b27a64857215a05a22e420f08396a91b7ced20ab8af61b7870e573446f1a78451083c3065aa82ee11b820e467446f0838106550420f11b89c21a18ac62b896d20b982ae5ad820e11b8ace5b080ee55187020b48c1a5b34ae32b189c25ad820e11b8ace5b080ee0b996f255191820a890928bf82d12b1c9c21a196b65b0958a08349c34f782ee041953911bd6b65aa846e015938d11bc0562b380ee1c482a21c782d211b81ea46796c2083a1128c7908a5b1877f45e96f1083d6b22b180ee2b8966e93c8b0a47b820e1df89c12c2d66e2b180ee2aa4b033d0a39d2b8c2ee5aa49c39ba8cfe22889c1287c5922878a212b7c4be1299de277b8e9a7744ab36a084a212f9e192abe8722ab9d5212c9ce12abc4aa1309e192aac20e8cc4a77248891661f4a6335d8d7a7d64a3f9739ea27dd8d9a7d947bb1ee9e727a08d7a7a147bb1ee8d8e3609e911eec7ba79d4a2375c8d8a3659f6d287cd863669f5d275c4b26ed49ab7959d2a92f9369246d62678a48fb152854623e47d750e94429d3942d1cec73a1f5990e24b992508ec15208e477f1dfa055125d8e212548f73639e49232ce6638e914d21ecab22ab97c521dd51e0bc96391dfc20e1df88751ffc7fe0bfa2c91ffc7fe53e48774279fe51ffc2f24ee47ef8af88b91f9cc7a356460b00c86091f8c1ea9d347bb35d9e79104cd722fe439b10483991e4c07e298478f98c8bc916dc49a16d474b2de8cf1188c56a1884707154878d147c3fe14741a310d81a11bec0ee6e2447f22c847d036cb6e03646f705396d9))) (q (q (ReplayFast.packedGroup 6 0x12681664ef95c657a955603a868616b816e11f4167126819e3ae8e6605985ae1bc875e2459c2e791845a37880ea1808422001416705981d649c95b1126c7be0bb8166126451716682ee166896ea1ea17e145459b19c8e06175896ea1e834e8ab819e03b816626a95aa553859a31285a126ac96ea1e89d285f849b0b8849919cc5d625ba87a27486f2059a17e9698499175c96ea1ea2a9168cd726fb9c327018dca3789c3a70d8cb612b9bc210883f61688eb26f645a36a984b26a6449b52793fa521947e3ae8e6657d447f11f849a6a79c026f9842a12a9bb9126c49a6fa9aa212a84226ef449b10784366a584aa6a6447f7019aa610d9c25116cc8e9c493910d4c0d2014434f14486a60d3896e05683522c88a5229188424948e5204686be3879b4d0d4c7161a28572156847d0d3cb22294811a27a8aca25b80ee274919a05685d60558e060d382c640b8dae981847e374845a1c0835236d83b911fc0ee1a89376486435336a88f224596610d3cbe20d392be1688351116c15a17580ee25b8aca2c88a52381815646689d204689ea2788d722bb82c68f3902e334847e36ba60611680da1a2849aa03a34e0108d6e1caa63a026867243d86162f683723f690b626a8b7e1f387de6c084aa6b54b7f59596821ba965926ac77626a8b7e30b445b175811a0678e1611683ba1dd961536acdaa5964db704692521a98db63878d561bc9645387d71a67f47eb1fa8e1e73184c27754e1f12a84b27444e173859bfa1b99475385c6f21bb9599383ce0e66799b612f99a5383ce0e12d84c26894e0f69384ba6814e072bb81360a089e22c84dfb6da9bae3b99ba537ce79a36e9fc1368cda223a4db336c9e7536fc9569994db76b384b66c54da736d8dbe3699ac936fc4ba12f9ad136ddb2a6b884b66d74db31309cf136ad5260b993cd369c4c26c64da327a8a2d35bc12e030805135ad9666588aa52fada1e6888aa508ecbea08e48d710a8d05084c21202b88d5358de2e35d9e351a6c69a1a7827a1134d5f0f39b25355cd1e35583e27394d570fb8d1d354c4ee161463b18e858d0b5c2d603b8d529cc9575354c0ee0b5820a5e647b30be943118bce762f6862d0b5c2d6354847b0c181060bf941d0b5c2d635541e70798051117c216263895616180c607342430a88afa117923e1ec82de0908479355c0eea084d5355880ee428449332484912e5cbb613c4b5f324848d288cbb61184a1f28d82dd1eec7ba2878d9228843532d783522ea8e012d7cbb60d48b9522ecc5a22e449b1268b5d2d0c49a48d47531268b41118c49a11846df1268751083c49a1b7403b126803900ac02a08349ab12689a9351c49a8754d3f1268e4534dc49a3a54d2f126a4cd233c49a2334317126831511ec47a0834d2b12698690a0c49a0a0412b12681292accab20834d271269621348c49a8294d1b1269641343d68e0834d071268fa933ec49a6844cf71268f9533cc49a3f14cef1269055040c49a0404ce7126a0c9170c49a1704ce3126929d033c49a0334cdf12697d1293ca4e0834cdb126a771335c49a5b84ccf12696ad332c49a57344db136820d331c49aa284cc3126a23d122c49a1224cbf126a65532ec49a4ab4c9b126a305325ce160834c8b126a67131dc49a3fe4c63126a625315c49a9654c4f126a4ad310c49a9294c37126a065306e45a0834c07126a3c9300c49a6684bff126a3092fec49a3d84bf31268c052f8c49a80c4bd7126a0252f4c49a7fc4bcb1269f95140c5020834baf1268f7113ec4fa08344d3134820d139c4e608344f713d820d137c4de0834153054820d132c4ca08344cf133820d0d3c49a0d343531268351175c49a17545df12685dd121c49a12145e312685e12e9ccd608345d3174820d2e5cce208344931268491123c49a12342971268295171c5c60834b734578f51106c1561064b6f0168b6e128849e6694b6f68184aa667473795e873612991d67bc4b6720c896a3d44b5f02082c23d6a1bd2d4dec23a69f112d3cb522d39e812d4c4a212f9e0d1d5c7562d484b2224977a78a4b537729dae3a69dbd2d3c4b276f44eb82084e92d0c1360a0a4cd2cdc2ce9924b277c19d1a12e9e450f6c2620f6a4c203c423b32487ed00ac02a08e417f00a817d2c4c02a8e3441b00a841911ec02a11e412b00a8129073c02a073458700a85852b1c02a5af4ab300a8cd9293c02a3374a3700aa10d0acc02a0ac495700aa5b124dc02a310493300aa215249c02a80f491f00a9fe523ec02a3b548db00a8ed91fbc02a2dc405300a80511f1c7766d5475b128a5991d5de822db9e311d4cb469d2467719d9d4612a9e0d19dc4c212c9cd1105c6767478416792467719d84b61309e8119ddd4612f9cf517ac4a26b1459712c9db515edd2a75384be740452b2eb9905142cb9a01b83de1f3a33aa0f445324c8ef5111c452111890a2479925114c92224e894a646444764e893664741e37ec84ed012c04a49b415b056820d012c3064a1804a01581e249b404b) (ReplayFast.packedGroup 6 0x11edbba0699ac9050ccba1228142121434f00f80220ad42230d3934d011c4aa6f9401701180165e381660118469005c222011801611ac20a5e6422301195620bc82225e8434f8ba89c1011c046082cafe11ea821011c04605ac20aa08404705a816603b80160114147051a3660b1416b0d3816a1ec816a041a55905acf3a05a8b1d0d3c47a0d344431bc86e65e1434f2bfa5590b9e51e863887d0afc2e655281060af93ed0b9c2ee5b742cb2dba2ea06442bf0be96dd0a7cd2e85b42872b585c909ce3de0b1426b01ba601095c31e35b423b0c88239093cad62aa424302188c1084c3be204416f110881d03bc01603b81662bf816e0888212a1ea17e95c8962559958255c890255b4213005884105bc2ee005957d03bc16603b816e85f801608482ee577421329597c63bf8aee08481ea1be8a9625082321a582860a28072045864245142139d397cd05bc016059956a05980ee5f18afe28ca7b656282e613840ef5a9816603ba5721ae401785f816e5ee821205b80ee05a8f3a005a17e5eb80da07a8e3a8448a2a30e908a454917a9b2a1929d398661c09845084c16e85f97bd05bc10605b80ee05a80161e680da3ce816608482fa53a421307a85062ae892e94787620bea686545416f05a8f3a00580da084816e04181ea9d3865905bc21203b801603680820598182090a87a258816d090cab6005418301282a2219a302161416f07a8162041816d03bc16a3ce80da0208ace85f816603b8aee2918cfe2588dde37d804a09382b6255858611781820908c960b1889a93f4243263951a090424f03b814a04d8c8a0b1421305a801685f82a203b8212052812e1bc868a2198df624f80e1084c16a3ce80da020a17e05982120938256a1ea58a882820225897c6655935a13b99363ae8b19095c0da020816652f94e647795122918cfe08185861178eba25884ee39894d28d79409093c2fa005421305a8f3a00581060be80da020816650b8cfe258804a1618162084a0d651042134659076509867e50a416b005a17e2b381668e7a13e2c5a2c284a89f223f9ffa058816a08497c609382fa53294ea19f8a2641b907e41d905e40a91967f6a0d653187121c8871e51a940251386ea1678271093e39e0848ace85fa12a00582fa528421305a80160848ace84a80da07aa17e093a1129d3908a45e96f20be94b21c49461093cace84aa17e087c2fa52b421305a8ace84f89f20369ffa058a12a8b0801607a8212947908241a867e0be9429084cace84a80da07a8166084a1129d382fa42297d645e87125bc9465084cace84a8166141416b059a17e2b380168b0a39e2b3a12a84f89f27fe816205a80da07a85fa05bc16e0be94bd05be51e420906a19f82fa534416b0be94e5005d7a203681ea5e9816a9d380da07a97a605aa112420898a85f816600598a661b8a0e015871e62394820b2982d005e17e05980da02097a605a899e1e28e3a005816e24b876208498be2588e527ce421385f816603680825e9816a267878a3ce8a0e015821224f9b7d05bd88a2839871005c0da07a816a8448c3a45490963df90824028e3a2af8a2a262a17e2428902211a24662292da4b4a2f21d98712015871e329985251f982a3af867a0878e6a18a8eaa34e826a18b85f217b829e005416b05a816e8e78f3a5ea416f03681ea85f816663397c661d8a0e1c880561c78a3a62a971252298365fe80ea19e821e3e8907105ad796036808285f816633f8206258804a835918e465905e41d97925e386820af814a161816213b867e5c1416725b8cfe27481668b5824e05a949a05b949d05ac24e25b89d2059816a33f815a5e980da07a86ee05b98f261898ce1c08abe38e9842967867a87a416f03697a207aa74e5e5416b093a0ae25b8cfe27481668b580ee036893e07a825603a9b5605a80ee0598aca82b89d28b5893e8ab896e33f824e03681ea09580ea6d5816e056868a2c889e22bb8dee0d3855a33285c1095d88a09598850d3c0ea19b8f9e1f14257620a74e61d424f25b8cfe27481668b582fa036943e07a87d5084d87203a9485075d3d26b24193016819212884b2689419368184a66934167059896e8aba87a0649ffe27a8b21064c192352a001064c12e25b81d608488522b290c696da5420648dca36b8dba35b9fbe0d3815a316844d075c85225b8a527f487a69548df29a2883905bcdd222c877505ac1ca6c64167274896e03b816605ba87a0d385ce175816a09389de85f815a16b86f279181d6095891614f95d5095d5ea2ca95e1075c1d64ea424f05a816e25ba87a17581660d385ce56c896ea1e939e29089d25718cfe85f95b623495aa2628abe1e78ae6095824e8b7416b05b896ea1e85d6059834e173846a3ae8e660bb82e233fa17e521948a51fa32205a8abe38e9272340a50286588c911ac2ee274896ea1e8bed075c9164e8416f25ba87a8b3416705b816625ba87a6fe416f25b8166a1e8469059c15a175896ea1e834e8ab819e27480ee3818516)) (q (ReplayFast.packedGroup 6 0x6d79ec202b9d2202a9c9e0128066096832e05ea8420ce9f262e69ef2205a3ea01fa1ca26d804e089828905ec2d60ca9b5e0289d2272780663ee8f9a98b84020b5817a727432f0b58d020cb425b0b59d2202a9c9e019832a6d78d02096832f7e986c5096c2d60b184c610f8fae1a0832d02ac2d6028832a6d780ae74880761069f1214c8fae09682c610f81161a0881602a425b0b5832a6d780a20969f0514cc2d61069f120ca9b5e0289f06131825b15c86c60058d8a0969e4d131c2d6403a0820289de60b18fe210f9d8e1a08ec9106c2d67c18d821b1432f0b5832e748415f1339de503cc52e9158fd63e18c7202780f22458946057432b0b5885d06ec2d621b83367c490ae7bc41a30e69ec1049c2d610640d706e9f05028c2d6028831279340a30b59c367489a4e69580d66d7807202884ce7798ff63f9a02e81c81267c181a214c84c6763832a7f7839a7c4880e7b08b867bc83de01b9f8914cc2d60e8840a24b44c70b5a43a09ac3b299d9f11068c2d637d9f29049c2d60359b5e02884ce7799c363fd8fea40685327c48fe681ca02e01c9d227ca81267f7881609a9ef1049c2d670d9a4e6959d8e90e83aa7b081a22e486caa16a155028c2d634080d66d7859270d9d226929a521a0877625083a2102843e7b09f067e99d8e7c495e602885362e18c6631c89b22999de61318a3a3a487ca0498b423fb8f6a005861e1bf9769250c2d60359b5e70d9d2231086827c483a21028b86763896234b879225049630b583a270d9d8e74888a2250def224dc06e91740d703582d670d81a66d7477320586ca1dc492f90e9d8d1fbc2d60fb83d27c48c3674847730b59f291a4c2d62658b6e0c88c861fb44ff0b59d427c384aa78244670b584fd0c5c2d63d2934d08ac2d61199c05018c2d6021a2ea33d822a11d8bae31683a27c69f122ce8b3e2dd9eee24b841e30983f60b59ebe6d69d8a01881a670c40630b5806209981c27c08936411874e3518bfa0c5886a7789f1681e877231b852e72690de9158e1a38c8fd27aa90161a49f8d24dc2d60278fda0699c322fe8316778a4367c5492f11d82d679285b21b140032f6800230b47c70b59e3d11cc2d62ab436b1f1923a54b42d30b582d1050ca7e2a582ae05042f775584c27df42eb616836a0ba84720bd43f30fc892d1e6cd561e6492f8ea892e54a9acd24bc3e247d492b28da50d100c07204b8401244c9127dd9f7235f9e8d244e54e7a68d763649ea1242de465879e51082cb462d88cea19d416b0828169240c8a20228c75196c14a255865923dd72650748d32f2848d232df627d68d9279f48c35dd86ee5e945072f5850522ec6ce141489b66e8e0e0a0489369e953e6878d7668b487f01e8c99204d97e12f99691ffddba12c9e451f5c8121f547c71ffa2d238e87c64eb82fe24448671289b0d20ec8362d384be12c8d8e76e483720d8d9623d48377c08d92791481f0729e4d1d6de4e7c48d867c847571d588122b7875a2d447d722487d67a5481322484be1289e151f5c4b277247c70bc94dd1b6c0c20d046d70d686da3d641032a88a8a2a58a7e1b5810115ec57a99a47c33b48cc115ec57a13084ba79547b30bf83064f2479f0128d510fce3aa0f783f11e6db4a9039acd1ddc4361a0476737082591d7cb1216147030ab8ada2b146fb37b843a24a46cb37b908d1b1c01604446970058f511a2c20e318468715c82351a0c01624a467f31f8edd19dc31a0c882c519cc016457466f22a8525198cb2636c84be12d9d3d085ca7662c894661c401b2b5801a085865905fc17e9848051196e6ae0b4464b05f96f5190c08635144e319b84e213084aa6c3462f72e84c2767462b7468df674b448b1f084890fcc3c60fc9ac1172df122739ef113ede426c69e4a2739d6909cc27210bcc9231e82c5100c0ae01443532a5884a247434b0b5958d0a4c4e6309834a0a48086263899a08682d6198434b139841e29c834a2a58cda0b442cb263a0a206440fb03e8c5a03e898e056a20d0a6c62a6a341f7052805103ec9f627880fa07d92ca1398c2620d40fb021898e26689f627f89e208680fa042829a10b883503ec98e2668086086831a27d89e2404a80605280fa24941f78ba8086172831a2a48a8e26589f627881f620d882ea018c4a2ea8936100a0aa1348c9e0b2a32a23980da162819d0b2c14a0d441f717281f613e866107de7b20c6974627f90120b2810a7fe81f5172c31a26689e20568086404a0aa2eaa636172462b12f9a3517ac1d612d85ea6b2462701684a2685460326488b917ec3f247e45ef3668d8217b45f33c68f3d17bd05279484aa73f45d71b286c63d645cf05585cb0538051168db966d684b26c2459f2cea0a9166c8fe1119fca1ce453f395811224e9689145c7b606288ed13ccc8613c45073308aa50d4c9fe27d899a0d4449b6f3864a130849913bc60213b84b21309ccd13bde0612a9d3d138dac612c9ae1126c9d66f3448b7849f2212a9d49121c016149447f19d8625) (ReplayFast.packedGroup 6 0x758432f0b59de10cac2d677c43130b59ded0bcc2d676c42db0b59afd0aec2d66a942b30b59e290a3c2d66d0428b0b59c0509fc2d67c7427b0b59d9509ac2d66da425b0b59c3d08cc2d6796422712e8001084c2f255781060bf941900de16e2a6803616141c707188666ca41c712c84be6be41bb12f8ae1068dc1612c9be505ec2d67c09e0212a9d3905bc85a9ad415f0538156354413f0b588aa0b1411f372855e184411700c82368d381031568235038c1021b540d70b580e1002c2d600240c30b5a3ba79283a674740ab0b5839d028c2d617f404f249a581000c2d60139e4e0c482d6028804e79380027c888e606f858a88e9b5d028c2d60138259023c41e44f406b0a98051013c2d60009f22013806a70d81b67c1807b373855e178406b0b5804e0009f2201a8ccd013c2d60009f22013806b3729f29013c2d60139d8e0009f2201a9b5e01e9f0606d9c360289f122f684e67488b86158808e02ba34e17984367b0a3be3f090b602a9ef2030894604440c30b59f127c181b670d80720009f2230b8c322528b527ca9f262ee884e030811e4bc97b1030e53243b40ab2e187ce142893a30b40a31588765023c2d60009f220e883b21798dc27c4407b0b584e674880027c881da7798dce01e9c3602380a2046876e7bc826a27b40a30b588222039f122f19ef1023c2d674883a20cc407b02b8562239a34d01ac2d60009f226939a5607081a67c19c36373815a8ca890e3c7a181013c2d60009f224649b5e0139386035404f0b580027c891922179b5d000c2d60009f0601380a20709b5d013c2d67938366000c2d60009b5e02a81be79340030b5804e02a8d0200084321d686c5000c2d60459d8e02380ae02a9e4e0309de61468c72013807a01a8d02071921e1ef880e7c4875a7bc8b82000821221a8641045c2d6013831a023840201e9a4e69583fe1478ea2296822615f8f65023c2d602a80c2779804e01e9e4e01a9c36048811676383fe3a8888a1ef880e7c49ef22e0a442438900e33b808d045c2d670d9e4e7798c7201a804e340835e2f7a7de1638b2e3f685b631390b610a9f127b0839633d9f25030c04e13482d6013807a02a9e4e3139f12030842a0ff9ec2763811670d813e7c98396438a0820a39eae1b085c104fc87e01341170b5804e1158fda42d83963269f25030cd0601340ab0b5804e02a84ca0308c266d740c30b5804e02a80c215180d70699c35030c15e13240ab0b59de6013913e0b5804e02180a26d784260fd9d8e14b82d60699c3604b84e60ad807e21a85c9028e682013406b01a83a244f804d01ac2d60e8804e793806a6d783ee1fb9f121348d0d01ac2d60139e4e01a9c360e880a2147811a76383be7c4882203540a301383a244e82d60289ec209f83a201380862ba9e4e01a8d026939a5677980aa7c483be76380b63d9863a9aa40ab0b580a27b0827a727827e0e8804e0218aea9869f2601a9c366939a562ea8c3605b8ff6a0b8ffe3f99ef21ef8581028c2d6013808679383a26939a560fa83e60ed9f126d79d8e147a4863a88a5a08c88021978a1901ac2d601383a244f9e4e028806a7c440a30b583ea0ef9ec20e39d8d01ad456013c2d674880a2013806a02a9b5e02b82d60e89a4e695921e7c483b20f781a276340ab0b583e20f483ae02a406b0b5806a0b1804e0289a4e695811604f817a76380c20548255030c62223786da0e180c20b39fb105ec2d604f811602881ba6d7817a9a241bb0b5806a793804e74886b23d781b905ec2d601a811604f80a219d9e4e05e87461488bde0b1804e7489a4e69580ae100a23a22f88de03088a61e482ce7bc9fb20cd86c218c8faea00872a42c8c663bf8d3105ec2d6793852202882c601388fe6939a5606f9b5e02ba68a88e88de03088a61e4970a2b38ad60b39ef25c597225c49c9e26989a29b7a39504fc2d601a82c615c80a1045c2d6028806a0b185720b580a2013812e0b19e4e6939a5632f8bd21d483420ae969223381be6d740c304f82da1b3849501ac2d6045806a6d7804e0289d2205781ba1338fae3f09de642d84ea763831e0308fe21c186da7c48b862f3817a10185d27ca828a30c8e420b59ec26d7895a2b48266971947d0a2c2d604b87be1f69ef2228808a1e28dbe261417b0b5a00a7ca415f0b58cc67ca411715680a101fc8a20228d4501ac6c60b580a202b804e01a9f1210f921d01acd720288d3e0b59d222e180a21e58fae01a85e61029d8e13a815d01ac2d6154854676384ea779404f0b580a27488d027c1832a6d780ae013806a0a2a88e10d817a1dd9c9e7c49fa60198b862f39ff63f090b630b87be1f3811601f9ef10a2c2d6096c81e7c1406b0b59d220969e4e0b183d60e99f1201a9d8d096c2d60e89d22a23817a7c483b2763831e154a47618d82b105ec2d6748a88e72780661dd9a4e69587727bc8b9a01ca56a05b87be7ca8dee3ed9f26899883d013c2d60289d227b0804e0f383de0ea80ab7939f123f89d8d013c2d6028832a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c83d64af839a2a682750e6c0662dc433716e811109dc3ba92780a9093c39a0ac41f30198ca207c8a9a02b867221d824e0448276489966a599812621e8e5681a965e42f905e808845259d427707c8a9a19c8876093a0a201981120a880ae0f5812e16f830648b969a10089269608f5621f41f301981f282888b20228bb248582762dc888509dc98e2be82a281741f301992be07c88aa09d84de1ea81be14c87060b683363eb81be99187b1221c8f22f947b354c83c20e584ea18847ab07c88aa09d84de01983d64af83ce1b682f20cd8fae99195320f083d213a863509dc06614941f30f5806609d805620c8b9e07c815a033853f0ed81c20d941f309d805620c81f220b87aa31441f32948a5a14f87b207c83b50f5c68213d427722181cb07281be0e94067230812e3788dd236b92be0f581ca07083ce147851a0ff83662a680ae95a8a5a01983de1a182b209da6aa3d9871687d8251019e56a1ef80ae2a680720ff8b8618d8bce04b8d7230b90e63ec804a249812601985210f5c8c204b8de23778dd236b92be0ea83b618e841a0f581be2e183a601c8a9a02ba56a1efa4424398fb2012892604984ba019c2b60199ff5230cde237788c207281b21b048c30ed81b60a243d73778dd223083d60728419230d2be37781ca0ea48bb0ed83fe1f386d90aac2aa02182ae315484f35f8d760ff46d70e586d61f68765165c6da1659e65191c8321918055110c44223047a752686ee517465b1b1978e5e497aa24197a117ac6722bb834a2cd40ff03f8055099c2660ac458b1e98055127cf4e002422332b822111bca52015445f0368ace2bb898e291a39e3c68f2204c845d11ac0ea520422f0b895bd032c0b2032822e11b41d707585ea14c849e0b641432a2814105dcc5a0b1416b2b58659045c11605a8175088c6f2000417711a811719c81165078c220458ace84f89f20a882de036812e07a8175045e18246686728e786c621080da24f81ea9c081160888a09045e39e19c80da85c8ace84f89f20a882de04b884e0d2919a2bb8952056888e22a819a04588ba16289121d1c4760b142232cc80561b187626df8746804873e44d41772b3a13e005a18205d8672507a39e5e589f2015834a46688fe2bb80ea0b8a016558978e0a882de056888e22e8d3e088494320c8055042c10a015491782b8055242c85288d805503bc166242405725097b203b805624597891a7c69e0ac40ef03b978a25097b219c82fa52c492f32a8001245c2fa508421f32b86f2170800103bc21e2588efe03b8f428e7896e19c978a52a82ee245421f5e2892e5e28672087496f0be9789258c92e5e240ef5e280ee24b49430c1978924cc6ee000492f0c197b107dc15207d491b3d48009245c6728c894a24e88e3a03681ea9d3a11252c8c3a1c791529b29445242caca34248870ed83661f486d91dce7ca0d9468703083d20f5876d170cdde19b459f1a18d51079c91e079456f15b82c5089c2ae1dc40f31bf80f21b541bb16781ba08985c106ec1ba221459f08c81ba7a644376f184c2712427f09f80010a6c29a10d44cf68e84ce12f9a91068c1a20a2427f09f8d76184448f04d859e12342d70b58909191c2d6191483b0b5883920dc2d620d48130b58811226c2d622647ff0b587fd1f5c2d61f5420b0b58209196c2d6196401b0b58019122c2d6122468b0b5868915ec2d615e46770b5867517bc2d617b43cb0b583c909cc2d609c41d70b581d517ac2d617a490f0b58e0d13ec2d613e42cb0b582c918ac2d618a442f0b5842d17dc2d617d41930b58191168c2d616844e30b584e1237c2d637e47eb0b587e9051c2d605148db0b58da511fc2d611f44ef0b584ed088c2d608848cf0b58b6d1d5c2d61d5468f0b5868d198c2d619847370b58735105c2d6105420f0b5820d22fc2d6270424f0b5824d222c2d624643bb0b583b921fc2d695e43570b5835521bc2d64d348670b5902d217c2d67e9449b0b58499216c2d695f484f0b5a5a120fc2d6350481f0b59999205c2d64a648030b5a3311fbc2d630647cb0b599b91e5c2d68f347930b5a3411ddc2d624c47730b588d91dbc2d672d47670b59d891d6c2d67be47530b59eb51d1c2d67bf47070b59b511bfc2d677646db0b59e411b5c2d676046cb0b59ee91b0c2d670b46b30b59ef5197c2d6696463b0b59f0918dc2d679446230b59b61187c2d67c546130b59f2d17fc2d670e45d30b59ec5172c2d676445c30b59d2d16dc2d674945930b59cc9160c2d674545330b59ad10b1c2d60b145230b59c79147c2d6681451b0b59a09142c2d669144d30b59a41133c2d669a44cb0b59ab9131c2d66cd44bb0b59c95115c2d665a44370b59a6110cc2d665b441f0b59e21106c2d67c044070b59b590ffc2d679243ef0b59ebd0f9c2d66d943d30b59d690f3c2d673a43b70b59e450ecc2d676143ab0b59d190e9c2d66d5439f0b59d750e5c2d66bb438f0b59eb90d9c2d66c6435f0b59c310d0c2d6777433b0b59bed0ccc2d6) (ReplayFast.packedGroup 6 0xe740a3019800a03c80a215580c21918dce17840c31558dc210385dd028c0c2028412b07084e1030c00a03c81da37081d21388cce03040a300280f20198646373866e0198646002817203c81da00084e211f80a22da858212b86fd03cc016003800a15085e1003c066002800e06b812a03c86221ac8b9a017868214983a221a88aa08a8639075c12a07c40f306b812a003806603c81f2019870601b8b9a04a800a1a083a210383969178d3e0ae40f306b812a003806600281fe19181d6017868217883a210e840e143852621a81de03c86ca0ec8b9a027a4323d7a83903cc05e077826203c805e2e6822b1f48665075c1ae01981fe1918b9e04a81d6070850a13486c212e812e02082b622d82c234941d705881d507fc1ae22a812a14941af00380660028002138848a12b86fe0ca81ae33180c214386820e8874e00084ae2e38c6a0c28552028809e2da8bde90c847e3f286fa3ec90aa1fa8e124588e3e0c441af00084ae0028066138832a1bf86460d08dee21c81ae3f885e2028850e0cf400f14c85b600380c200381fe0028d3e37b847107fc066160800e0008b8a1648532002864611f88fe1f68d763ac876e18a854e178400f019853204a800e07cc66e191400f070800e0ea41df0e38752174833e0e741d32e7846104ac0660028de63768645019c00a04a801617888a2074854601981d707081a61b041d3316812a00dc8a200d84e207084ed04acc5a0228d4631d803613880c3069849902ac00221781da13b8d8e11f407f2a48a862a88d2500dc8b2121400b00d801619b8009003c8aa3758525002c0d6075800e04a81d202a8cf201f80c2015803619089662d9800901fc03601f80d5075c00e04a81d202a8cf200d81de01f88a2240822a06a81d5074c51e06f881104ac00e146847631681dd02ac00e000812a09080d606f84760f482f2003864221a803601f80aa14b86360f0823104ac00e021803604d89029ec886a2b6828207c850e0ab8cd61f080aa30d8baa04a8c3e3d0826a06f823102ac1de13e400f23681be0b180aa074800e0e88ce203541d324387ca0b180aa08e85220748bf600d89021b688da000881a01580ea07f801615e887e0a18d1a1e841ff2fd80167eb400f24387ca0b180aa08e852207488da0f3805e00d890207f8fba3e68386107a82603a80561fe800d08ec1360b380d615a8295003c0020f38b8e01786da1f2890e14881fe3ee8fbe3e68fde1da800e21a8d2e08e400f00083ce2e3805e22282660f6800e07b423b094a49507fc0029e083cd074c0020b180aa2fc863600d89020f38b8e236805e03084160ee874a99f90e502ac0360b18902096805603088da0f480aa04d87ca24381d20b380d615c8295074c05603a852202783ce01782c6000a7863eb8fba8208f9a07fa82607b887e10781d22e88e2608e86362f7a4560dc850e185911d096c8da0f4809e02a80020f3805e0b181361ef825a0ad8082148a7863ef8f868f0425b00d896a2598919093ca8218042430d984a60b641df191801606f845610c81de22988aa223800223684a60b686ce07cc1360aa8505077c526075c00223684a69ec82d9072c96a01541731438cc6178817234b8de6373868e09e861211c805614d8136257819a096417325a868e0154123011801604884e6170800217881f21578289048c01601184e6178850e158824201f80020188d7618885ca2da86b1011c046035824200083c2039c84e18d8d9218740c30d980c20ff4047113801d00bc04a00b808201481de255858601192be9d9888605c86b603981a61dca2cd039c172039404703582c682881d22218046048817316e86c5048c47a03981a66c49b1e6be86ae01b812205c40e76a780e623d40470b1834e07585aa22a81a60709c0d00bc02e04d812e052a16e40481d603581a606f804611e41b739486be7b940cf0338d9635e8635033c0ce0ed41af06b8339033cd7e18e40670e981b60ae4037072853d007c01600780360568682033836607083b622886da246a0ae0158c5e1f683fd00dc01e2dc82b201980023d080366128152052811a0b8824e1c782764dd86a21a781be0a3411b044811a52040373d0801e2dc82b201980020be811232c85be054814a00d871e09d831d00dc2ee0be80350c7d3761a742b30c7831a2d583ca46982fa489429f4b88caa4c242771798102354424f65295b9046ccaa52640374ee8caa653401f2dca16e02d824e09d801e1a985f5007c11a01c801e00da2e682b829e85b80b60938a9a09d84e60d7839a1a982b10d7c3fe06c835d0e6c3ea0f183d10acc3ee0ac83be0e742772dc8276046433782b8cfe8b6428b35d862206985fd07cc406069835d019c1f20f5806603540c31f686d9019c3d64af806685b811a02d824e03082772088826007807200d8a2e8b9424f007807200d8885030c0c21a18765019c67207ca20a01992be21d8336146828a09381b626b83b5093c0c20f3851e0a283fe0f481b60f7824e0ed41f3)) (q (ReplayFast.packedGroup 6 0xa5cd22226428f2a283510a2c4361b0404f0a9804d032c24603242870bd8611038c0e21374283328883909fc62e0ec427b0f897f1093ca6e093407f29e807d028cc0a02841c7071800905bcada05b427733d82c5058c62613440270228161006c026006426b1ef8981099c7be1e142631ef8789015c82a015425b20b8055095c94e0154243202805508ec80e015422b1fc8055086c77a0154217201805507fca4a01541f31eb8055062c18a6e441ef35c8f51079c97201541e32598055077c83600041d77b78d6235f8d927b541d32d380020ff84a60cb41b716ca12d03ecc4e27d80fa016974623b805606d85ae128821613441b72a58a926839a161f38be9018c83201581b607480626c841d31f387de6c741b720c81b601541c31f387da0dd41b779c9b261f49e6106cc8661e587ce22e93da73b418b7d687da7cf40e70398009058c8a2825410f7dc9ba61f69f49037de027d484b210640c300280c216880de1f484b277e407b1b98009017c7fe2054033256805500acf521e387c606d4023957a47d004c1be0699c21003cb622d682c6003842e004802231fa49207d899a320802a01780322a98ace052807a8b98606013407b01e8b622d682c6003842e0048c7e92481f62668c8200a805e00c81522cd8606078407b2d28b622d682c60038a4e10b80120088c7e92481f62668c8200a805e2ac80322a98ace58a859a3d49c5606c9e7d00ccafa2bd872d004c00e2d88b4a2d682c62ac8a4e2ce810e0b082ce01e801226680322bea05d004c16201e8b622d28b5a0b1800e2ac81520528a4e320842e05f8256111897e00441630b18c8231f85ea043407b2d6805e00a810e8f18b622d282c60038ab20b081522938c7e320842e1fb8b3648f899a01e962a16688ae685410f0038b622d28b5a0b18ab22938c8210b810e2b3816258a859a0dd866a06f9c0d058cb4a2d88b5a0b1800e293810e2ce8ab2017802a062816288a8b72878872d062cb4a2d88b5a0b1800e2938ace2ac818e111897e15f8011058c10e2b3a2e500cc032266a42e2bca05d043c00e0528b622d28b5a0b18ab22938c8210b82d20a982a20588f5204341630038b622d28b5a0b18ab200fcafe19c8842218402301ca492247400f0b1842e2d880220038072924805200586f5003c05e10b800d008c2c631f8c822ce8b4a1a4881e2cd8b6200c803e00887760ad405f0ab870e017802e2b38465017c70e0b18b4a2d88b5a29381c2017410f05481f605fa49225f84466e4897e11180c706f9e7d017cb4a2d88b5a2ce822600a9f8e136402f0b18c7e3208b4a2ce86922078aa500ac71a043801600a8ada0568d0a0c5402b0b1801610b8b62149814a054802a017858e0e2837a19381f624781e6013802d017cb6200582c6149815210b805e9249746905891e81687162b3a821017c0160b18526054810e2d8871a31f8c8210b871605881f61928256031801263e84462948335004c2c631f8c8210b837606f9a1a6859e7a76e9cf275b8b3601783ae46b84ea3ad9c7e0048f9207b416300c899a0a9a42e2bc8da288d88ea2cd923e3d3849e015873a5d4a13279f9b921d082ea11a400f110800d043c2c60438ba6377886d043c2c622a8b621c68c7e320842e19ba3ae052815200a81622cd8716043858e062891e0798aa618c81d22b38c460d1a78d074e3ae90b88e22d8866e00a815231f8c822cd81e619481f6074860a296a16d062c18a25f897a3d0a181074e3ae2d8866e00a81d631f8c822cd815207d891e079923e2a9852a18c8ace1868f4e0da410f2d882c619b8152052a3ae22a8c8210b837a074810d058cb620b1866e00a815205288aa1c6861631f8c8210b89f6266898e07d817e828838a92480d205881de1b185be19641df2a58a72670999e68b9a0e35a8b9a18341d72d28fcd074cb621c68c7e320838a095891e2668aa6070cace3d38115043c02a054858e58a838a1938672079802f043802d06bc79a17e8d1e3579add05cc7da1f4841637a866103cc85a12f80f1048cf4e06e40f321684b674d40e730784b257f9f35037db961f49f41030c7de1f39b7212c9b01028c8320158d4e1f787ce6aa408f0398001019cb0a7a0406379787da79c400b005891a028800a01992ca19181222ef8cfa023886a259805601881c206b8672990408f01980a233e8016021834e05c807b19c8219018c06600280a24b2808e1a083f600585e214380f200080c204880622ef807a0e886d603787da6268e9a1d6412382a80a101ec0f201e800a02880664b286461a083f6048827d070c0f2000807a00280a201992ca1a083f60e8808e1c186220a384060f984ca2e2835635d8e9a81ea79e30a41af03c800201e800a02880664b286820fd83a20238706188828e0e584060f984c61d38b8a0d58c6a35d830e3a6897505cc00a01980a24b2864601e808635182b604e962a2b3831a34b891e0b440f3002806602892ca075407b002806602892ca01e8645030c3ee1d48b6a) (ReplayFast.packedGroup 6 0x23831a0a483f6309842622888a622a80d604082ae03282d22ff810e9288f4e3b49691043c00a21a802232ba63e2379f4a2739da5040c00a08480f71bb8021035c10205740cb01e870a008808e0ab8aee0a496923b481e200588aa2288c261a084260448cae3d0810d023c8aa023807a005811211c8f421c3821202c872200840b332b8931023c54201e402300886728b3407b01e808700585e101ec08e01e8086023c13e04d808d01ec48e26480b2002819207188a203d859603280d61bc807a04482120ab811a12c99d25a48ed202f89523599276771411b02c81c6228800a03d859603581120649a2a5a48ed202f895235992767a440f722885b212884be04480d677f40cb22880b20718192002859603580ca03d8aee19c81e25a480ea0ab87a503dcf5222f40d707287da22f8dea07440cb228859602c81c604480ca19c81e225480ea1f693fa1b89485032c5f222f40bf3d388bd02ccada05388aa02380b22a5819223482d102cc8aa053808e31380ca0c380b207281e23d440b305588aa19d814e02380d202c80f614440b305588aa19d80d202c80ba03280be035814e161808e313830e2288ada195842a04682d20ab814208487321c98e82326a2ce0a389ca1f586ee2c187368b8411b053808e234814e0238bfe0b088aa0c3888e2b687568b3a2d20598b060448f1216c8cae08784127a440d7095a7be034c1261e040bf055840288e80ae02f82020c740cb053808e31388aa2d781d203288e688e40cb22a814e2d786760558586032816607889520448c1616c955206840cb0538b5e22a88be37190ed02fcada200a689027c0020f484a60cc40932819691023c29604f401311b8011011c84a1e0402719a8315006ca3e3828111004c336044400f004801a08e824207e80460038026052808e19d82c6022859e06a8885023c04617180c6009814a07e88860368102024879d009c00e011801a090823a0048026023855e43d408f155856d009c012006824208e808e07e83a20fc80c62bb822a085802618f86a1009c012006823a090808e43d8046156822a27f899a26380d20098b4607d408f0e880c600381fa00681e60448aee090822a08e8216004808e22480ca06b408f1538045003c01a03181e22ec8046004a0a213784f68e7800e097404700682160318ace84f81e60118f4200680c600c82162b3a13e03681e202482a205281fa2bb822a0d281cd011c0be011801a08580c62b3a13e05281fa00c81e60788aee004808e047819e0278111023c19e0448146023809f8b3809e0b8a71204680e671a40bf00682160318ace84f814a07981e22bb822a00480be29a84f605f898e593820a05a80d60a88725035c2462868e823d0409f55395ae4a495b1011c01a08580c62b3814a07e803207981e22bb823a004804602f84f602740bf0ab964e828409f2ec821229a817e263a05e0a8819e03586ea8b3404700682160318ace84f814a079811200c81e22bb824208a823a004809e05182c6011808e224873e075863e54687260a88495023c27235980be0ab8f1648f8025011c046023409f07e834a02741ff1ba892d027c01a03181e6085814a07e811200c81e2090822a08e801207f86ba047809e0be8459027c19e16f82fa0bb93aa4e4a326345907e7179ab66f48ff209e809e14e411f2b3811e84f41ff2b3a13e2bb80da0a880923d081cf3c68f229af8b6207341fb19c80c506ac566113417f82882c5032c2521a840c70058f52045401b005801900fca9e0a9817d006c01a0568881006c03e2ec889e07e8266291801900fc03e2ee808a0ae403f00f808a056826100fc15a291a04602480c60328392081804a052875e00f40cb37da39d031c01600488a2022826229181fa2eea0468e782c219d814a255820626390ae2b3867204483921d780ca09b808e06a80c69b083421a981d506ac65602d8a5e1128e821a640cb228808a2c08261031c1128b382be169833e03a88f5025c32e0b58d9a362861d004c0160258f5202580c604484e6140815a24480ca8ca8011032c346232401302580c60448502056801206a80ca0d1a4027d841ab3648d967d69c6690081aa6e740130258112139815a0d19e7e90080126cc40cb71b81aa6e940970568bc202581fa0bc8bc281f8096056a20e07e84e603181fe0c6822a8e78f4205a80ca3c8a005011c0464e180d5031cbc2025815a07e82428f682f204484e63d4834603180050d1c93a25297c90d0c73e308941d0cfc7726ca433b00584d5089c22608443373d48a3d0cbc2d61068d8618e432b2518259062c18a250431f1e082550c5dc4e7118d7671240cf033800101dc0761e040e75218d164fe40c303080e6037418b25181890c4d7e61bc97910c3c91237f81110c2c71208442f73428f4d03bc0ee3d342f32b3846e2c342eb1ee8e0204442135dd82fa08442db11b81e22c342ab21482a9084d41a08486725df42cf11080090aec15a07e42b311ba2550aac58a23b40ab02a81dd))) (q (q (ReplayFast.packedGroup 6 0x108800a00b86c62518006005804e03788b222d818a0748722008404f0048682006842200b86c62518006005854619a9c45006c6c62518006005801a69c841a69d817a74e84c27d69f5203b80e222d80ca050401b00b86c6251801601484ee22d84fe0748722006802300b80221bb8029006c01600b804e07080121b1894601484ee051801a1a0840a14383a20ea83b201b97363eba08290a86c1006c07200640530048682005802e01381c210286c630489460e8854615280520ea83b21b0893618e4053004802e0c88682005804e070840a1b18c0e251850e0e880722b680d6034802202686ee01e805601b97363eba0820db99ca76899c6014827d015c01200b86c60c880d6005802232b8ada74f99ae66c9d42014c0e21a281d1013c6c6251801200b854200584ee22c9d3277d84aa1b2402f0218011006c0ae03440131b185b200689460058012017813600182ea05a8c06007810279d401b006801205d8016001801207785b2006805e0a089227a6807e1628311006c012005800604a82e9004c5b2001801604988b2225806200b80ca8af801a02e85160138056004802a080404f00585b200188b2018801a02d80ae00ba2be143811625181b673c9e5e70391c275b806e90a8f5e5cd401b00585b200188b2018807200b81360458146014899a00689461e0883e038804d006c02e321a2be03288b20498006005801a015801200a8c020aa808d006c006005899a00b80ca32188b60498a0216280e2050808e074801900bc01616c800622c806201c88b6051812600b886e06c881e23388661e585ee01f81f216282023c5813201a8f5901fc006005820a07b402f00585b200188b2018807222588b60488146049817205f8bb609380fa215809607282a203d400705680061a0843e078802d001c0061b1802e056801646685b2005823279f894a8d6400701f86c6024815a2b6869600189460b6400708385b200588667038c4e069800501fc6c602c8092056820e05180a601f40b32bb8af600f40a700589e227d82ca05897460ca407f02486c62e7815a01f81460578ada00b8016044816e0a982a20298e5e1ed85cd029c19602b80f6002409305686c600b8016053874605a81a2033402f1b1815a0248946248801600b820e02980b2033812b15d8c0502cc01602c8c02046c2aa0c440b3005890a0c440a700b894624880161a081da10f890a0c4800900bc02e1d18682109843e04a402f2518922252801622d80a6242802e1a0843e0b6800a64f86f262b402f2e7814604980b2046889622d88b2251801601e8156089802e279824e06e8c4e27d8259024c01605685b20249a1a68581d6219805e0c68baa048812607241d705681d6083cb9e06a41d70568016024847619840930058682109809208384fd024c016075868210f83761098092151811a0698289083c1d6005802a03b420b11b8055005c016056420335c87e5004cd7200441e735c839103ecd7203e41e31aa82cd075cd7217841d335c82f503bcd7203b407f35c807d072c70208441bb175821106bc92a08441ab35c84f1068c6aa110419f35c8209064c6aa19f417f35c8a2105ccd722e5416b1aa8491059cd72149415f35c8461051cd721b74143083821104fc6aa9e9412735c8d35048cd7234a411f35c8d09046cd72339411735c84d5044cd72337410f35c912d03fcd7298840f335ca629032c6aa0d640bf1aa90fd02cc8fa084409f35c8d65024c482084408f35c8d5901ec2ae084406735c8f4100fcd723d3403b1aa872900ac70e084401f1c28211005c06600e802a055814e02388aa19d807a00582a216787161c8879228788be43a8f4e03281c9005c02a110806600e8156053808e22a8676229807a024849231587ca24381ba141801e247803e03f801609a409322a802a11080020198156023867601e850e04f847607482764048cee23580222de83a2027875632b89b2044809a03481c9019c02a0b3403b00a82ce19c81e2055814e02388aa19d878202b858600a88aa059811208480b2008402b055808e22a807a0ab802a0198c4e02f8aee05981e225486721e08092044870a19c8aee00e80f1024c8a6023807a27e80921fd86d292440f303c804500ec11216c8b0600e40f3064857622440bf01e870e0ab80be22a808e03c96923d184cd03cc8aa0238f460a6409327e809102fc02a055808e22a867601e8ed21b480be22f81ca371a49203440cb10080ae0138781019c08e22a888e229813e1f2890e1b3402b0ab88aa228808e002802a23687ca24380f25a48ed201980ca0598f4204540cb06e8172048406702381ca078812100ac07a1c2847600a403b0409e9900ac06602388aa19d88a601e901200a83fa032402b0ab82d2053901200e837a0df89560498029019c8aa228808e05981e2019811100ac01600a40cb229808e22a88a201e850e005811201981e2032406716c8066040ccae00840cb0ab82d22ff81123d4810d023c07a14380161a08112) (ReplayFast.packedGroup 5 0x7a8672039802e3af803200a983262d838262a4033002806e5c79f565c4402f62e802a5c84023036872202086722918089003cace032802204282b1000c00207e941d000cefe00d807200d8032000801e3bf8ace03282a227c8b0600382dd000c03600c824a00e802e009818e03a9ffa27c818e7fe823e2858a1227f823600980da0208ace2be80460008d5207d8e5a04d80de15781c5000c3260c8836203f9b3e00086ae6c3402f5e4802e5e9403b00c8efe00ea1d2008800f0028efe00d8ace032803204b800e02a80da092a2568e7846e04280ea06180766ea9b7e01e87625c440370bf979900ccefe08b8022031800a2b382e28e7a13e57095b602c846d00bc0ae002402700c82f1002c02600f802600b8306002402f00986720be8035009c0260be8065009c102009806a015805e00b80ba018845e045c0228e740bb03681ea01987e284480ba422877e0c24027040867200941030c1806500bc0660bb802d01cc022895404701c8045022e86e060400f003808a04040b701f807a025a12602d411307f86c5001c006073410f8a386c5042c6c600181e5040c0060ad40e703986c503fc0060a786c503ec0069af40f70b586c503cc6c6001819d03bc2e61b140e30018861037c00612140d727686c5034c00626e40cf36786c5032c11e1b140c317686c502ec0065f540b745d86c502cc9c61b140af41686c502ac10e1b140a700180fe1b140a300180f21b1409f4a486c5026e5561b1409767886c5024e5061b1408f8bd86c5021c09e1b1407f16f86c501ecd121b1406f32a86c501ac00652d4067001978d018c0065f1405f00194bd015c006472405324e86c5013cc161b1403f00198a100dc006530402f00193a500acd161b1402700197c9008c0661b1401b00186c60598221005c2061d740130a88afa46f8b35002d92a001c15a004802e1b1800a24580060518682006810a035a2e5001c0121a0801a108800a00b86c60018016245802213b854a1a58301008c00a00489160058682006842200b86c600180aa248894a8d6802211c802a00f4023004800a00b80161518119006c00a004802e1b180060058942086801a008854a06a891607b83020a18a623609f71008c01a00280160018036250401b005800a0018c5a250400b004802e1b186820018016251801a108800a151854a0ce8025002c0121a0801a1088006005800a31680c1002c01600b80121a0801a108866a00288b215680a1002c0121a0801a)) (q (ReplayFast.packedGroup 4 0x318002002800e014807e0a88afa0068ace0528152001830a1ba811203080a230280f208c80f61478a1e3c6a05a49980f9001c00a000801a054814a03686720be806e00480b60088006009801e46a80165004027002800200480222b380ca0068152052807e0a886ea04480a6028819203c851e4998a1d008c00a00080b601f806e03386720be8ac24ff8716007944a1ba88c5004c00a000801a054814a19c82fa2b0806e00494da211809e0439412418801e45f8091004c67247a80da001801653b400f000800a0be805201f801a01b8d020259122449a076417a022024830a03186722b3801e05280ca0548086239a1fe06b8f0647a4007036800a07a80ee0094003031800a00180022bf867200380d263c949e03681ea009804e03a808e04598cd003c00e19c8006036871e07a8026004804a1174013002801263b98c601b80ed004c00a004949a02c9489004c00a03a809a60d867a39a80d5001c006031800f2bf80e1001c0c62b38aee0a880da020800e008a2563c6802a7fe801227f8a1204e800500ac0c600380228958f263c887220c2871e2bb804288e812e117819a442813e00a9a3e660865e06f86ae68b80be016402b031800e03687220c2871e) (ReplayFast.packedGroup 1 0x80060418672956400700089be00080c619c8842)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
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
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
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
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3066:=zu 59 0 [57,51,43] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  intro h8 h16 h26 h64 h70 h78 h90 h95 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30269 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1019,(zp true [11,22,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1873,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z181,(zb 53 2 (by decide)),Z181,Z181⟩,⟨(R u70 Z1140 70),(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2050,(zp true [35,37,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2787,(zp false [17,23,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1301 u90 90),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,27] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2889,(zp false [20,39,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1610 95),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R Z2456 u64 64),(zp false [3,20,33] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1035,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1035,Z1035⟩,⟨Z1890,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨Z2664,(zp false [6,33,39] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u95 Z1176 95),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨(R u8 Z2067 8),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2820,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u95 Z1393 95),(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨bk43.2.2.1.1.1,(zp false [29,39] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z2971 u26 26),(zp false [23,29,33] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z921,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z921,Z921⟩,⟨(R u16 Z1639 16),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(zp false [33,51,53] [] 0 0 (by decide)),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1083,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1083,Z1083⟩,⟨(R Z1967 u6 6),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z343,(zb 61 4 (by decide)),Z343,Z343⟩,⟨(R u95 Z1192 95),(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R Z2100 u72 72),(zp false [3,54] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2846,(zp false [18,29,33] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1431,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1431,Z1431⟩,⟨bk109.2.1.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z970,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z970,Z970⟩,⟨Z1774,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3351,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1113,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z2006,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨Z2756,(zp false [17,20,23] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1223,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1223,Z1223⟩,⟨Z2203,(zp false [18,23] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2873,(zp false [20,23,53] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [28,55] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1503 95),(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [27,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z997,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z997,Z997⟩,⟨Z1840,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),Z1840,Z1840⟩,⟨bk113.1.2.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 27 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1023,(zp true [11,22,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1877,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1877,Z1877⟩,⟨Z2640,(zp false [6,23,51] [] 0 0 (by decide)),Z2640,Z2640⟩⟩,⟨⟨(R Z189 u72 72),(zb 54 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1149,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z2055,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2055,Z2055⟩,⟨Z2796,(zp false [17,27,53] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z500,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z500,Z500⟩,⟨Z1306,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2893,(zp false [20,53,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u95 Z1614 95),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R Z2484 u80 80),(zp false [3,23,24] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3238,(zp false [29,51,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1040,(zp true [11,26,47] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2676 u124 124),(zp false [6,39,57] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 59 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1180,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨Z2077,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2077,Z2077⟩,⟨Z2830,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨Z568,(zp true [22,47] [32] 0 1 (by decide)),Z568,Z568⟩,⟨(R u95 Z1398 95),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk107.2.1.2.2.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [23,29,54] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z932,(zp true [41,47] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(zp false [39,51,53] [] 0 0 (by decide)),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1093,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨(R u70 Z1976 70),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 62 2 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1201,(zp true [14,26,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2853,(zp false [18,29,54] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1437 u26 26),(zp true [19,38,55] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3061,(zp false [23,53,54] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨Z984,(zp true [11,14,22] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1781,(R (R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 1 (by decide)),Z139,Z139⟩,⟨(R u70 Z1127 70),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2021,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z2021,Z2021⟩,⟨Z2763,(zp false [17,20,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z406,(zp true [11,41] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1240,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1240,Z1240⟩,⟨bk43.2.1.1.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2877,(zp false [20,27,29] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [31,35] [16] 0 0 (by decide)) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1507 95),(zp true [21,28,62] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [27,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1001,(zp true [11,19,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1850,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1850,Z1850⟩,⟨bk49.2.1.2.1.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1027,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1027,Z1027⟩,⟨Z1882,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1882,Z1882⟩,⟨Z2648,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 55 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1155,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨(R u8 Z2059 8),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2807,(zp false [17,29,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,31] [16] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1369,(zp true [19,22,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,55] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 Z1618 95),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u95 Z3244 95),(zp false [29,53,54] [] 0 0 (by decide)),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1063,(zp true [11,28,35] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2680 u124 124),(zp false [6,51,57] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,(zb 59 4 (by decide)),Z300,Z300⟩,⟨Z1184,(R (R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1184,Z1184⟩,⟨Z2083,(zp false [3,23] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2836,(zp false [18,20,29] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z579,(zp true [22,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1410,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2999,(zp false [23,33,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z941,(zp true [41,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1742,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3324,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1097,(zp true [11,35,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u70 Z1982 70),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2734,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u72 72),(zp true [11,14] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1210,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1210,Z1210⟩,⟨Z2170,(zp false [17,23] [46] 0 1 (by decide)),Z2170,Z2170⟩,⟨(R Z2865 u64 64),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1464 u96 96) u124 124),(zp true [19,55,62] [] 0 0 (by decide)),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨bk109.2.1.2.1.1,(zp false [3,6,27] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3074 u64 64),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z989,(zp true [11,14,35] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk43.1.1.2.2.2.2,(R (R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90) u96 96) u124 124),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(zb 51 0 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1132,(zp true [11,41,55] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z2029,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u124 124),Z2029,Z2029⟩,⟨Z2776,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1251 u72 72) u96 96),(zp true [14,38,41] [] 0 0 (by decide)),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2881,(zp false [20,29,51] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1519,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1519,Z1519⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3163,(zp false [27,53,57] [] 0 0 (by decide)),Z3163,Z3163⟩⟩,⟨⟨Z1005,(zp true [11,21,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1858,(R (R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,18,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1031,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1031,Z1031⟩,⟨Z1886,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨Z2652,(zp false [6,29,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 9 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1164,(zp true [14,19,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2063,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2813,(zp false [17,33,39] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,31] [32] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u95 Z1387 95),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2949,(zp false [23,27,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z905 u26 26),(zp true [35,62] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R u95 Z1622 95) u96 96),(zp true [22,38,47] [] 0 0 (by decide)),(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨(R u49 Z2505 49),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u95 Z3255 95),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 38 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1068,(zp true [11,28,55] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1955,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 61 1 (by decide)),Z320,Z320⟩,⟨(R u95 Z1188 95),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2092,(zp false [3,39] [40] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2840,(zp false [18,23,51] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z594,(R (R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90) u96 96),Z594,Z594⟩,⟨Z1420,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1420,Z1420⟩,⟨bk109.1.2.2.2.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z960,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z960,Z960⟩,⟨Z1756,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(zp false [3,33,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1104,(zp true [11,35,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u70 Z1988 70),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,(zp false [17,18,27] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1217 8),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2178,(zp false [17,39] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2869,(zp false [20,23,29] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u95 Z1493 95),(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk45.2.2.1.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3078 u64 64),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z993,(zp true [11,14,55] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 51 4 (by decide)),Z165,Z165⟩,⟨Z1136,(zp true [11,47,55] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z2046,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),Z2046,Z2046⟩,⟨Z2783,(zp false [17,23,39] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z481 u14 14),(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1267,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1267,Z1267⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2885,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1534,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1534,Z1534⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3181 u64 64),(zp false [29,33,53] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1009,(zp true [11,22,26] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1864,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z1864,Z1864⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 24 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1020,(zp true [11,22,47] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1874,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1874,Z1874⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z182,(zb 53 4 (by decide)),Z182,Z182⟩,⟨(R u70 Z1141 70),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2052,(zp true [35,38,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2790,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,29] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2890,(zp false [20,39,53] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u95 Z1611 95),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨Z2478,(zp false [3,20,39] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨(R (R Z3235 u31 31) u64 64),(zp false [29,39,53] [] 0 0 (by decide)),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1036,(zp true [11,26,35] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨bk45.1.1.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2670,(zp false [6,39,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1177,(zp true [14,21,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u8 Z2068 8),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,(zp false [17,51,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,47] [16] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1394,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1394,Z1394⟩,⟨bk107.2.1.2.1.2.2,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z2972 u26 26),(zp false [23,29,39] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z922,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z922,Z922⟩,⟨(R u16 Z1642 16),(zp true [22,47,55] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(zp false [33,51,57] [] 0 0 (by decide)),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1089,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1089,Z1089⟩,⟨(R Z1969 u6 6),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z344,(zb 62 0 (by decide)),Z344,Z344⟩,⟨Z1193,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1193,Z1193⟩,⟨(R Z2101 u72 72),(zp false [6,20] [40] 1 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2847,(zp false [18,29,39] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1432,(zp true [19,37,38] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.2.1.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z971,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z971,Z971⟩,⟨Z1778,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1778,Z1778⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3357,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1119 u6 6),(zp true [11,37,62] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2017,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z2017,Z2017⟩,⟨Z2757,(zp false [17,20,27] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z372 8),(zp true [11,35] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1228,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1228,Z1228⟩,⟨Z2204,(zp false [18,39] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2874,(zp false [20,23,54] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1504 95),(zp true [21,26,28] [] 0 0 (by decide)),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk109.2.2.1.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [27,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z998,(zp true [11,19,26] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1841,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),Z1841,Z1841⟩,⟨Z2574,(zp false [6,17,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 27 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1024,Z1024⟩,⟨Z1879,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1879,Z1879⟩,⟨Z2645,(zp false [6,23,53] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R Z190 u72 72),(zb 54 2 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1151,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨(R u8 Z2056 8),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2797,(zp false [17,29,33] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,(zp true [19,22,35] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk49.2.2.2.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u95 Z1615 95),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R Z2485 u80 80),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3239,(zp false [29,51,54] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,(zb 35 3 (by decide)),Z35,Z35⟩,⟨Z1041,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1041,Z1041⟩,⟨bk109.1.1.2.2.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2677,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 59 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1181,(zp true [14,22,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2078,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2078,Z2078⟩,⟨Z2833,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z571 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u95 Z1399 95),(zp true [19,28,35] [] 0 0 (by decide)),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [23,29,57] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [41,55] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3318,(zp false [39,51,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1094,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1094,Z1094⟩,⟨(R u70 Z1979 70),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z348 u72 72),(zb 62 3 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1203,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2856,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u26 26) u90 90) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(zp true [19,38,62] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3066,(zp false [23,53,57] [] 0 0 (by decide)),Z3066,Z3066⟩⟩,⟨⟨Z985,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z985,Z985⟩,⟨Z1782,(R (R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 2 (by decide)),Z141,Z141⟩,⟨Z1128,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨Z2023,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u124 124),Z2023,Z2023⟩,⟨Z2764,(zp false [17,20,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R (R Z1248 u72 72) u96 96),(zp true [14,35,62] [] 0 0 (by decide)),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2878,(zp false [20,27,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z724,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1509,(zp true [21,35,37] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,17,33] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk109.2.2.1.2.2.1,(zp false [27,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1002,(zp true [11,19,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1851,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),Z1851,Z1851⟩,⟨bk49.2.1.2.1.1,(zp false [6,18,23] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1028,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1028,Z1028⟩,⟨Z1883,(zp true [26,28,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2649,(zp false [6,27,29] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 55 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1158,(zp true [14,19,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2060,(zp true [37,47,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2808,(zp false [17,29,54] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1374,(zp true [19,22,55] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,55] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R u95 Z1619 95) u96 96),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u95 Z3246 95),(zp false [29,53,57] [] 0 0 (by decide)),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1064,(zp true [11,28,37] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1939,(zp true [28,35,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2681,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z308 8),(m.conC 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u95 Z1185 95),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2086,(zp false [3,23] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2837,(zp false [18,23,27] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1413,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1413,Z1413⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [23,33,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z957,(zp true [47,55] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1748,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z1748,Z1748⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3326,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 42 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1099,(zp true [11,35,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u70 Z1984 70),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2742,(zp false [9,53,57] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [11,19] [16] 1 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1211 8),(zp true [14,28,62] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2175,(zp false [17,29] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,35] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),(zp false [3,6,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z990,(zp true [11,14,37] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u26 26) u90 90) u96 96) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 51 1 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u70 Z1133 70),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2032,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z2032,Z2032⟩,⟨Z2779,(zp false [17,23,27] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z455,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z455,Z455⟩,⟨(R (R Z1252 u72 72) u96 96),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2882,(zp false [20,29,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1521,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3176,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1006,(zp true [11,21,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1859,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨bk49.2.1.1.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1032,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1032,Z1032⟩,⟨Z1887,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨Z2653,(zp false [6,29,53] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 55 4 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1167,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨(R u8 Z2064 8),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,(zp false [17,33,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1388,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1388,Z1388⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2952,(zp false [23,27,54] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z906,(zp true [37,47] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R (R u95 Z1623 95) u96 96),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨bk113.1.1.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3258,(zp false [33,39,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1070,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1070,Z1070⟩,⟨Z1964,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1964,Z1964⟩,⟨bk49.2.1.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z340,(m.conC 7 (by decide)),Z340,Z340⟩,⟨(R u95 Z1189 95),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨(R Z2097 u72 72),(zp false [3,39] [40] 1 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,(zp false [18,27,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z599,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),Z599,Z599⟩,⟨Z1422,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1422,Z1422⟩,⟨bk109.1.2.2.2.1,(zp false [39,51] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z962,(zp true [47,62] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1768,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1768,Z1768⟩,⟨Z2522,(zp false [3,33,54] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3335,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1106,(zp true [11,37,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u70 Z1989 70),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2752,(zp false [17,18,29] [] 0 0 (by decide)),Z2752,Z2752⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1218 8),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2195,(zp false [17,53] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2870,(zp false [20,23,33] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,37] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u95 Z1494 95),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3105,(zp false [27,29,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z994,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z994,Z994⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 51 5 (by decide)),Z175,Z175⟩,⟨(R u70 Z1137 70),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2047,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z2047,Z2047⟩,⟨(R Z2784 u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1275 u26 26),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2886,(zp false [20,33,39] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u78 Z1553 78),(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3182 u64 64),(zp false [29,33,54] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1016,(zp true [11,22,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1866,(R (R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨bk113.2.1.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1021,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1021,Z1021⟩,⟨Z1875,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1875,Z1875⟩,⟨Z2628,(zp false [6,23,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z187,(zb 53 5 (by decide)),Z187,Z187⟩,⟨Z1143,(zp true [11,55,62] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨(R u8 Z2053 8),(zp true [35,41,47] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2791,(zp false [17,27,29] [] 0 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,55] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1304 u90 90),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2891,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1612 95),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨Z2482,(zp false [3,20,51] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨(R (R Z3236 u31 31) u64 64),(zp false [29,39,54] [] 0 0 (by decide)),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1037,(zp true [11,26,38] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨bk45.1.1.2.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2673,(zp false [6,39,53] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(m.conC 2 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1178,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1178,Z1178⟩,⟨(R u8 Z2069 8),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2823,(zp false [17,53,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z565,(zp true [22,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1395,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1395,Z1395⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,53] [40] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [23,29,51] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(zp true [37,62] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R (R Z3314 u96 96) u126 126),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 41 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1090,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1090,Z1090⟩,⟨Z1970,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1970,Z1970⟩,⟨bk113.2.2.2.1.1,(zp false [9,23,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z345,(m.conC 6 (by decide)),Z345,Z345⟩,⟨(R u95 Z1194 95),(zp true [14,26,35] [] 0 0 (by decide)),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2850,(zp false [18,29,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1433,(zp true [19,37,47] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.2.1.1.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3047 u124 124),(zp false [23,51,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z979,(zp true [11,14,19] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1779,(R (R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 10 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1122,(zp true [11,38,41] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z2018,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z2018,Z2018⟩,⟨Z2759,(zp false [17,20,29] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [11,37] [16] 1 0 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1231,(zp true [14,35,41] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨Z2206,(zp false [18,39] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2875,(zp false [20,23,57] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1505 95),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z999,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z999,Z999⟩,⟨Z1843,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),Z1843,Z1843⟩,⟨Z2575,(zp false [6,17,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1025,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1025,Z1025⟩,⟨Z1880,(R (R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u26 26) u90 90) u124 124) u126 126),Z1880,Z1880⟩,⟨Z2646,(zp false [6,23,54] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R Z192 u72 72),(m.conC 3 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1152,(zp true [14,19,22] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2057,(zp true [37,38,47] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2802,(zp false [17,29,39] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨(R Z509 u90 90),(zp true [14,62] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,(zp true [19,22,37] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u107 Z2241 107),(zp false [23,39] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u95 Z1616 95),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u95 Z3241 95),(zp false [29,51,57] [] 0 0 (by decide)),(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1044,(zp true [11,26,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2678 u124 124),(zp false [6,51,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u95 Z1182 95),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2080,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),Z2080,Z2080⟩,⟨Z2834,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1403 95),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3320,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,(zb 42 0 (by decide)),Z88,Z88⟩,⟨Z1095,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1095,Z1095⟩,⟨Z1980,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1980,Z1980⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 62 4 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1204 8),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(zp false [18,39,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u26 26) u90 90) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(zp true [19,41,47] [] 0 0 (by decide)),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3067,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3067,Z3067⟩⟩,⟨⟨Z986,(zp true [11,14,28] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1784,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1784,Z1784⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(zb 48 4 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u70 Z1129 70),(zp true [11,38,62] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2025,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z2025,Z2025⟩,⟨Z2770,(zp false [17,20,54] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1249 u96 96),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2879,(zp false [20,29,33] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u95 Z764 95),(R (zp true [31,35] [32] 0 0 (by decide)) u96 96),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1510,(zp true [21,41,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk109.2.2.1.2.1,(zp false [27,51,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1003,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1003,Z1003⟩,⟨Z1853,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 31 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1029,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1029,Z1029⟩,⟨Z1884,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨Z2650,(zp false [6,27,51] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 55 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1160,(zp true [14,19,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2061,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨Z2809,(zp false [17,29,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [19,31] [32] 0 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1383 u31 31),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk43.2.1.2.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2946,(zp false [23,27,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z883,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z883,Z883⟩,⟨(R (R u95 Z1620 95) u96 96),(zp true [22,35,47] [] 0 0 (by decide)),(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3248,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1065,(zp true [11,28,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1943,(zp true [28,37,41] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1186,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1186,Z1186⟩,⟨Z2087,(zp false [3,29] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2838,(zp false [18,23,29] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z589,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),Z589,Z589⟩,⟨Z1418,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,33,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z958,(R (zp true [47,59] [32] 0 0 (by decide)) u124 124),Z958,Z958⟩,⟨Z1754,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3327,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 44 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1100,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨(R u70 Z1985 70),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2748,(zp false [17,18,20] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z359 8),(zp true [11,22] [16] 1 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2176,(zp false [17,29] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2867,(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [26,47] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1466,Z1466⟩,⟨Z2329,(zp false [3,6,33] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3076,(zp false [24,29,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z991,(zp true [11,14,38] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 51 2 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1134,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z2043,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z2043,Z2043⟩,⟨(R Z2781 u126 126),(zp false [17,23,29] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,(zp true [11,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R (R Z1253 u72 72) u96 96),(zp true [14,38,62] [] 0 0 (by decide)),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2883,(zp false [20,29,54] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1523,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1523,Z1523⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3179 u64 64),(zp false [29,33,39] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1007,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨Z1862,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1033,(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1033,Z1033⟩,⟨Z1888,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1888,Z1888⟩,⟨Z2654,(zp false [6,29,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 57 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1173 u31 31),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u8 Z2065 8),(zp true [38,47,55] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2817,(zp false [17,39,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u95 Z1391 95),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2958,(zp false [23,27,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z907 u26 26),(zp true [37,47] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1636,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1636,Z1636⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3298,(zp false [33,39,57] [] 0 0 (by decide)),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1076,(zp true [11,28,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R Z1965 u6 6),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z341,(zb 61 2 (by decide)),Z341,Z341⟩,⟨Z1190,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1190,Z1190⟩,⟨(R Z2098 u72 72),(zp false [3,39] [46] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2843,(zp false [18,27,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z605,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),Z605,Z605⟩,⟨Z1423,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk109.2.1.1.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [23,39,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z967,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z967,Z967⟩,⟨Z1769,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3337,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1108,(zp true [11,37,55] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1990,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1990,Z1990⟩,⟨Z2754,(zp false [17,18,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z363 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1220 8),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2201,(zp false [17,53] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2871,(zp false [20,23,39] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u95 Z1496 95),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk45.2.1.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [27,29,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z995,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z995,Z995⟩,⟨Z1833,(R (R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1833,Z1833⟩,⟨bk113.2.1.1.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 53 0 (by decide)),Z176,Z176⟩,⟨(R u70 Z1138 70),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2048,(zp true [35,37,38] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2785 u126 126),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2887,(zp false [20,33,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(zp true [22,26,41] [] 0 0 (by decide)),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3184 u64 64),(zp false [29,33,57] [] 0 0 (by decide)),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1017,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1017,Z1017⟩,⟨Z1869,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 27 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1022,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1022,Z1022⟩,⟨Z1876,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z1876,Z1876⟩,⟨Z2634,(zp false [6,23,39] [] 0 0 (by decide)),Z2634,Z2634⟩⟩,⟨⟨(R Z188 u72 72),(zb 54 0 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1148,Z1148⟩,⟨Z2054,(zp true [35,47,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2795,(zp false [17,27,51] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1305 u90 90),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2892,(zp false [20,51,53] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1613 95),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R Z2483 u80 80),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3237 u31 31),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1038,(zp true [11,26,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2675 u124 124),(zp false [6,39,54] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 59 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u95 Z1179 95),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2076,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨Z2827,(zp false [17,53,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z566 16),(zp true [22,47] [32] 0 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u95 Z1397 95),(zp true [19,26,47] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [23,29,53] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [41,47] [32] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R (R Z3315 u96 96) u124 124),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1091,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1091,Z1091⟩,⟨(R u70 Z1973 70),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z346,(zb 62 1 (by decide)),Z346,Z346⟩,⟨Z1197,(zp true [14,26,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2852,(zp false [18,29,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z615,(R (R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90) u124 124),Z615,Z615⟩,⟨(R Z1434 u26 26),(zp true [19,37,55] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3054,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3054,Z3054⟩⟩,⟨⟨Z983,(zp true [11,14,21] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1780,(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u70 Z1124 70),(zp true [11,38,47] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2020,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z2020,Z2020⟩,⟨Z2760,(zp false [17,20,39] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zp true [11,37] [32] 0 1 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1234,(zp true [14,35,55] [] 0 0 (by decide)),Z1234,Z1234⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2876,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,62] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1506 95),(zp true [21,26,62] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,17,27] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [27,33,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1000,(zp true [11,19,35] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1849,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1026,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1026,Z1026⟩,⟨Z1881,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1881,Z1881⟩,⟨Z2647,(zp false [6,23,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R Z193 u72 72),(zb 54 5 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1154,Z1154⟩,⟨(R u8 Z2058 8),(zp true [37,38,55] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2806,(zp false [17,29,51] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,26] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1368,(zp true [19,22,38] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨Z2242,(zp false [23,51] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u95 Z1617 95),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk49.1.1.1.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3242,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1062,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1062,Z1062⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2679 u124 124),(zp false [6,51,54] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 59 3 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u95 Z1183 95),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2081,(zp false [3,20] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2835,(zp false [18,20,23] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1404 95),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [23,33,39] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z936,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z936,Z936⟩,⟨Z1731,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3322,(zp false [39,53,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1096,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨Z1981,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1981,Z1981⟩,⟨Z2731,(zp false [9,29,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z350 u72 72),(zb 62 5 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1209 8),(zp true [14,28,37] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2155,(zp false [17,23] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2864 u64 64),(zp false [18,39,53] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(zp true [19,47,55] [] 0 0 (by decide)),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨bk109.1.2.1.1.2,(zp false [3,6,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3073 u64 64),(zp false [23,54,57] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z988,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z988,Z988⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 48 5 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u70 Z1131 70),(zp true [11,41,47] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2026,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2026,Z2026⟩,⟨Z2773,(zp false [17,20,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1250 u72 72),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u43 Z2225 43),(zp false [20,29] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,(zp false [20,29,39] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1517,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),Z1517,Z1517⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3153 u126 126),(zp false [27,53,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1004,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1004,Z1004⟩,⟨Z1856,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z1856,Z1856⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 11 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1030,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1030,Z1030⟩,⟨Z1885,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨Z2651,(zp false [6,29,39] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 55 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1161,(zp true [14,19,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u8 Z2062 8),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2810,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1385 u31 31),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90) u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk43.2.1.2.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2947,(zp false [23,27,51] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R u95 Z1621 95) u96 96),(zp true [22,37,47] [] 0 0 (by decide)),(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u95 Z3252 95),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1067,(zp true [11,28,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1949,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1949,Z1949⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z310 8),(zb 61 0 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1187,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1187,Z1187⟩,⟨Z2089,(zp false [3,29] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2839,(zp false [18,23,39] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z593,(R (R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90) u96 96),Z593,Z593⟩,⟨Z1419,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk109.1.2.2.2.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z959,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z959,Z959⟩,⟨Z1755,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1755,Z1755⟩,⟨bk113.1.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3328,(zp false [51,53,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1102,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨(R u70 Z1987 70),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,(zp false [17,18,23] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z360 8),(zp true [11,22] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2177,(zp false [17,39] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2868,(zp false [20,23,27] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1471,Z1471⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3077 u64 64),(zp false [24,29,53] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z992,(zp true [11,14,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 51 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u70 Z1135 70),(zp true [11,41,62] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2044,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124) u126 126),Z2044,Z2044⟩,⟨(R Z2782 u126 126),(zp false [17,23,33] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,21] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1266,(zp true [14,41,47] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk107.2.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2884,(zp false [20,29,57] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1528,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1528,Z1528⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3180 u64 64),(zp false [29,33,51] [] 0 0 (by decide)),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1008,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1008,Z1008⟩,⟨Z1863,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z1863,Z1863⟩,⟨bk113.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1034,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1034,Z1034⟩,⟨Z1889,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1889,Z1889⟩,⟨Z2661,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1175,(zp true [14,21,55] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z2066,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2819,(zp false [17,39,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u95 Z1392 95),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨bk43.2.1.1.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z2970 u26 26),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [37,55] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1637 16),(zp true [22,41,47] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R (R Z3311 u124 124) u126 126),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1082,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1082,Z1082⟩,⟨(R Z1966 u6 6),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z342,(zb 61 3 (by decide)),Z342,Z342⟩,⟨(R u95 Z1191 95),(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R Z2099 u72 72),(zp false [3,53] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2844,(zp false [18,27,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z611,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),Z611,Z611⟩,⟨Z1430,(zp true [19,35,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.1.2.2.1.2,(zp false [51,54] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z968,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z968,Z968⟩,⟨Z1772,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1772,Z1772⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3339,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1110,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z1996,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1996,Z1996⟩,⟨Z2755,(zp false [17,18,51] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [11,28] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1221 8),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2202,(zp false [18,20] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2872,(zp false [20,23,51] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1501,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1501,Z1501⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [27,29,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z996,(zp true [11,14,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1837,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 53 1 (by decide)),Z177,Z177⟩,⟨Z1139,(zp true [11,47,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z2049,(zp true [35,37,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2786 u126 126),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2888,(zp false [20,33,53] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u95 Z1609 95),(zp true [22,26,47] [] 0 0 (by decide)),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨Z2435,(zp false [3,20,29] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3211,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1018,(zp true [11,22,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1870,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z1870,Z1870⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,23,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
