import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s27046 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207165) (lf 3589) (lf 3589)) (node (lf 5263725831013024772) (lf 8881049655355408) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 48324768) (lf 28364587050) (lf 48324768) (lf 48324768)) (node (lf 28625445) (lf 8316178236731428) (lf 28625445) (lf 28625445))) (node (node (lf 22722974341) (lf 201607) (lf 22722974341) (lf 22722974341)) (node (lf 6486041818646664) (lf 8878302755313694) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 31863445189) (lf 11703821554696) (lf 31863445189) (lf 31863445189)) (node (lf 16805829165) (lf 16790399776810) (lf 16805829165) (lf 16805829165))) (node (node (lf 42279567) (lf 15419380383788) (lf 42279567) (lf 42279567)) (node (lf 12869165) (lf 14179318127660) (lf 12869165) (lf 12869165)) (node (lf 124627) (lf 11289068849166) (lf 124627) (lf 124627)) (lf 64342741)) (node (node (lf 29173822089) (lf 6414020422152208) (lf 29173822089) (lf 29173822089)) (node (lf 16255308313) (lf 8880642438765622) (lf 16255308313) (lf 16255308313)) (node (lf 108235) (lf 12254925841450) (lf 108235) (lf 108235)) (lf 51572174944))) (node (node (node (lf 99975) (lf 211277) (lf 99975) (lf 99975)) (node (lf 5299825684776764422) (lf 8878027072098328) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8036082504795268) (lf 14524550246442) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27577895) (lf 6907841538446374) (lf 27577895) (lf 27577895))) (node (node (lf 79499) (lf 17068640497680) (lf 79499) (lf 79499)) (node (lf 16103487915146) (lf 8880501778585630) (lf 16103487915146) (lf 16103487915146)) (node (lf 6020685853350202382) (lf 6485350165793800) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62770895) (lf 16378886649904) (lf 62770895) (lf 62770895))) (node (node (lf 28097979017) (lf 33874049070) (lf 28097979017) (lf 28097979017)) (node (lf 10774259140674578) (lf 8880228779724844) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 61017) (lf 7330463102296078) (lf 61017) (lf 61017)) (lf 16271069753)) (node (node (lf 82587) (lf 11564211523600) (lf 82587) (lf 82587)) (node (lf 48583321) (lf 8739905486232634) (lf 48583321) (lf 48583321)) (node (lf 66437853) (lf 16241729263666) (lf 66437853) (lf 66437853)) (lf 216337))) (node (node (node (lf 51712645) (lf 207763) (lf 51712645) (lf 51712645)) (node (lf 14105727527) (lf 8878989144779800) (lf 14105727527) (lf 14105727527)) (node (lf 14114132489) (lf 28366633010) (lf 14114132489) (lf 14114132489)) (node (lf 6489412817325690920) (lf 8597653483974694) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 88721) (lf 13423424854046) (lf 88721) (lf 88721)) (node (lf 46488235) (lf 12529507523624) (lf 46488235) (lf 46488235)) (node (lf 21274185) (lf 12662653087752) (lf 21274185) (lf 21274185)) (node (lf 28615217) (lf 8316592432643122) (lf 28615217) (lf 28615217))) (node (node (lf 78485) (lf 17067437518906) (lf 78485) (lf 78485)) (node (lf 64320165) (lf 15417615608878) (lf 64320165) (lf 64320165)) (node (lf 111193) (lf 11703824700436) (lf 111193) (lf 111193)) (lf 66451179)) (node (node (lf 11016497343630) (lf 13763241597968) (lf 11016497343630) (lf 11016497343630)) (node (lf 17205419664538) (lf 7895895282591820) (lf 17205419664538) (lf 17205419664538)) (node (lf 30256771232) (lf 16793095694398) (lf 30256771232) (lf 30256771232)) (lf 199973))) (node (node (node (lf 39657095) (lf 203117) (lf 39657095) (lf 39657095)) (node (lf 31317118629) (lf 7895888303269912) (lf 31317118629) (lf 31317118629)) (node (lf 7614145052117128) (lf 16795923703876) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 8315629286219818) (lf 29152811) (lf 29152811))) (node (node (lf 7258857692533894) (lf 13425306530856) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036967) (lf 8739490753450024) (lf 14911036967) (lf 14911036967)) (node (lf 28105874065) (lf 8388192490790920) (lf 28105874065) (lf 28105874065)) (node (lf 13097123365570644) (lf 16244131530812) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 41758343) (lf 14596229081166) (lf 41758343) (lf 41758343)) (node (lf 24878343847) (lf 15421642156078) (lf 24878343847) (lf 24878343847)) (node (lf 65389273) (lf 12666437398564) (lf 65389273) (lf 65389273)) (lf 34022746332)) (node (node (lf 115361) (lf 7261743893483536) (lf 115361) (lf 115361)) (node (lf 50165407) (lf 14524541333512) (lf 50165407) (lf 50165407)) (node (lf 118467) (lf 6485628801799204) (lf 118467) (lf 118467)) (lf 197939)))) (node (node (node (node (lf 9735) (lf 209815) (lf 9735) (lf 9735)) (node (lf 44386949) (lf 10878090492952) (lf 44386949) (lf 44386949)) (node (lf 102083) (lf 14522669618212) (lf 102083) (lf 102083)) (node (lf 62247653) (lf 15964957603876) (lf 62247653) (lf 62247653))) (node (node (lf 27022140041) (lf 11221713563664) (lf 27022140041) (lf 27022140041)) (node (lf 8175442375036040) (lf 17338547067934) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 62235341) (lf 21510518792) (lf 62235341) (lf 62235341)) (node (lf 34019330765) (lf 8319477576945706) (lf 34019330765) (lf 34019330765))) (node (node (lf 23794622089) (lf 17343525746732) (lf 23794622089) (lf 23794622089)) (node (lf 6588486161) (lf 17340426116140) (lf 6588486161) (lf 6588486161)) (node (lf 15725791765) (lf 6274244736994318) (lf 15725791765) (lf 15725791765)) (lf 65400563)) (node (node (lf 7612490269928584) (lf 7258445358575632) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 21456597831704) (lf 8881879389356086) (lf 21456597831704) (lf 21456597831704)) (node (lf 104091) (lf 13491876431914) (lf 104091) (lf 104091)) (lf 201987))) (node (node (node (lf 99987) (lf 215375) (lf 99987) (lf 99987)) (node (lf 12529537205382) (lf 8737564460603416) (lf 12529537205382) (lf 12529537205382)) (node (lf 5876288089845695494) (lf 14527771484202) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61198023) (lf 12116923801638) (lf 61198023) (lf 61198023))) (node (node (lf 44899979) (lf 11566789447704) (lf 44899979) (lf 44899979)) (node (lf 6588487205) (lf 7895889108576286) (lf 6588487205) (lf 6588487205)) (node (lf 32132402831) (lf 8596412506852360) (lf 32132402831) (lf 32132402831)) (node (lf 29153873) (lf 8316592164207664) (lf 29153873) (lf 29153873))) (node (node (lf 40708755) (lf 15417633194038) (lf 40708755) (lf 40708755)) (node (lf 63794867) (lf 8880503657633836) (lf 63794867) (lf 63794867)) (node (lf 6165082517612825622) (lf 7331012858114062) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33485083321)) (node (node (lf 113301) (lf 7189176125509648) (lf 113301) (lf 113301)) (node (lf 8471737907) (lf 8741142436823098) (lf 8471737907) (lf 8471737907)) (node (lf 113365) (lf 15967656661048) (lf 113365) (lf 113365)) (lf 205077))) (node (node (node (lf 43330181) (lf 220075) (lf 43330181) (lf 43330181)) (node (lf 7663276581) (lf 8879264022688792) (lf 7663276581) (lf 7663276581)) (node (lf 31325523653) (lf 28368205880) (lf 31325523653) (lf 31325523653)) (node (lf 33481411273) (lf 15965226039334) (lf 33481411273) (lf 33481411273))) (node (node (lf 105093) (lf 14182426123294) (lf 105093) (lf 105093)) (node (lf 62216875) (lf 17339889245224) (lf 62216875) (lf 62216875)) (node (lf 13040392777) (lf 8386543223336968) (lf 13040392777) (lf 13040392777)) (node (lf 41521) (lf 16242520913976) (lf 41521) (lf 41521))) (node (node (lf 55913093) (lf 14045667956808) (lf 55913093) (lf 55913093)) (node (lf 32797451428) (lf 14181197181998) (lf 32797451428) (lf 32797451428)) (node (lf 23374361) (lf 7329639273875476) (lf 23374361) (lf 23374361)) (lf 128699)) (node (node (lf 13078081645710) (lf 17061789064208) (lf 13078081645710) (lf 13078081645710)) (node (lf 42428822572) (lf 8881882342146124) (lf 42428822572) (lf 42428822572)) (node (lf 54885) (lf 16248977021032) (lf 54885) (lf 54885)) (lf 208165))) (node (node (node (lf 52252295) (lf 199029) (lf 52252295) (lf 52252295)) (node (lf 24874667657) (lf 8881875362824216) (lf 24874667657) (lf 24874667657)) (node (lf 8177645701662856) (lf 16798746208360) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248651) (lf 8315766725174314) (lf 62248651) (lf 62248651))) (node (node (lf 14177456166022) (lf 15419379335208) (lf 14177456166022) (lf 14177456166022)) (node (lf 6319525391) (lf 8739765631359016) (lf 6319525391) (lf 6319525391)) (node (lf 30253882057) (lf 8601222870259720) (lf 30253882057) (lf 30253882057)) (node (lf 65399539) (lf 16248963387452) (lf 65399539) (lf 65399539))) (node (node (lf 78361) (lf 17345008171086) (lf 78361) (lf 78361)) (node (lf 33201942195) (lf 17347405463598) (lf 33201942195) (lf 33201942195)) (node (lf 65385113) (lf 15964972306468) (lf 65385113) (lf 65385113)) (lf 65924799)) (node (node (lf 59064977) (lf 8880225021628432) (lf 59064977) (lf 59064977)) (node (lf 97951) (lf 14311929716744) (lf 97951) (lf 97951)) (node (lf 120483) (lf 8174478674646052) (lf 120483) (lf 120483)) (lf 210231)))) (node (node (node (node (lf 69253) (lf 204101) (lf 69253) (lf 69253)) (node (lf 85543) (lf 8877339877325848) (lf 85543) (lf 85543)) (node (lf 5840188786643076100) (lf 16246159497252) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64346853) (lf 8175853064191012) (lf 64346853) (lf 64346853))) (node (node (lf 7048438653193348) (lf 26210229264) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 5372024291182269986) (lf 7894102402167838) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 62241485) (lf 5851894024521736) (lf 62241485) (lf 62241485)) (node (lf 17349179197612) (lf 6697286402335792) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 42279561) (lf 27431573550) (lf 42279561) (lf 42279561)) (node (lf 46488233) (lf 8878991829134380) (lf 46488233) (lf 46488233)) (node (lf 6128982939130169364) (lf 8174200843947022) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 126707)) (node (node (lf 81563) (lf 8876926486720528) (lf 81563) (lf 81563)) (node (lf 65368759) (lf 7895068232945722) (lf 65368759) (lf 65368759)) (node (lf 25475669) (lf 16378094476330) (lf 25475669) (lf 25475669)) (lf 209815))) (node (node (node (lf 9703941) (lf 212309) (lf 9703941) (lf 9703941)) (node (lf 15829951136902) (lf 14176633773080) (lf 15829951136902) (lf 15829951136902)) (node (lf 54365831) (lf 16795916888106) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 8174891259944998) (lf 64868007) (lf 64868007))) (node (node (lf 74379) (lf 13425302336536) (lf 74379) (lf 74379)) (node (lf 14641550885) (lf 8883525435584542) (lf 14641550885) (lf 14641550885)) (node (lf 16383207115918) (lf 7330049980126216) (lf 16383207115918) (lf 16383207115918)) (node (lf 56913) (lf 8389847126954032) (lf 56913) (lf 56913))) (node (node (lf 7400970914441363) (lf 17343528368182) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8527424342803602) (lf 7895890987624492) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111255) (lf 14312731080718) (lf 111255) (lf 111255)) (lf 17144231350456)) (node (node (lf 10069198377858070) (lf 8737288508952592) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 16524801579) (lf 7895344989902920) (lf 16524801579) (lf 16524801579)) (node (lf 49759) (lf 25543343164) (lf 49759) (lf 49759)) (lf 217369))) (node (node (node (lf 3936775) (lf 209251) (lf 3936775) (lf 3936775)) (node (lf 14107824677) (lf 8880226095370264) (lf 14107824677) (lf 14107824677)) (node (lf 28104297097) (lf 16383603694648) (lf 28104297097) (lf 28104297097)) (node (lf 17073763371208) (lf 8176265649489958) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6316368399) (lf 17068644167710) (lf 6316368399) (lf 6316368399)) (node (lf 62216869) (lf 7893828866436136) (lf 62216869) (lf 62216869)) (node (lf 13040392721) (lf 16373517940744) (lf 13040392721) (lf 13040392721)) (node (lf 64349875) (lf 8176268065409080) (lf 64349875) (lf 64349875))) (node (node (lf 14430743) (lf 17069324955720) (lf 14430743) (lf 14430743)) (node (lf 93751) (lf 17344184225838) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 8315214016566292) (lf 31765065) (lf 31765065)) (lf 32828013)) (node (node (lf 21650813585) (lf 8738250581634064) (lf 21650813585) (lf 21650813585)) (node (lf 42445339180) (lf 8881882610581582) (lf 42445339180) (lf 42445339180)) (node (lf 6381115388755739682) (lf 5992772710976548) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204071))) (node (node (node (lf 9804456457) (lf 207221) (lf 9804456457) (lf 9804456457)) (node (lf 23800924809) (lf 7189178004557854) (lf 23800924809) (lf 23800924809)) (node (lf 61710027) (lf 11014210853896) (lf 61710027) (lf 61710027)) (node (lf 62772907) (lf 8386547786739754) (lf 62772907) (lf 62772907))) (node (node (lf 10884489743) (lf 17343524698152) (lf 10884489743) (lf 10884489743)) (node (lf 14910510607) (lf 8881052876580904) (lf 14910510607) (lf 14910510607)) (node (lf 15421268400328) (lf 21512091662) (lf 15421268400328) (lf 15421268400328)) (node (lf 34022484709) (lf 16799258171452) (lf 34022484709) (lf 34022484709))) (node (node (lf 5047131659050690568) (lf 17072537792608) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436978558118) (lf 8738530559816758) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 47643) (lf 12254388970534) (lf 47643) (lf 47643)) (lf 65662142)) (node (node (lf 26147) (lf 8739762410133520) (lf 26147) (lf 26147)) (node (lf 50164385) (lf 14523469160462) (lf 50164385) (lf 50164385)) (node (lf 8530729332999330) (lf 7330466055086116) (lf 8530729332999330) (lf 8530729332999330)) (lf 198969)))) (node (node (node (node (lf 99973) (lf 211273) (lf 99973) (lf 99973)) (node (lf 5298136284355380230) (lf 6555858496933912) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 28641168005) (lf 14526159816742) (lf 28641168005) (lf 28641168005)) (node (lf 64342693) (lf 8319476771639332) (lf 64342693) (lf 64342693))) (node (node (lf 71179) (lf 14590444349456) (lf 71179) (lf 71179)) (node (lf 25144153739) (lf 8739489411272734) (lf 25144153739) (lf 25144153739)) (node (lf 6020685853485732934) (lf 8174062599686152) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17349177612460) (lf 13492657616944) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 54870673) (lf 30115938350) (lf 54870673) (lf 54870673)) (node (lf 23801712784) (lf 8879266707043372) (lf 23801712784) (lf 23801712784)) (node (lf 8600134121530516) (lf 8315213211259918) (lf 8600134121530516) (lf 8600134121530516)) (lf 64868023)) (node (node (lf 49102491) (lf 7892176377756688) (lf 49102491) (lf 49102491)) (node (lf 127673) (lf 7895343110854714) (lf 127673) (lf 127673)) (node (lf 32815701) (lf 16241460828208) (lf 32815701) (lf 32815701)) (lf 198921))) (node (node (node (lf 18106885) (lf 214359) (lf 18106885) (lf 18106885)) (node (lf 5513169417) (lf 7260508016634904) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 14526162438192) (lf 9816541705) (lf 9816541705)) (node (lf 31773257) (lf 8175028698899494) (lf 31773257) (lf 31773257))) (node (node (lf 105099) (lf 17064347627544) (lf 105099) (lf 105099)) (node (lf 14645748269) (lf 7470929203451944) (lf 14645748269) (lf 14645748269)) (node (lf 13040393805) (lf 8174887233413128) (lf 13040393805) (lf 13040393805)) (node (lf 28627537) (lf 8316180115779634) (lf 28627537) (lf 28627537))) (node (node (lf 18977855382532) (lf 14182433463354) (lf 18977855382532) (lf 18977855382532)) (node (lf 47008405) (lf 8881878047178796) (lf 47008405) (lf 47008405)) (node (lf 126663) (lf 8316587600804878) (lf 126663) (lf 126663)) (lf 17143959761080)) (node (node (lf 21650814607) (lf 7470925982226448) (lf 21650814607) (lf 21650814607)) (node (lf 25684694683) (lf 8881881805275208) (lf 25684694683) (lf 25684694683)) (node (lf 12391577405141072) (lf 31717382204) (lf 12391577405141072) (lf 12391577405141072)) (lf 215327))) (node (node (node (lf 37556871) (lf 207209) (lf 37556871) (lf 37556871)) (node (lf 14107824649) (lf 8880500973279256) (lf 14107824649) (lf 14107824649)) (node (lf 29180138121) (lf 31999188028) (lf 29180138121) (lf 29180138121)) (node (lf 17073763356840) (lf 6697148158074922) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27821153931) (lf 26216520744) (lf 27821153931) (lf 27821153931)) (node (lf 6589011471) (lf 7894103744345128) (lf 6589011471) (lf 6589011471)) (node (lf 21271057) (lf 7331836686534664) (lf 21271057) (lf 21271057)) (node (lf 16808995413) (lf 15968447265852) (lf 16808995413) (lf 16808995413))) (node (node (lf 40185479) (lf 14595952257100) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 14596199980078) (lf 8470160935) (lf 8470160935)) (node (lf 56994505) (lf 11429486808100) (lf 56994505) (lf 56994505)) (lf 16807942717)) (node (node (lf 82585) (lf 7894100523119632) (lf 82585) (lf 82585)) (node (lf 8471207455) (lf 8883534293954656) (lf 8471207455) (lf 8471207455)) (node (lf 117443) (lf 6696460157996068) (lf 117443) (lf 117443)) (lf 203051))) (node (node (node (lf 4758337233296296964) (lf 214393) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 24876765833) (lf 8878027877404702) (lf 24876765833) (lf 24876765833)) (node (lf 14651005509) (lf 7328125834763272) (lf 14651005509) (lf 14651005509)) (node (lf 121453) (lf 14316489177130) (lf 121453) (lf 121453))) (node (node (lf 18702447682062) (lf 13425307579436) (lf 18702447682062) (lf 18702447682062)) (node (lf 5444222897855681550) (lf 12530044394540) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15421267873936) (lf 16239308625934) (lf 15421267873936) (lf 15421267873936)) (node (lf 65399525) (lf 8177094309748804) (lf 65399525) (lf 65399525))) (node (node (lf 24870465161) (lf 17350645315704) (lf 24870465161) (lf 24870465161)) (node (lf 94777) (lf 8880230121902134) (lf 94777) (lf 94777)) (node (lf 113363) (lf 15965240741926) (lf 113363) (lf 113363)) (lf 64121)) (node (node (lf 91811) (lf 8739899849088016) (lf 91811) (lf 91811)) (node (lf 49901744) (lf 14522665423892) (lf 49901744) (lf 49901744)) (node (lf 27576901) (lf 6697284791723044) (lf 27576901) (lf 27576901)) (lf 217403))))) (node (node (node (node (node (lf 5637) (lf 208189) (lf 5637) (lf 5637)) (node (lf 10280713976038404) (lf 8741136799678480) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 35395) (lf 28366159920) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 13078728570916) (lf 30722629) (lf 30722629))) (node (node (lf 27022135941) (lf 213919) (lf 27022135941) (lf 27022135941)) (node (lf 8175442375036068) (lf 12803044301854) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 62233291) (lf 12116138418184) (lf 62233291) (lf 62233291)) (node (lf 6561611424266754092) (lf 8175853869497386) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 46473871) (lf 17065558470700) (lf 46473871) (lf 46473871)) (node (lf 6589010449) (lf 14591636560940) (lf 6589010449) (lf 6589010449)) (node (lf 108179) (lf 6696319766251534) (lf 108179) (lf 108179)) (lf 8883537143515348)) (node (node (lf 6484940155332744) (lf 6554757911556112) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 21448141328408) (lf 8740317266225206) (lf 21448141328408) (lf 21448141328408)) (node (lf 128723) (lf 12667242704938) (lf 128723) (lf 128723)) (lf 197891))) (node (node (node (lf 75403) (lf 212301) (lf 75403) (lf 75403)) (node (lf 24606232199) (lf 11840163174424) (lf 24606232199) (lf 24606232199)) (node (lf 8036632260609156) (lf 28364535850) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150759) (lf 8174478943081510) (lf 29150759) (lf 29150759))) (node (node (lf 87691) (lf 17339223439376) (lf 87691) (lf 87691)) (node (lf 8245948021818506) (lf 7895476791712798) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 32132931275) (lf 11425702497288) (lf 32132931275) (lf 32132931275)) (node (lf 32139496654) (lf 16791205083184) (lf 32139496654) (lf 32139496654))) (node (node (lf 75283) (lf 12806293058614) (lf 75283) (lf 75283)) (node (lf 10774259677545490) (lf 7473128763594796) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 45591) (lf 8174888038719502) (lf 45591) (lf 45591)) (lf 31773241)) (node (node (lf 79509) (lf 6415119933788176) (lf 79509) (lf 79509)) (node (lf 65368745) (lf 8880642975636538) (lf 65368745) (lf 65368745)) (node (lf 115421) (lf 24738035768) (lf 115421) (lf 115421)) (lf 220433))) (node (node (node (lf 76421) (lf 211297) (lf 76421) (lf 76421)) (node (lf 7661178377) (lf 7049676660438040) (lf 7661178377) (lf 7661178377)) (node (lf 5912387943877872708) (lf 14526162962482) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481412297) (lf 13078997006374) (lf 33481412297) (lf 33481412297))) (node (node (lf 105105) (lf 26213899294) (lf 105105) (lf 105105)) (node (lf 31856089771) (lf 13766462823464) (lf 31856089771) (lf 31856089771)) (node (lf 25469519) (lf 6697693350490120) (lf 25469519) (lf 25469519)) (node (lf 53841) (lf 8601228507404338) (lf 53841) (lf 53841))) (node (node (lf 55915157) (lf 17068651507770) (lf 55915157) (lf 55915157)) (node (lf 64320149) (lf 17066889341998) (lf 64320149) (lf 64320149)) (node (lf 25473621) (lf 15964432289812) (lf 25473621) (lf 25473621)) (lf 66451131)) (node (node (lf 13078217176214) (lf 14175560031248) (lf 13078217176214) (lf 13078217176214)) (node (lf 17205419660442) (lf 8740320219015244) (lf 17205419660442) (lf 17205419660442)) (node (lf 30256767136) (lf 15969267273796) (lf 30256767136) (lf 30256767136)) (lf 202021))) (node (node (node (lf 43851399) (lf 205711) (lf 43851399) (lf 43851399)) (node (lf 24876765863) (lf 8740313239693336) (lf 24876765863) (lf 24876765863)) (node (lf 8177095005538440) (lf 16246171031632) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28087851) (lf 8597104265027626) (lf 28087851) (lf 28087851))) (node (node (lf 14175577117830) (lf 13770111881256) (lf 14175577117830) (lf 14175577117830)) (node (lf 8468585999) (lf 8880228242853928) (lf 8468585999) (lf 8468585999)) (node (lf 30253883081) (lf 8599298724896776) (lf 30253883081) (lf 30253883081)) (node (lf 13097123769010260) (lf 15970863194172) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 48053911) (lf 15420862808142) (lf 48053911) (lf 48053911)) (node (lf 25684176551) (lf 17070915889198) (lf 25684176551) (lf 25684176551)) (node (lf 59093657) (lf 22053681188) (lf 59093657) (lf 59093657)) (lf 34022742236)) (node (node (lf 42283665) (lf 7472850127589392) (lf 42283665) (lf 42283665)) (node (lf 97979) (lf 28355622920) (lf 97979) (lf 97979)) (node (lf 118435) (lf 11704338502692) (lf 118435) (lf 118435)) (lf 199987)))) (node (node (node (node (lf 34311) (lf 222127) (lf 34311) (lf 34311)) (node (lf 60117669) (lf 7258858749180952) (lf 60117669) (lf 60117669)) (node (lf 104131) (lf 14523474927652) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 16239836559396) (lf 64344805) (lf 64344805))) (node (node (lf 27022144137) (lf 13421542128656) (lf 27022144137) (lf 27022144137)) (node (lf 8175442375035016) (lf 7893827524258846) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31867640517) (lf 14315161690120) (lf 31867640517) (lf 31867640517)) (node (lf 34019330733) (lf 8600952555753514) (lf 34019330733) (lf 34019330733))) (node (node (lf 23798817423) (lf 25007256622) (lf 23798817423) (lf 23798817423)) (node (lf 12868113) (lf 6556823253969964) (lf 12868113) (lf 12868113)) (node (lf 6128983214411523140) (lf 6485350971100174) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 127735)) (node (node (lf 7612490269927560) (lf 7469551592681488) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 94903) (lf 8883528656810038) (lf 94903) (lf 94903)) (node (lf 128667) (lf 14316510158890) (lf 128667) (lf 128667)) (lf 203659))) (node (node (node (lf 6836920372497540) (lf 216399) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15829951401634) (lf 8878301950007320) (lf 15829951401634) (lf 15829951401634)) (node (lf 54366919) (lf 15971283161130) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 6697147621204006) (lf 61197991) (lf 61197991))) (node (node (lf 53288587) (lf 13422886408216) (lf 53288587) (lf 53288587)) (node (lf 8200149547) (lf 8881051534403614) (lf 8200149547) (lf 8200149547)) (node (lf 16383207118022) (lf 6204150064894984) (lf 16383207118022) (lf 16383207118022)) (node (lf 29153841) (lf 8317004481071152) (lf 29153841) (lf 29153841))) (node (node (lf 47000211) (lf 15419383005238) (lf 47000211) (lf 47000211)) (node (lf 49112723) (lf 7895478670761004) (lf 49112723) (lf 49112723)) (node (lf 111315) (lf 8175437794537486) (lf 111315) (lf 111315)) (lf 33484559033)) (node (node (lf 29569922196) (lf 7259544870211600) (lf 29569922196) (lf 29569922196)) (node (lf 8471737899) (lf 8881879926227002) (lf 8471737899) (lf 8471737899)) (node (lf 66435789) (lf 16242534570040) (lf 66435789) (lf 66435789)) (lf 206101))) (node (node (node (lf 51718789) (lf 221537) (lf 51718789) (lf 51718789)) (node (lf 6587435529) (lf 7472851201331224) (lf 6587435529) (lf 6587435529)) (node (lf 31327621831) (lf 14526164535352) (lf 31327621831) (lf 31327621831)) (node (lf 33481411241) (lf 16240104994854) (lf 33481411241) (lf 33481411241))) (node (node (lf 105133) (lf 14594742986782) (lf 105133) (lf 105133)) (node (lf 46488229) (lf 6556822717099048) (lf 46488229) (lf 46488229)) (node (lf 21273161) (lf 14311925774344) (lf 21273161) (lf 21273161)) (node (lf 12955422593949744) (lf 16379960391736) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 109205) (lf 14183106911304) (lf 109205) (lf 109205)) (node (lf 32797451412) (lf 15418152481838) (lf 32797451412) (lf 32797451412)) (node (lf 25473609) (lf 8174064210298900) (lf 25473609) (lf 25473609)) (lf 65922747)) (node (node (lf 42286745) (lf 17336668019728) (lf 42286745) (lf 42286745)) (node (lf 21732013667372) (lf 8883531609600076) (lf 21732013667372) (lf 21732013667372)) (node (lf 54887) (lf 16798732839016) (lf 54887) (lf 54887)) (lf 197927))) (node (node (node (lf 6977933276680327) (lf 200053) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31321313959) (lf 8883524630278168) (lf 31321313959) (lf 31321313959)) (node (lf 20748875) (lf 16386966215788) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 12667216490538) (lf 62248619) (lf 62248619))) (node (node (lf 74257) (lf 17065021599784) (lf 74257) (lf 74257)) (node (lf 14910510631) (lf 7895478133890088) (lf 14910510631) (lf 14910510631)) (node (lf 28105347729) (lf 7328538956933134) (lf 28105347729) (lf 28105347729)) (node (lf 34021435093) (lf 16386402865212) (lf 34021435093) (lf 34021435093))) (node (node (lf 7656974857) (lf 15421668114516) (lf 7656974857) (lf 7656974857)) (node (lf 24608853655) (lf 17350626701358) (lf 24608853655) (lf 24608853655)) (node (lf 8741146621743256) (lf 16239850215460) (lf 8741146621743256) (lf 8741146621743256)) (lf 65920703)) (node (node (lf 18979) (lf 7262018771392528) (lf 18979) (lf 18979)) (node (lf 50165431) (lf 15971274248200) (lf 50165431) (lf 50165431)) (node (lf 124611) (lf 8315216164049956) (lf 124611) (lf 124611)) (lf 213303)))) (node (node (node (node (lf 71301) (lf 206149) (lf 71301) (lf 71301)) (node (lf 7394316839) (lf 6063277284020248) (lf 7394316839) (lf 7394316839)) (node (lf 5840189336398889988) (lf 14522670142502) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245573) (lf 8316590553594916) (lf 62245573) (lf 62245573))) (node (node (lf 7048439726935172) (lf 13425300239376) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5372023466279846922) (lf 8738527338591262) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8318658068976836) (lf 6203737748031496) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16317982808236) (lf 12668021796912) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 46473865) (lf 27700010030) (lf 46473865) (lf 46473865)) (node (lf 23801975441) (lf 7260785578898476) (lf 23801975441) (lf 23801975441)) (node (lf 32939281045) (lf 6485625849009166) (lf 32939281045) (lf 32939281045)) (lf 64874167)) (node (node (lf 79507) (lf 5921851526102032) (lf 79507) (lf 79507)) (node (lf 33468804777) (lf 8739493169369146) (lf 33468804777) (lf 33468804777)) (node (lf 25475661) (lf 16790411339818) (lf 25475661) (lf 25475661)) (lf 213919))) (node (node (node (lf 18092549) (lf 217429) (lf 18092549) (lf 18092549)) (node (lf 86569) (lf 15413589072920) (lf 86569) (lf 86569)) (node (lf 60657287) (lf 14523746509872) (lf 60657287) (lf 60657287)) (node (lf 60657319) (lf 8315628749348902) (lf 60657319) (lf 60657319))) (node (node (lf 45425291) (lf 14182424550424) (lf 45425291) (lf 45425291)) (node (lf 14645746219) (lf 11842310658088) (lf 14645746219) (lf 14645746219)) (node (lf 16383071587470) (lf 8174474916549640) (lf 16383071587470) (lf 16383071587470)) (node (lf 56881) (lf 8390122004863024) (lf 56881) (lf 56881))) (node (node (lf 76309) (lf 13768902611002) (lf 76309) (lf 76309)) (node (lf 48588453) (lf 8740315924047916) (lf 48588453) (lf 48588453)) (node (lf 108231) (lf 15962004813838) (lf 108231) (lf 108231)) (lf 17144231342264)) (node (node (lf 10069198377858062) (lf 8878025998356496) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471209515) (lf 7895482428857416) (lf 8471209515) (lf 8471209515)) (node (lf 48719) (lf 26348652604) (lf 48719) (lf 48719)) (lf 220441))) (node (node (node (lf 10228231) (lf 199017) (lf 10228231) (lf 10228231)) (node (lf 14103628297) (lf 7473126079240216) (lf 14103628297) (lf 14103628297)) (node (lf 31329718981) (lf 28371355708) (lf 31329718981) (lf 31329718981)) (node (lf 17073763371176) (lf 8601226896791590) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 10611335695) (lf 17339227109406) (lf 10611335695) (lf 10611335695)) (node (lf 16241464267940) (lf 8738253802859560) (lf 16241464267940) (lf 16241464267940)) (node (lf 21273105) (lf 16785836374024) (lf 21273105) (lf 21273105)) (node (lf 65922739) (lf 8319479455993912) (lf 65922739) (lf 65922739))) (node (node (lf 14433815) (lf 17344194476104) (lf 14433815) (lf 14433815)) (node (lf 8470687283) (lf 14595931543598) (lf 8470687283) (lf 8470687283)) (node (lf 23368217) (lf 12114507882516) (lf 23368217) (lf 23368217)) (lf 32827965)) (node (node (lf 42286745) (lf 8878988071037968) (lf 42286745) (lf 42286745)) (node (lf 97855) (lf 8741145926484052) (lf 97855) (lf 97855)) (node (lf 118501) (lf 6203878945082404) (lf 118501) (lf 118501)) (lf 208167))) (node (node (node (lf 9808650761) (lf 203659) (lf 9808650761) (lf 9808650761)) (node (lf 31319216805) (lf 7470652983365662) (lf 31319216805) (lf 31319216805)) (node (lf 54367883) (lf 6483700898339848) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 8597654020845610) (lf 65918635) (lf 65918635))) (node (node (lf 10884489737) (lf 23103036460) (lf 10884489737) (lf 10884489737)) (node (lf 8468057615) (lf 8741140020903976) (lf 8468057615) (lf 8468057615)) (node (lf 14390073069712) (lf 13078212672526) (lf 14390073069712) (lf 14390073069712)) (node (lf 34022484693) (lf 8176268870715454) (lf 34022484693) (lf 34022484693))) (node (node (lf 9857679021583368) (lf 17072546181216) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8668436978558102) (lf 8879268049220662) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 42571) (lf 12666705834022) (lf 42571) (lf 42571)) (lf 65658046)) (node (node (lf 84643) (lf 8880499899537424) (lf 84643) (lf 84643)) (node (lf 50160289) (lf 14524542906382) (lf 50160289) (lf 50160289)) (node (lf 117349) (lf 8174890991509540) (lf 117349) (lf 117349)) (lf 201017)))) (node (node (node (node (lf 71303) (lf 213321) (lf 71303) (lf 71303)) (node (lf 5299825684777029154) (lf 7470652178059288) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 30791801541) (lf 15971282112550) (lf 30791801541) (lf 30791801541)) (node (lf 60132005) (lf 6204154091426854) (lf 60132005) (lf 60132005))) (node (node (lf 11279883) (lf 14594739316752) (lf 11279883) (lf 11279883)) (node (lf 31590275755) (lf 8880226900676638) (lf 31590275755) (lf 31590275755)) (node (lf 6020121941324106766) (lf 8314800089090056) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122479) (lf 14317294483504) (lf 122479) (lf 122479))) (node (node (lf 54878865) (lf 33328787502) (lf 54878865) (lf 54878865)) (node (lf 91699) (lf 7472853885685804) (lf 91699) (lf 91699)) (node (lf 8600133718083732) (lf 6486038165872654) (lf 8600133718083732) (lf 8600133718083732)) (lf 127609)) (node (node (lf 49100435) (lf 8736601314180112) (lf 49100435) (lf 49100435)) (node (lf 48583321) (lf 8739768047278138) (lf 48583321) (lf 48583321)) (node (lf 32815693) (lf 23932729394) (lf 32815693) (lf 32815693)) (lf 206089))) (node (node (node (lf 70277) (lf 217431) (lf 70277) (lf 70277)) (node (lf 14103629349) (lf 7471614250740760) (lf 14103629349) (lf 14103629349)) (node (lf 14112034313) (lf 14527773057072) (lf 14112034313) (lf 14112034313)) (node (lf 31773225) (lf 12666679619622) (lf 31773225) (lf 31773225))) (node (node (lf 74373) (lf 17068642594840) (lf 74373) (lf 74373)) (node (lf 14645746213) (lf 7893141671663656) (lf 14645746213) (lf 14645746213)) (node (lf 21274189) (lf 8315624722817032) (lf 21274189) (lf 21274189)) (node (lf 28627505) (lf 15966836652082) (lf 28627505) (lf 28627505))) (node (node (lf 18977856170500) (lf 14594750326842) (lf 18977856170500) (lf 18977856170500)) (node (lf 64317093) (lf 8883527314632748) (lf 64317093) (lf 64317093)) (node (lf 102039) (lf 7331837491841038) (lf 102039) (lf 102039)) (lf 32831035)) (node (node (lf 25677872791) (lf 7893138450438160) (lf 25677872791) (lf 25677872791)) (node (lf 33738815147) (lf 8883531072729160) (lf 33738815147) (lf 33738815147)) (node (lf 30255981217) (lf 31985818684) (lf 30255981217) (lf 30255981217)) (lf 217375))) (node (node (node (lf 39654023) (lf 209257) (lf 39654023) (lf 39654023)) (node (lf 23800925861) (lf 7895475986406424) (lf 23800925861) (lf 23800925861)) (node (lf 31327621769) (lf 32804497468) (lf 31327621769) (lf 31327621769)) (node (lf 17073762832552) (lf 6908254392180778) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 27821153927) (lf 12529536101416) (lf 27821153927) (lf 27821153927)) (node (lf 14911036971) (lf 8879266170172456) (lf 14911036971) (lf 14911036971)) (node (lf 25469457) (lf 8176261622958088) (lf 25469457) (lf 25469457)) (node (lf 16807938645) (lf 16243326221372) (lf 16807938645) (lf 16807938645))) (node (node (lf 48050839) (lf 14595960645708) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091158) (lf 15420836846638) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385173) (lf 11704364717092) (lf 65385173) (lf 65385173)) (lf 34023009005)) (node (node (lf 59064985) (lf 8738525459543056) (lf 59064985) (lf 59064985)) (node (lf 8470158879) (lf 14522125405192) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 8174203796737060) (lf 117411) (lf 117411)) (lf 216365))) (node (node (node (lf 27015844487) (lf 215971) (lf 27015844487) (lf 27015844487)) (node (lf 31321318057) (lf 11840968480798) (lf 31321318057) (lf 31321318057)) (node (lf 5984586550283113540) (lf 8172550771186696) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32823885) (lf 15965762910250) (lf 32823885) (lf 32823885))) (node (node (lf 9575653213215752) (lf 13770112929836) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5444222897855679502) (lf 12804923350060) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 43603) (lf 16376747580430) (lf 43603) (lf 43603)) (node (lf 65399509) (lf 8319481066606660) (lf 65399509) (lf 65399509))) (node (node (lf 21649238665) (lf 5569595485728784) (lf 21649238665) (lf 21649238665)) (node (lf 7664849433) (lf 7473130105772086) (lf 7664849433) (lf 7664849433)) (node (lf 113355) (lf 16240118650918) (lf 113355) (lf 113355)) (lf 32830049)) (node (node (lf 84517) (lf 8880637338491920) (lf 84517) (lf 84517)) (node (lf 49901728) (lf 14523470733332) (lf 49901728) (lf 49901728)) (node (lf 27576869) (lf 12666411184164) (lf 27576869) (lf 27576869)) (lf 198973))))) (node (node (node (node (node (lf 9733) (lf 197951) (lf 9733) (lf 9733)) (node (lf 10280714512909316) (lf 8881874289082384) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 36419) (lf 55394364) (lf 36419) (lf 36419)) (node (lf 30722597) (lf 13491047004196) (lf 30722597) (lf 30722597))) (node (node (lf 22722978441) (lf 211867) (lf 22722978441) (lf 22722978441)) (node (lf 8174891678910600) (lf 15414394379294) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31864494789) (lf 12253577372680) (lf 31864494789) (lf 31864494789)) (node (lf 34019333837) (lf 8316591358901290) (lf 34019333837) (lf 34019333837))) (node (node (lf 54862479) (lf 17068647837740) (lf 54862479) (lf 54862479)) (node (lf 12869161) (lf 15416273427500) (lf 12869161) (lf 12869161)) (node (lf 109141) (lf 8314800894396430) (lf 109141) (lf 109141)) (lf 126583)) (node (node (lf 7612490269928596) (lf 7047339124469776) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 21456597838888) (lf 8881054755629110) (lf 21456597838888) (lf 21456597838888)) (node (lf 108187) (lf 22858987562) (lf 108187) (lf 108187)) (lf 199555))) (node (node (node (lf 83595) (lf 216397) (lf 83595) (lf 83595)) (node (lf 31052354215) (lf 7470927055968280) (lf 31052354215) (lf 31052354215)) (node (lf 8036632797480068) (lf 14525355555882) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62771943) (lf 6274935152992294) (lf 62771943) (lf 62771943))) (node (node (lf 104075) (lf 17343518406672) (lf 104075) (lf 104075)) (node (lf 16105366963338) (lf 8739901728136222) (lf 16105366963338) (lf 16105366963338)) (node (lf 32132931215) (lf 7329775102217224) (lf 32132931215) (lf 32132931215)) (node (lf 29153897) (lf 7331429738380336) (lf 29153897) (lf 29153897))) (node (node (lf 13380115) (lf 13425310200886) (lf 13380115) (lf 13380115)) (node (lf 49114803) (lf 7895341231806508) (lf 49114803) (lf 49114803)) (node (lf 42567) (lf 7330600541250574) (lf 42567) (lf 42567)) (lf 6777679273082794040)) (node (node (lf 82581) (lf 6555857423192080) (lf 82581) (lf 82581)) (node (lf 65368729) (lf 8740317803096122) (lf 65368729) (lf 65368729)) (node (lf 58043085) (lf 13493755480120) (lf 58043085) (lf 58043085)) (lf 198933))) (node (node (node (lf 84613) (lf 215393) (lf 84613) (lf 84613)) (node (lf 14107824679) (lf 7894101596861464) (lf 14107824679) (lf 14107824679)) (node (lf 5912387943877872648) (lf 15971285258290) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481412265) (lf 13491315439654) (lf 33481412265) (lf 33481412265))) (node (node (lf 53828241) (lf 13770109259806) (lf 53828241) (lf 53828241)) (node (lf 45438629) (lf 15415736556584) (lf 45438629) (lf 45438629)) (node (lf 13040393745) (lf 7331012052807688) (lf 13040393745) (lf 13040393745)) (node (lf 53809) (lf 14318368225336) (lf 53809) (lf 53809))) (node (node (lf 55915157) (lf 17342315427898) (lf 55915157) (lf 55915157)) (node (lf 64309909) (lf 17341768297518) (lf 64309909) (lf 64309909)) (node (lf 23374409) (lf 16239310198804) (lf 23374409) (lf 23374409)) (lf 128755)) (node (node (lf 13078217176206) (lf 14587878464528) (lf 13078217176206) (lf 13078217176206)) (node (lf 17205014647962) (lf 8881057708419148) (lf 17205014647962) (lf 17205014647962)) (node (lf 30255718560) (lf 16244145182788) (lf 30255718560) (lf 30255718560)) (lf 204069))) (node (node (node (lf 52240007) (lf 216433) (lf 52240007) (lf 52240007)) (node (lf 23800925833) (lf 8881050729097240) (lf 23800925833) (lf 23800925833)) (node (lf 8177644761352328) (lf 16383609986128) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62773995) (lf 6697285597029418) (lf 62773995) (lf 62773995))) (node (node (lf 14177456430730) (lf 14182428744744) (lf 14177456430730) (lf 14177456430730)) (node (lf 14911036943) (lf 7473128226723880) (lf 14911036943) (lf 14911036943)) (node (lf 28105872017) (lf 8319473013542920) (lf 28105872017) (lf 28105872017)) (node (lf 34022484723) (lf 16245742149692) (lf 34022484723) (lf 34022484723))) (node (node (lf 48049799) (lf 17070121873486) (lf 48049799) (lf 48049799)) (node (lf 24878337687) (lf 17345794844718) (lf 24878337687) (lf 24878337687)) (node (lf 65385161) (lf 13078754262052) (lf 65385161) (lf 65385161)) (lf 17419646130396)) (node (node (lf 30241272465) (lf 7895062595801104) (lf 30241272465) (lf 30241272465)) (node (lf 50163359) (lf 14311926571016) (lf 50163359) (lf 50163359)) (node (lf 124651) (lf 6696735035905060) (lf 124651) (lf 124651)) (lf 202035)))) (node (node (node (node (lf 9739) (lf 198981) (lf 9739) (lf 9739)) (node (lf 60119717) (lf 7892177451498520) (lf 60119717) (lf 60119717)) (node (lf 100933) (lf 28362962980) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 16377276037156) (lf 61196997) (lf 61196997))) (node (node (lf 5921439234722948) (lf 11566787350544) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 7931189803) (lf 8738252460682270) (lf 7931189803) (lf 7931189803)) (node (lf 58038981) (lf 15964429144072) (lf 58038981) (lf 58038981)) (node (lf 34019318445) (lf 8601227433662506) (lf 34019318445) (lf 34019318445))) (node (node (lf 28093784719) (lf 26221245486) (lf 28093784719) (lf 28093784719)) (node (lf 12866065) (lf 7893829403307052) (lf 12866065) (lf 12866065)) (node (lf 6128138514200037396) (lf 11426507803662) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65400551)) (node (node (lf 79387) (lf 7891764060893200) (lf 79387) (lf 79387)) (node (lf 48590505) (lf 7261749530628154) (lf 48590505) (lf 48590505)) (node (lf 17209452237978) (lf 15965777612842) (lf 17209452237978) (lf 17209452237978)) (lf 205711))) (node (node (node (lf 68101) (lf 221519) (lf 68101) (lf 68101)) (node (lf 15828072088710) (lf 12527360039960) (lf 15828072088710) (lf 15828072088710)) (node (lf 52792967) (lf 16246161070122) (lf 52792967) (lf 52792967)) (node (lf 64872167) (lf 6908253855309862) (lf 64872167) (lf 64872167))) (node (node (lf 44906123) (lf 26212326424) (lf 44906123) (lf 44906123)) (node (lf 14642600491) (lf 8741138678726686) (lf 14642600491) (lf 14642600491)) (node (lf 14321487285390) (lf 6485625043702792) (lf 14321487285390) (lf 14321487285390)) (node (lf 56937) (lf 8317829114798128) (lf 56937) (lf 56937))) (node (node (lf 47001235) (lf 17066900647990) (lf 47001235) (lf 47001235)) (node (lf 63796915) (lf 8739903607184428) (lf 63796915) (lf 63796915)) (node (lf 111303) (lf 13075775780878) (lf 111303) (lf 111303)) (lf 33481405113)) (node (node (lf 81439) (lf 7470651104317456) (lf 81439) (lf 81439)) (node (lf 8202774059) (lf 8883529193680954) (lf 8202774059) (lf 8202774059)) (node (lf 113357) (lf 16379973524536) (lf 113357) (lf 113357)) (lf 211225))) (node (node (node (lf 51726981) (lf 202083) (lf 51726981) (lf 51726981)) (node (lf 14105727525) (lf 7895063669542936) (lf 14105727525) (lf 14105727525)) (node (lf 31325523593) (lf 15971286831160) (lf 31325523593) (lf 31325523593)) (node (lf 31332864681) (lf 16377544472614) (lf 31332864681) (lf 31332864681))) (node (node (lf 14041896522884) (lf 15415081746462) (lf 14041896522884) (lf 14041896522884)) (node (lf 31856089765) (lf 7049403930012712) (lf 31856089765) (lf 31856089765)) (node (lf 10891858449) (lf 15961199507464) (lf 10891858449) (lf 10891858449)) (node (lf 124531) (lf 16792278825016) (lf 124531) (lf 124531))) (node (node (lf 77335) (lf 15420057501768) (lf 77335) (lf 77335)) (node (lf 32795871380) (lf 17067426214958) (lf 32795871380) (lf 32795871380)) (node (lf 31769177) (lf 6204151675507732) (lf 31769177) (lf 31769177)) (lf 65918651)) (node (node (lf 82591) (lf 7471613176998928) (lf 82591) (lf 82591)) (node (lf 42445339194) (lf 8881057976854606) (lf 42445339194) (lf 42445339194)) (node (lf 58983) (lf 16386952846444) (lf 58983) (lf 58983)) (lf 200999))) (node (node (node (lf 70153) (lf 202101) (lf 70153) (lf 70153)) (node (lf 31317118601) (lf 6063278089326622) (lf 31317118601) (lf 31317118601)) (node (lf 54368971) (lf 16799283079276) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 8175441552633898) (lf 65920747) (lf 65920747))) (node (node (lf 6581132809) (lf 17068646789160) (lf 6581132809) (lf 6581132809)) (node (lf 8468059663) (lf 8880640559717416) (lf 8468059663) (lf 8468059663)) (node (lf 30253882001) (lf 12116139991054) (lf 30253882001) (lf 30253882001)) (node (lf 66448115) (lf 16798721298492) (lf 66448115) (lf 66448115))) (node (node (lf 9857674860046344) (lf 17070935568468) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25683644055) (lf 7049680686969910) (lf 25683644055) (lf 25683644055)) (node (lf 48733) (lf 11704633152550) (lf 48733) (lf 48733)) (lf 64872127)) (node (node (lf 20003) (lf 7473125005498384) (lf 20003) (lf 20003)) (node (lf 50165407) (lf 16795907975176) (lf 50165407) (lf 50165407)) (node (lf 124579) (lf 12116655366180) (lf 124579) (lf 124579)) (lf 214327)))) (node (node (node (node (lf 75397) (lf 209221) (lf 75397) (lf 75397)) (node (lf 7394315783) (lf 11565285265432) (lf 7394315783) (lf 7394315783)) (node (lf 5840189336935760900) (lf 14523475451942) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245541) (lf 8177090014781476) (lf 62245541) (lf 62245541))) (node (node (lf 7048439728771718) (lf 13770105589776) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372024290913567754) (lf 8879264827995166) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 106063) (lf 11288263542792) (lf 106063) (lf 106063)) (node (lf 17349179185324) (lf 8316179847344176) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 54862473) (lf 28496930862) (lf 54862473) (lf 54862473)) (node (lf 46488209) (lf 7894104281216044) (lf 46488209) (lf 46488209)) (node (lf 8600134121530564) (lf 11701385712654) (lf 8600134121530564) (lf 8600134121530564)) (lf 126695)) (node (node (lf 79499) (lf 10877016751120) (lf 79499) (lf 79499)) (node (lf 94889) (lf 8880230658773050) (lf 94889) (lf 94889)) (node (lf 32817757) (lf 23664293936) (lf 32817757) (lf 32817757)) (lf 222127))) (node (node (node (lf 9710085) (lf 221525) (lf 9710085) (lf 9710085)) (node (lf 6587436581) (lf 17062862806040) (lf 6587436581) (lf 6587436581)) (node (lf 102985) (lf 14524551819312) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 8597103728156710) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53813899) (lf 15415080173592) (lf 53813899) (lf 53813899)) (node (lf 8200149541) (lf 6556135522326568) (lf 8200149541) (lf 8200149541)) (node (lf 107089) (lf 12112897269768) (lf 107089) (lf 107089)) (node (lf 29139505) (lf 8601228238968880) (lf 29139505) (lf 29139505))) (node (node (lf 18969802318852) (lf 13770116599866) (lf 18969802318852) (lf 18969802318852)) (node (lf 48588437) (lf 8881053413451820) (lf 48588437) (lf 48588437)) (node (lf 126675) (lf 16236883769358) (lf 126675) (lf 126675)) (lf 8777846451450040)) (node (node (lf 10069198377856014) (lf 11839089432592) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5660817894048289818) (lf 8881057171548232) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48671) (lf 27959271484) (lf 48671) (lf 48671)) (lf 210207))) (node (node (node (lf 10231303) (lf 201065) (lf 10231303) (lf 10231303)) (node (lf 7663276553) (lf 7895338547451928) (lf 7663276553) (lf 7663276553)) (node (lf 31325522569) (lf 31193878588) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 6486041923969066) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10615529999) (lf 17343522076702) (lf 10615529999) (lf 10615529999)) (node (lf 6589011495) (lf 8878991292263464) (lf 6589011495) (lf 6589011495)) (node (lf 25469513) (lf 7331424369671176) (lf 25469513) (lf 25469513)) (node (lf 8813030826419378) (lf 8601229312710712) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185491) (lf 17344202864712) (lf 40185491) (lf 40185491)) (node (lf 7664854567) (lf 15420568410158) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 8315626333429780) (lf 31765017) (lf 31765017)) (lf 32823869)) (node (node (lf 42286737) (lf 7049675586696208) (lf 42286737) (lf 42286737)) (node (lf 8471211567) (lf 8881883415887956) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 6274247689784356) (lf 120549) (lf 120549)) (lf 197931))) (node (node (node (lf 9808654857) (lf 211321) (lf 9808654857) (lf 9808654857)) (node (lf 31321313957) (lf 7892865451577374) (lf 31321313957) (lf 31321313957)) (node (lf 8247326714725514) (lf 9776435043336) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 13079533877290) (lf 61707947) (lf 61707947))) (node (node (lf 18698144586760) (lf 26217569324) (lf 18698144586760) (lf 18698144586760)) (node (lf 14914706983) (lf 8881877510307880) (lf 14914706983) (lf 14914706983)) (node (lf 15421268400272) (lf 14315163262990) (lf 15421268400272) (lf 15421268400272)) (node (lf 66450165) (lf 8319480261300286) (lf 66450165) (lf 66450165))) (node (node (lf 20574972553) (lf 17347415701600) (lf 20574972553) (lf 20574972553)) (node (lf 8668024526163094) (lf 7895067696074806) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 38427) (lf 22322116646) (lf 38427) (lf 38427)) (lf 64609470)) (node (node (lf 85667) (lf 7473262444452880) (lf 85667) (lf 85667)) (node (lf 48587425) (lf 28357195790) (lf 48587425) (lf 48587425)) (node (lf 28627557) (lf 8315628480913444) (lf 28627557) (lf 28627557)) (lf 205113)))) (node (node (node (node (lf 75399) (lf 214345) (lf 75399) (lf 75399)) (node (lf 5299825134215644166) (lf 7892864646271000) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632798268098) (lf 14523476500522) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8601235784829092) (lf 11704606938150) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 19682827) (lf 15415078076432) (lf 19682827) (lf 19682827)) (node (lf 12804953031818) (lf 7473126884546590) (lf 12804953031818) (lf 12804953031818)) (node (lf 6020685853485732878) (lf 6203875186985992) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29138479) (lf 15966568216624) (lf 29138479) (lf 29138479))) (node (node (lf 23798817417) (lf 33337176110) (lf 23798817417) (lf 23798817417)) (node (lf 10770410849977362) (lf 7895066353897516) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 48729) (lf 12113702576142) (lf 48729) (lf 48729)) (lf 31779433)) (node (node (lf 49100427) (lf 8877338803584016) (lf 49100427) (lf 49100427)) (node (lf 65368745) (lf 8880505536682042) (lf 65368745) (lf 65368745)) (node (lf 59095765) (lf 13080633310258) (lf 59095765) (lf 59095765)) (lf 208137))) (node (node (node (lf 39129733) (lf 210267) (lf 39129733) (lf 39129733)) (node (lf 7663276583) (lf 7893826718952472) (lf 7663276583) (lf 7663276583)) (node (lf 10890807817) (lf 16246162642992) (lf 10890807817) (lf 10890807817)) (node (lf 27562537) (lf 8175441015762982) (lf 27562537) (lf 27562537))) (node (node (lf 45425285) (lf 17343520503832) (lf 45425285) (lf 45425285)) (node (lf 10562741395806762) (lf 8737566608087080) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 10892384785) (lf 7330599735944200) (lf 10892384785) (lf 10892384785)) (node (lf 55889) (lf 16241715607602) (lf 55889) (lf 55889))) (node (node (lf 40184467) (lf 15418170064954) (lf 40184467) (lf 40184467)) (node (lf 64317077) (lf 12806265531438) (lf 64317077) (lf 64317077)) (node (lf 126615) (lf 8177087061991438) (lf 126615) (lf 126615)) (lf 129787)) (node (node (lf 25677872783) (lf 8737563386861584) (lf 25677872783) (lf 25677872783)) (node (lf 13081846043802) (lf 7473270497516620) (lf 13081846043802) (lf 13081846043802)) (node (lf 30256771280) (lf 15968461967422) (lf 30256771280) (lf 30256771280)) (lf 218399))) (node (node (node (lf 43848327) (lf 199021) (lf 43848327) (lf 43848327)) (node (lf 24874667685) (lf 8739900922829848) (lf 24874667685) (lf 24874667685)) (node (lf 31329718921) (lf 15971289976900) (lf 31329718921) (lf 31329718921)) (node (lf 120427) (lf 7330466860392490) (lf 120427) (lf 120427))) (node (node (lf 27824824975) (lf 13424769657896) (lf 27824824975) (lf 27824824975)) (node (lf 8468586023) (lf 7472853348814888) (lf 8468586023) (lf 8468586023)) (node (lf 28105874121) (lf 8177086256685064) (lf 28105874121) (lf 28105874121)) (node (lf 13097123769017444) (lf 16380765699132) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 41758355) (lf 15420594372684) (lf 41758355) (lf 41758355)) (node (lf 5588619561984085014) (lf 17070110579758) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56994457) (lf 12116681580580) (lf 56994457) (lf 56994457)) (lf 34021432029)) (node (node (lf 82577) (lf 8879262948946960) (lf 82577) (lf 82577)) (node (lf 21861264550958) (lf 14522662278152) (lf 21861264550958) (lf 21861264550958)) (node (lf 120551) (lf 6204153822991396) (lf 120551) (lf 120551)) (lf 216367))) (node (node (node (lf 22722974343) (lf 221561) (lf 22722974343) (lf 22722974343)) (node (lf 31319216777) (lf 7893140329486366) (lf 31319216777) (lf 31319216777)) (node (lf 11688645606021700) (lf 7328538151626760) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32823853) (lf 16240641865770) (lf 32823853) (lf 32823853))) (node (node (lf 18702447682056) (lf 14594746656812) (lf 18702447682056) (lf 18702447682056)) (node (lf 90673) (lf 13766999694380) (lf 90673) (lf 90673)) (node (lf 109267) (lf 5851894829828110) (lf 109267) (lf 109267)) (node (lf 66448101) (lf 8390129521055848) (lf 66448101) (lf 66448101))) (node (node (lf 24870464137) (lf 5921439209238544) (lf 24870464137) (lf 24870464137)) (node (lf 16255315497) (lf 8739767510407222) (lf 16255315497) (lf 16255315497)) (node (lf 128733) (lf 16377557605414) (lf 128733) (lf 128733)) (lf 64097)) (node (node (lf 10276865685341188) (lf 7895887229528080) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 49897632) (lf 16246155302932) (lf 49897632) (lf 49897632)) (node (lf 30726757) (lf 6697697108586532) (lf 30726757) (lf 30726757)) (lf 203069))))) (node (node (node (node (node (lf 5639) (lf 203071) (lf 5639) (lf 5639)) (node (lf 45437605) (lf 8883523556536336) (lf 45437605) (lf 45437605)) (node (lf 101059) (lf 31730778220) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 14315683870756) (lf 26511909) (lf 26511909))) (node (node (lf 27017945737) (lf 209281) (lf 27017945737) (lf 27017945737)) (node (lf 8175441434724488) (lf 17063668112414) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 54893253) (lf 12665894236168) (lf 54893253) (lf 54893253)) (node (lf 34019333805) (lf 8317828309491754) (lf 34019333805) (lf 34019333805))) (node (node (lf 21647138441) (lf 17340436379692) (lf 21647138441) (lf 21647138441)) (node (lf 12869137) (lf 17065547160620) (lf 12869137) (lf 12869137)) (node (lf 15727897109) (lf 5992769758186510) (lf 15727897109) (lf 15727897109)) (lf 31780407)) (node (node (lf 7612489329617032) (lf 7188076613873680) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 10985778093510680) (lf 8741141899952182) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 128715) (lf 13079559568426) (lf 128715) (lf 128715)) (lf 201607))) (node (node (node (lf 99979) (lf 210255) (lf 99979) (lf 99979)) (node (lf 31052353159) (lf 7893139524179992) (lf 31052353159) (lf 31052353159)) (node (lf 20746823) (lf 14526160865322) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 6486041387098150) (lf 64869095) (lf 64869095))) (node (node (lf 40705675) (lf 13421544225816) (lf 40705675) (lf 40705675)) (node (lf 88621) (lf 8880639217540126) (lf 88621) (lf 88621)) (node (lf 32132404879) (lf 8174200038640648) (lf 32132404879) (lf 32132404879)) (node (lf 56941) (lf 8175854674803760) (lf 56941) (lf 56941))) (node (node (lf 39660179) (lf 14182432414774) (lf 39660179) (lf 39660179)) (node (lf 48064147) (lf 8739766168229932) (lf 48064147) (lf 48064147)) (node (lf 36375) (lf 12663458394126) (lf 36375) (lf 36375)) (lf 33485089513)) (node (node (lf 113313) (lf 7048438636105744) (lf 113313) (lf 113313)) (node (lf 95803) (lf 8881055292500026) (lf 95803) (lf 95803)) (node (lf 66435797) (lf 14318389207096) (lf 66435797) (lf 66435797)) (lf 199957))) (node (node (node (lf 100997) (lf 217441) (lf 100997) (lf 100997)) (node (lf 14103629321) (lf 8738526533284888) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877871624) (lf 16246163167282) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333388969) (lf 14315952306214) (lf 31333388969) (lf 31333388969))) (node (node (lf 88709) (lf 14044987168798) (lf 88709) (lf 88709)) (node (lf 31855040165) (lf 17065010289704) (lf 31855040165) (lf 31855040165)) (node (lf 21274129) (lf 8175436989231112) (lf 21274129) (lf 21274129)) (node (lf 27566641) (lf 15967641958456) (lf 27566641) (lf 27566641))) (node (node (lf 76421) (lf 17343529416762) (lf 76421) (lf 76421)) (node (lf 24742807700) (lf 13768878748718) (lf 24742807700) (lf 24742807700)) (node (lf 31765077) (lf 11289874155540) (lf 31765077) (lf 31765077)) (lf 128747)) (node (node (lf 13078217174158) (lf 15412515331088) (lf 13078217174158) (lf 13078217174158)) (node (lf 16793237037) (lf 8741144852742220) (lf 16793237037) (lf 16793237037)) (node (lf 52837) (lf 16245755795536) (lf 52837) (lf 52837)) (lf 207141))) (node (node (node (lf 43855495) (lf 218023) (lf 43855495) (lf 43855495)) (node (lf 31319216807) (lf 8741137873420312) (lf 31319216807) (lf 31319216807)) (node (lf 8177645701663880) (lf 16248990390376) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65919723) (lf 8175029235770410) (lf 65919723) (lf 65919723))) (node (node (lf 14177456430726) (lf 15415754145832) (lf 14177456430726) (lf 14177456430726)) (node (lf 8468059687) (lf 7895340694935592) (lf 8468059687) (lf 8468059687)) (node (lf 30253883025) (lf 8600947992350728) (lf 30253883025) (lf 30253883025)) (node (lf 33484564181) (lf 16383181627452) (lf 33484564181) (lf 33484564181))) (node (node (lf 6414433838244998) (lf 17070130262094) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25683650215) (lf 17072526508078) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 14315704852516) (lf 56988313) (lf 56988313)) (lf 34021169372)) (node (node (lf 59064985) (lf 8739487532224528) (lf 59064985) (lf 59064985)) (node (lf 97975) (lf 14527762571272) (lf 97975) (lf 97975)) (node (lf 120515) (lf 7330053738222628) (lf 120515) (lf 120515)) (lf 205107)))) (node (node (node (node (lf 4650039322884967428) (lf 200005) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8033879178167428) (lf 8736602387921944) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11428729413) (lf 14527769911332) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 7331428127767588) (lf 61196965) (lf 61196965))) (node (node (lf 7047339141565572) (lf 13422884311056) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5370334616419582986) (lf 8878989950086174) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 62233285) (lf 16239307053064) (lf 62233285) (lf 62233285)) (node (lf 17349179197644) (lf 12255704933424) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 28097979023) (lf 26894700590) (lf 28097979023) (lf 28097979023)) (node (lf 10699422554935312) (lf 8738254339730476) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 6128983214411523092) (lf 7329775907523598) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400503)) (node (node (lf 15482395) (lf 8736188997316624) (lf 15482395) (lf 15482395)) (node (lf 48590489) (lf 7472855764734010) (lf 48590489) (lf 48590489)) (node (lf 113245) (lf 16240655521834) (lf 113245) (lf 113245)) (lf 207763))) (node (node (node (lf 5509637) (lf 211285) (lf 5509637) (lf 5509637)) (node (lf 8104935117636742) (lf 13764315339800) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 60661447) (lf 16383600024618) (lf 60661447) (lf 60661447)) (node (lf 62770855) (lf 7330466323521574) (lf 62770855) (lf 62770855))) (node (node (lf 53302923) (lf 13424765463576) (lf 53302923) (lf 53302923)) (node (lf 8199099941) (lf 8881876168130590) (lf 8199099941) (lf 8199099941)) (node (lf 16383207117966) (lf 11700580406280) (lf 16383207117966) (lf 16383207117966)) (node (lf 29151793) (lf 8319478382252080) (lf 29151793) (lf 29151793))) (node (node (lf 47003283) (lf 17068650459190) (lf 47003283) (lf 47003283)) (node (lf 63792787) (lf 8880641096588332) (lf 63792787) (lf 63792787)) (node (lf 126681) (lf 13488094214158) (lf 126681) (lf 126681)) (lf 17144231350488)) (node (node (lf 10069194215795726) (lf 7892863572529168) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8202769947) (lf 7262026287585352) (lf 8202769947) (lf 8202769947)) (node (lf 129757) (lf 16792290388024) (lf 129757) (lf 129757)) (lf 214297))) (node (node (node (lf 69127) (lf 204131) (lf 69127) (lf 69127)) (node (lf 7661177353) (lf 8739488605966360) (lf 7661177353) (lf 7661177353)) (node (lf 31327621829) (lf 16246164740152) (lf 31327621829) (lf 31327621829)) (node (lf 33481396905) (lf 8598065800838182) (lf 33481396905) (lf 33481396905))) (node (node (lf 73231) (lf 15419376713758) (lf 73231) (lf 73231)) (node (lf 62218925) (lf 7471616398224424) (lf 62218925) (lf 62218925)) (node (lf 25469517) (lf 16236078462984) (lf 25469517) (lf 25469517)) (node (lf 30729779) (lf 8175855748545592) (lf 30729779) (lf 30729779))) (node (node (lf 8139287) (lf 17069316567112) (lf 8139287) (lf 8139287)) (node (lf 32797444244) (lf 17342305170478) (lf 32797444244) (lf 32797444244)) (node (lf 25473561) (lf 11702191019028) (lf 25473561) (lf 25473561)) (lf 129661)) (node (node (lf 59064991) (lf 7893825645210640) (lf 59064991) (lf 59064991)) (node (lf 21732013667372) (lf 8741145121177678) (lf 21732013667372) (lf 21732013667372)) (node (lf 58987) (lf 16799269709932) (lf 58987) (lf 58987)) (lf 202023))) (node (node (node (lf 5509489161) (lf 205173) (lf 5509489161) (lf 5509489161)) (node (lf 24876765861) (lf 7048440515153950) (lf 24876765861) (lf 24876765861)) (node (lf 61709003) (lf 16799551514734) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 8316179042037802) (lf 62772939) (lf 62772939))) (node (node (lf 10876100105) (lf 17339899508776) (lf 10876100105) (lf 10876100105)) (node (lf 14914706987) (lf 8740315387177000) (lf 14914706987) (lf 14914706987)) (node (lf 30253879953) (lf 12665895809038) (lf 30253879953) (lf 30253879953)) (node (lf 64349909) (lf 16386939738172) (lf 64349909) (lf 64349909))) (node (node (lf 9857679021583380) (lf 17345813477460) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 6697699689188502) (lf 7894105623393334) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47691) (lf 12116950016038) (lf 47691) (lf 47691)) (lf 65662190)) (node (node (lf 22051) (lf 7895337473710096) (lf 22051) (lf 22051)) (node (lf 50164401) (lf 14522663851022) (lf 50164401) (lf 50164401)) (node (lf 100003) (lf 6697147352768548) (lf 100003) (lf 100003)) (lf 219447)))) (node (node (node (node (lf 83589) (lf 206151) (lf 83589) (lf 83589)) (node (lf 13838868007) (lf 6415121007530008) (lf 13838868007) (lf 13838868007)) (node (lf 28642218693) (lf 28363487270) (lf 28642218693) (lf 28642218693)) (node (lf 64342725) (lf 8317827504185380) (lf 64342725) (lf 64342725))) (node (node (lf 7048439728771716) (lf 14182422453264) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5372024291182003210) (lf 7895064474849310) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14919441935) (lf 7329637663262728) (lf 14919441935) (lf 14919441935)) (node (lf 8882779749193900) (lf 13080339183664) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 46482065) (lf 28505319470) (lf 46482065) (lf 46482065)) (node (lf 46486161) (lf 8738529217639468) (lf 46486161) (lf 46486161)) (node (lf 7755433910044820) (lf 8174475721856014) (lf 7755433910044820) (lf 7755433910044820)) (lf 126647)) (node (node (lf 95899) (lf 7469963909544976) (lf 95899) (lf 95899)) (node (lf 94873) (lf 7473130642643002) (lf 94873) (lf 94873)) (node (lf 24422989) (lf 14317315465264) (lf 24422989) (lf 24422989)) (lf 211867))) (node (node (node (lf 18098693) (lf 210263) (lf 18098693) (lf 18098693)) (node (lf 7661178405) (lf 17337741761560) (lf 7661178405) (lf 7661178405)) (node (lf 14112034373) (lf 28366108720) (lf 14112034373) (lf 14112034373)) (node (lf 119401) (lf 6486178826052646) (lf 119401) (lf 119401))) (node (node (lf 88715) (lf 15419375140888) (lf 88715) (lf 88715)) (node (lf 14642600485) (lf 7048716735240232) (lf 14642600485) (lf 14642600485)) (node (lf 10892384841) (lf 7330462296989704) (lf 10892384841) (lf 10892384841)) (node (lf 55913) (lf 6697698987634738) (lf 55913) (lf 55913))) (node (node (lf 9716662359303172) (lf 14044994508858) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 64320179) (lf 8741140557774892) (lf 64320179) (lf 64320179)) (node (lf 108183) (lf 16374323247118) (lf 108183) (lf 108183)) (lf 17144228196536)) (node (node (lf 5155429569463331854) (lf 7048713514014736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684698795) (lf 8741144315871304) (lf 25684698795) (lf 25684698795)) (node (lf 115297) (lf 31180509244) (lf 115297) (lf 115297)) (lf 213279))) (node (node (node (lf 10235399) (lf 204137) (lf 10235399) (lf 10235399)) (node (lf 14105727497) (lf 8739763483875352) (lf 14105727497) (lf 14105727497)) (node (lf 31329723081) (lf 31730751548) (lf 31329723081) (lf 31329723081)) (node (lf 8741766846058664) (lf 12117460672554) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 10615537167) (lf 22591331368) (lf 10615537167) (lf 10615537167)) (node (lf 8468586027) (lf 7049678807921704) (lf 8468586027) (lf 8468586027)) (node (lf 13040390673) (lf 8175849306094600) (lf 13040390673) (lf 13040390673)) (node (lf 125557) (lf 14319173532732) (lf 125557) (lf 125557))) (node (node (lf 41759383) (lf 14183643782220) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 17069842143278) (lf 8470687271) (lf 8470687271)) (node (lf 59093717) (lf 16237689075732) (lf 59093717) (lf 59093717)) (lf 32815677)) (node (node (lf 59064991) (lf 7471888054907920) (lf 59064991) (lf 59064991)) (node (lf 8471211551) (lf 8883532683341908) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 11429460593700) (lf 124645) (lf 124645)) (lf 199979))) (node (node (node (lf 4758337232222555140) (lf 213369) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31317117577) (lf 8737290388000798) (lf 31317117577) (lf 31317117577)) (node (lf 105037) (lf 6694807132445704) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 13491852310570) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 18702439554056) (lf 12804950881324) (lf 18702439554056) (lf 18702439554056)) (node (lf 14910508559) (lf 8883526777761832) (lf 14910508559) (lf 14910508559)) (node (lf 15421268398224) (lf 15964430716942) (lf 15421268398224) (lf 15421268398224)) (node (lf 33484557013) (lf 8601230118017086) (lf 33484557013) (lf 33484557013))) (node (node (lf 21649239689) (lf 17347424090208) (lf 21649239689) (lf 21649239689)) (node (lf 8668436978551958) (lf 8739492632498230) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6237280849675981850) (lf 13079022697510) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33619041470)) (node (node (lf 87715) (lf 7895474912664592) (lf 87715) (lf 87715)) (node (lf 25549693088) (lf 15971275821070) (lf 25549693088) (lf 25549693088)) (node (lf 30724709) (lf 12254094320676) (lf 30724709) (lf 30724709)) (lf 207161)))) (node (node (node (node (lf 83591) (lf 216393) (lf 83591) (lf 83591)) (node (lf 5299825683971458054) (lf 8737289582694424) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7473132551373956) (lf 14523744937002) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 6696735304340518) (lf 118375) (lf 118375))) (node (node (lf 73355) (lf 15419373043728) (lf 73355) (lf 73355)) (node (lf 16105367230114) (lf 7895339352758302) (lf 16105367230114) (lf 16105367230114)) (node (lf 6020685853485730830) (lf 6274243931687944) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62772943) (lf 16241447172144) (lf 62772943) (lf 62772943))) (node (node (lf 28093784713) (lf 33865660462) (lf 28093784713) (lf 28093784713)) (node (lf 10774259678340642) (lf 8739491290320940) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 45639) (lf 6697144399978510) (lf 45639) (lf 45639)) (lf 31779385)) (node (node (lf 42284693) (lf 6063276210278416) (lf 42284693) (lf 42284693)) (node (lf 65368729) (lf 7895480549809210) (lf 65368729) (lf 65368729)) (node (lf 59095757) (lf 15966851354674) (lf 59095757) (lf 59095757)) (lf 211217))) (node (node (node (lf 43324037) (lf 212315) (lf 43324037) (lf 43324037)) (node (lf 6587436553) (lf 8738251655375896) (lf 6587436553) (lf 6587436553)) (node (lf 14112033289) (lf 16383601597488) (lf 14112033289) (lf 14112033289)) (node (lf 16267907625) (lf 8316178505166886) (lf 16267907625) (lf 16267907625))) (node (node (lf 53813893) (lf 13422887981086) (lf 53813893) (lf 53813893)) (node (lf 23801976485) (lf 8878304097490984) (lf 23801976485) (lf 23801976485)) (node (lf 13040393801) (lf 8175024672367624) (lf 13040393801) (lf 13040393801)) (node (lf 55857) (lf 8175854943239218) (lf 55857) (lf 55857))) (node (node (lf 76435) (lf 15419384053818) (lf 76435) (lf 76435)) (node (lf 48581269) (lf 14180660309038) (lf 48581269) (lf 48581269)) (node (lf 16934037458070) (lf 8319473818849294) (lf 16934037458070) (lf 16934037458070)) (lf 66451187)) (node (node (lf 25677344399) (lf 8878300876265488) (lf 25677344399) (lf 25677344399)) (node (lf 17205419664554) (lf 7895482965728332) (lf 17205419664554) (lf 17205419664554)) (node (lf 15491466895520) (lf 16243339876414) (lf 15491466895520) (lf 15491466895520)) (lf 198949))) (node (node (node (lf 52236935) (lf 200045) (lf 52236935) (lf 52236935)) (node (lf 22726658697) (lf 8880638412233752) (lf 22726658697) (lf 22726658697)) (node (lf 8177645701663940) (lf 16246167885892) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 8174891796815914) (lf 28628523) (lf 28628523))) (node (node (lf 10877042234502) (lf 12804414010408) (lf 10877042234502) (lf 10877042234502)) (node (lf 6589009423) (lf 7895065817026600) (lf 6589009423) (lf 6589009423)) (node (lf 30253883085) (lf 8317823746088968) (lf 30253883085) (lf 30253883085)) (node (lf 13096848487663700) (lf 14319978842172) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 48049811) (lf 17069861826636) (lf 48049811) (lf 48049811)) (node (lf 25684176563) (lf 17344989535278) (lf 25684176563) (lf 25684176563)) (node (lf 59093705) (lf 12254120535076) (lf 59093705) (lf 59093705)) (lf 34022746348)) (node (node (lf 59064977) (lf 7191375148781584) (lf 59064977) (lf 59064977)) (node (lf 50165431) (lf 14523736024072) (lf 50165431) (lf 50165431)) (node (lf 124647) (lf 6274522567693348) (lf 124647) (lf 124647)) (lf 201009))) (node (node (node (lf 27022135943) (lf 199555) (lf 27022135943) (lf 27022135943)) (node (lf 31321313929) (lf 8737565265909790) (lf 31321313929) (lf 31321313929)) (node (lf 54893259) (lf 11291504691208) (lf 54893259) (lf 54893259)) (node (lf 28613165) (lf 16378081343530) (lf 28613165) (lf 28613165))) (node (node (lf 38084233) (lf 15416291016748) (lf 38084233) (lf 38084233)) (node (lf 6589012497) (lf 14041878649900) (lf 6589012497) (lf 6589012497)) (node (lf 108227) (lf 5992632319232014) (lf 108227) (lf 108227)) (node (lf 66448085) (lf 8601235755161704) (lf 66448085) (lf 66448085))) (node (node (lf 24872563337) (lf 10464699887632) (lf 24872563337) (lf 24872563337)) (node (lf 16255315481) (lf 7895480012938294) (lf 16255315481) (lf 16255315481)) (node (lf 113307) (lf 12117486886954) (lf 113307) (lf 113307)) (lf 62049)) (node (node (lf 10280714513697314) (lf 8740312165951504) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25549693088) (lf 28363014180) (lf 25549693088) (lf 25549693088)) (node (lf 28625477) (lf 7331015810904100) (lf 28625477) (lf 28625477)) (lf 205117))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9874e14e5ec330c83e67bf9ece65883de6659ec21e69eef3ea8f0a3fd87917b0d9621d69ec17b3d962085996e79c85b27b380c663c5ecf658821665b83e679c85b61168c5e67050a343f8f953e7cf163e74f232e88f224284f073338cd22c6479b153879936fcbe2015844e2f8805638c82ca1bb479b1488cbe16899bd085c59608584b60f99efe7bb98fa30c99c6165821612d9eca30788c67bd9ece66299ba3908be62e99ee26589f2266c806e20183e6115845a02780c663c81361e69f1666a86ce65e824a367801e36f9f1a3c15ee312d83e67c7841e2e98baa7b85f2312d85960f983de0f8996265e9f1e1078ba62ea8456192853d7c7c022009845a2ee85417c5c756665479b7bb859608584b67b299b27c599c67b3998a0f9808a1078c1e30a99ba66f8e421e699957c6d0fe434479b63e8a123018eb237190da3c58ffa1e65f1708584b67c3c5967c2c3e630c9efd7c0ccd615042170859995234c24a18e437f1739f0a65842170df99aa08599c623487527b0c67665e48d3165837e7c0996208599c67c3994a1659ece662837e66a86ae08599c630c83da7bb98fa0f98026054841e63c8466139867602a99ba65e88d20929ec17c3c3e614e9cb619d832e1e05f0b17a85e67ab5f031659ece662837e66a994a1ab82166718c320f69eee63e83e61738756022841e11984e619d99ba65e8c4209284367b0def218e50af7be8ff50dfc08a08599c6665837e6588c3265283da7bb98fa1659ece66283e61078466139867666e997a310824a1aa875a18e8fc63c38f9a7b084350dfc2166718c326529eee1659ece66283e6022841e11984e619d99ba65e86aa05198fa65e824a31083da5f3854214e8bce33a8ce21d38772670863a3f18f0e3e6843623485ee02798f2015826229d837e25581d1085d94a16583e608590ae66e84e67c050af6658ea61659ece6628e422fb9eee63e848a31090ae320886a7bd8dc64378f1a4089f0a7c35f13203809a30d88417c3c5967a78c2a3498cca35699c17c2deee63e88ee7c299b2201806e20a5f0b35b891e66f5ef72828a1266c90bf203809a30d884542bc5967b3998a3908bee1ab99aa7bd997a7bb98fa0f990aa3c390be4358dc636e8a0a2848b9e66c880e0268c3621288ee665891e66f8d061598d4a65899c20518f571db9e2d085d94a7bb98fa1659ece662821611984e666e8bee3908c423d58a0a28499b2203809a30d884621a8c8242b8f1a3fa87093d5d94a08584e666e85967b3998a3908bee11999961c28fe63c390d63a98dc5085deee63e85967b3998a7b299b22018c0601b8a127c299ba3909f0e3718e9e0858f963c2901a20a88ee33d8d2a66f4217662848a0f688d202a98f208586313c7cf1e3d55f0f12290d63c38fe61c25f0b1659f070f99f033079eff022841d7bed0fe3ea5ef70f69eee63e85967b3998a0928d9e1aa86423f08f0a4349ef67b299b23018a1238f8dbd7bdc5967b3998a1aa83da3679eee63e824a1908fc23c28fe211984e666e8e421c25ef33e691023f15eeb0f8848a1aa9ee97bbc34a6455eeb2349ee700486417b8c45a7b7c0361505edb29886ed7b5cab27b4cb5228c5ecf13783e67b299b27b38026016809263e86661a0997a67199960f8824a3678a1209c8f4a3c28fc2191874e1d6853a6585ecf1379eca66c83e6107867e19986822ea8be630a98fa65e99c666599be0928a120f88d9e3ac8dc24348f0a3f086461d3875a14f99617b2c3e60268c361075ec71a099c57b0c5ce66a9ebf1f999157aed0e63e1421708599157adcc0201a84097acccea05785457abd8f2670815234ccce21504d2b34a8baa34c5eab0f780aa17484397a9cf3e7a8d10a3da41cf7898ec1072c1ca00d81cd4f0d3c226c89967a853c37a99ea225d93c17a9c9a6263975d7a8d3d626093bd7a7cd6e66f5e9b0298c4210e5e9755e8c7a58f5e9314485023078ca17a3c94a08781c97a2ca560ca9e870578b197a0cda23058e0579fc3be2738b8579eca562c65e77155875a57d4cb732d94de31d953140fd0ce40f5e73652996e16a996179bcabe2778b7d32dcc7a31c94ed32cccb62e98cb164cc48211a993179acac22e05e6726f88da25648a70c88381224c8a62248a7d798cce23515cb73398541716dc5a17485be72d5c5b71685b27104e9b1e28e973a68e962f848d3310843d231c8d229688c5797c80e2898c2e2125e5b203890e30d829621254170689415795ccde3368b19794cace0c3541750481aa5055e4f0c9832a0155e4b4419061791c3e60fa850d3b4ca7e3b48b19790c85623689ba2565e3f215896178ece923b95e372749e332cf8b7978bcce21525e2b0b9877f3da910a3d6431714e85420cb8ce633a8b190c1c31629883051dec77e2c58779789cc163285e2306181823495e1f3429e1b3448be1785cd0e3458be12b6c3320e14a3b27d8a3a2b68a1d784c3220e15e0f0a98361782d9c266f8d5665b5e07050814a2c65e030f785de1d58521) (ReplayFast.packedGroup 6 0x30499b20239efd3c6d32a65b4f0f3c38ce23c5ccd67824f0f05185493c2c01264b83d665b856a63e806a0fe8f864398ffa3984e733ea8f96148851e2e5800e10e4e631d38791393cf864398ffa1e44db715299612f9cab229f46d731583ea004992e0f597ce10283fa2f98c0a303846667199b23298caa39388921b580ce1174ba3034845d197c09679742173988a5e39c413b3328d21004c012085996e04e84c236299b90cdc33a0cd8055005c0c61184013004866665e9f3e1978fb23c58fca00480160859e723c69ead197d94a04e801213a99ba31080160859e726589f32119865e1d69995197c3de148851e2e7800e006843a7bc8645004c0160859e7265299620f79f3204e84666628012197997a1aa84363e68f0e3eb8fc6665875a7b18b9e148465f04e846600599620f7994a0859e72004998a19799aa1ab84363e58f0a3fd9f3219d9f167d1465f00480160859e7265299627cc813a119999619d99c619799be32f8eb21048f0a3fd87a1197c13a0858512307865e3329f3e3488ed64798d25197d9c20858d6665b44130f78f963ea843a0038525004c13a103813a10480120858b960059e7265883de7cc865e1489f1666a87ce57c465f085998a004813a652801679c99620f784663ea8fae3c28f0e3f88f9a1c284320038db665e867638f99c5004c3e604e82161448c1e6528c466708c3e662996e1aa997a00480521978be23329329004c0160859e72662813a1448c1e2e38b962e6994a0f98ba263e86aa65e999619d99c6426874e1a8801265883de7cc866236990ba3c28faa149813663c88023a98202584819a479cb563b050bb662994a1aa997a66586766718ff642e509b00599620f79f321488faa3c28ff643487964269efe3a98dc142edf3242e4f1b1d38f1936dc0160859e7265299620f79f3204e84662e58b9a310852666e8fae3ec84ea3c38f166628f9a3f286aa7b98431004c13a103813201380160859e7265299620f79f3204e83e610580121d3851e3ea8fb23c28f163fd8fca36d8b9a30f8c4631099c266e84ea6629ec665e867619699966718be23329f35426ceb266f4db704c801665883de7cc821679c80121d3851e3eb8f0e3e6994a04e84667aa813e63c4ba319c867e65e86aa66240137cc80160859e724798132011994a65883de04e84660f99eae6629e766708cc231185263ea8fae3ec8f0a3c38f163d28ff63e6909a10d843a1a886aa000801265e867219d866263e99966718d9a2e887a236d827179dc2160059e7266580166589f3204e8416009821665b97ce79d997a19c867663e99c63a996123af8cca7bf8d26581891e2488a357abc016658821665b86666659e7665e47bf0518539005c1460059f4e65240177ab99aa7cf801666283e61ef86aa65e876e14e9eae66a801666287be1aa997a1db86a27cf83e601186622f2853d1efc1467ab99aa7cf9f32085996e0f9853a1508ce267085c21ef95f17abdf3e005998a04e8466085996e0f99f423c28f967d4994a0f685ba1ab843610c8c4602a9ead7d4c1467d3c13a13099ba7cf821665b83e635d9f4b7c099bd7d1d9966718ea61e55f430518ff60859f427d18ce27825f473fd9f3e7cc83e6151874e1e499957d0c13a1059f3e0f98cd61518d223a79f321d387966655f3f10381397cec3361e05ec70f686aa18f40177b18ce20055ec704e84ea66e821665b909f35799c1005c01604e840e1d383e614f4f6736899c5005c0163d94fcf30a8d21005c0163c64fc30de99153c6c13a12e994a0f6868219f99c663e8d9e0928645005c13a12e994a085996e0f9801616f85c263c99c20548ce21038541005dec604e84ba6528fc63c38f9a0f6846613a99ba310843a02a98f205480163f38f1a4278fc23c28ff67cc83e62fb8d9e2e88cba150858e6659f3766f8eb21e75f33153821665b83e6665855615c996266f9f2f0519f017bfca0a28499b27bdc80e7b3c91e21249172018c062848829240c9162408b1904ec3e604e854e7bf813a085996e30a99be15c99957b0d0fe3f04f6719999793cacf2a3d9532b35f99bd436cdc209c8ecf3c790e13afcebe2be8ecd42ecea61e850af203884941ecc4a32a4f2f38f8db93c9cc4a329479b408841b43190dd04ed9967b099c60229ef616285a26589ece66f83de3ac813a63e867265e875a1e690ae1e5413b665808a7bd85a27b099c666f8eb21068bfa162996232f83de7b397d25f290da2828a1228399b2203884a23b818a34190ba3c28faa1e685261d5875e1d8813a04d99aa2bb98f2645907a41f837a3cb8f263cf8f6e07b83664ca50db0229ef6168841a7b099c666599be3ac8bfa085996e35d9e0a66e8c4a3298e3637190da7cacf163fe87a17bdc21665b83e61078c1e30a99ba35d99bd7b0d9967b0858a7bd5f2703184597c8c45211580362ee85497c7c4567c6cc5666e5ef77b08c320f9841e1a2868219d802663e998a65e83e27bd87923fd8f0a7c78fc265286aa2345ef7)) (q (ReplayFast.packedGroup 6 0xdf99621d58db657d99c21768c5e63c80c611246d711983f209c805a3e190e63fe86d640999611b5c24666e81320fc853e3388d4a670443733386c10dfccd614f424711984ce65299960fc81320df80ae66286ae004992e0f582720168f7e43f8f9609184366588c466708ce214f462766a813202b998a0fc801264b86d611b84a2189994a66e99623c398f2176999609c875657d46d766a81320fc86d6658999609c875655a46d704c83f21ef462704c80ae66283f2004992e11b853e6528bba1894273004827264b462714e80361164413330841114bc3f2004992e0f58e72115803a0318bbe317866263c99c21d3813633085e214b440b33085e204d852504cc3f21d7994a1028f0e66e80c61b58582658854e02b998a004992e6658e721898132112c4621a890b904cc0c639c86d60168f7e43f8faa2ef844a31799c23308db666a81320118fc104cc3f2004992e0f586621d3852a04c8fc139cc6d60168f7e43f8faa0fc845a1148c5e1b38e713c3cc561339f251b5c0ae66283f2004992e11984a27c68459102c75e652840a16099620fc98f21b585da17899aa67086ce317909a118846613380d235199ba25688da6659e9e153805a3e190e63fe8f0e1e846d7160996204d875e652854e004992e0f599961b58f1a0168f7e43f8faa1498cc26708c5e1889099016c01264b83d60164f1b153801264b83d666a87561478fb24398f860ff8c0216799bd1b5c0ae662801264b99961d7994a1028582658854e0fc83d611984a266e8c5642699aa1d5851e3ec8faa43990fe3e18ff61b5879601c859e66c99be2038c1a3ac8f662f8475f160996202b998a7af875d2e3c0aa17483d63eb843a2e38b960ff8f1a4274faf0f58f963e690fe4408f7e3eb83fe2e4909d1d7c01264b846e15383d666a86ae665824643f8f7e016c3fe1d783fa30099c601699bd479df2a3e14fff4318ffd430d35e3be936542ec3d62fd8e460ff8fd71c28f824408fe5102c582658854e02b998a004992e0f58cba16799be6658c02102994a11b83fe3df90fe3e58faa00399aa10499c242798f20818fd6645509f04d85d21494fd70de8d3e07244131758c46104400f1ab800d102c01264b999616799be3008cba2ee8582658854e0f58fd610283fe001846642699aa1d59eee14a509b0fc86ce1154fd76658cba153801264b83d63df90fe3ea909a14a874e3f5509b3e190e63fe999616799be2ee854e0fc813663c80c611886ce66a90271d58eaa1e54fd732e801264b83d614a875666a86ce3c246d715380ae662801264b83d610283fa2fd846e66e86d66524fc72b28c9e39a49232d78ec1212cb4e3b042473e58faa00340af004992e02b99be0918576665424702b99be004992e19b99c630282461d383d66658eb224888493f0cfc206f4923004892264b4f1b7be8f7d02bc2463c6832e02b4f1b3a48245341d08240940af02b859e3414f0f3a78d1e3088ea66714d070fc9f2e3414d9b4288f7d341c24602b87de1e1492301a866a63e491b0f58409212c40a1e7cf864398ffa1e746c324189222c646bf131845d110cc42320424702b83f2004992e665824609cc55e15d996266f81463358f55091c01264b866e6718c0a19a98fa01a999602b83f20f5840a3df90fe3e58faa366824619886a21af86c266a994a0039962097c5821ef400f1738756148851e2e5800e1104247004992e0f58c0a01a840a3e290c63d483f2091825e09c805200a80465f38a0a28499b22128d06658484b1608f567ac8baa339884a2468b19341ca1266c801264b83d6302806a1028f8643990c23418c1a3099e9e66e4d0728499b2282805200a801264b8c0a2129efe23b99be3ac8cbe3414d9b19b99c619a98fa66580ae3668f0e13d8f193d5c5821514f0f19a98fa665866e6718d9a004992e0f58c0a01a840a3e290c64378f0e3c6ce3a66e4e632168055366cd9a004992e0f58c0a01a840a3e290c64378e613c3cd9a2ef8bae004992e3028ca638d8e633a98db91d8c806284882502bd96e004992e02b846a65284661b083f21269f1d02bd96e02b99961d88f864398ffa004992e15a8e6102bc0ae1b0996e0fc8f0e2ef872a1154f0f0fc86c2198803a11484621358c5e42799b93c2c3f22ee8bca118803a1984e7367099aa36dccc27804cc70fc8cc5283c3f22838cc700d80461188bbe1984a0f0fc8a0e118803a031866263c8bca16c8db5283cbba317854a67085b665840af65b83f265280ae16f9e7217085ba63c99c266a81523d540af65b80ae43f8f7e6658763004992e15a875e19b99c5016cc22004992e016807201a99b263e880e2899ecd1d7c3d630283fd02bd94a65b86f218d83f2004992e0f58f963ea866a19b98fa66599c615a8f0a3c3996239c87621d5875e3c68ea6004992e0f5806a0fe8f8a43190de30297d25f28fc61498b962e78cc610d843a36e8dc202b8e0e28386b62bb8fd6441907d3f1c01264b8c0a0f5800e10e8b9a3108dc266e8a12) (ReplayFast.packedGroup 6 0x7d959c70e699c57b8ce7a7c746d70fb86d57acc3ee7ac457f15f9ee178dcabe78d5f873858e6d28ccab62d489fa0a58a317e0ccf66d55f7f0d78aea24d4a3337d8a3146cc2a220bca9e2d882e646c882d7decb5e5f4cdea5f45f7701d81197dccbbe3294f0b38a8f097b9cb5227e82967b95f6f05880557dac85629f489b2268a7d7d9cb3e2748b7d221cf662215f630ab8ad97d7cb6a0a783617d6cdea3995f573a08e7e2f85f532c58ec940ed0f640e5f4f7d388854dbc0ea4db4fcb4398fc96b7c4266b75f4f413903105fc17e0154a1b27d8a197d2ccca7b35f4721388893eed0ce3ee85f57d0ce163995e0f1a49e0e1a55f3f3dc8fda1ae5f370a782dd7ccc0de0b95f2f27d82662875e0f024841d442cb6a1ed9e0d405c1fa3d1d0163d1504f442904d7c0c3ee7c0475f27e875d432d0ce4325f2b2988a7a3995f1f3858ee17c6cb563b15f1710986b97bfd0ce3ee428b27e82897bcc3320e446e32368b191b7c6de29e86e17bbcafa2bf87817b9cdfe28c5ed70ad871e0a083097b4c94a072557f39e957b38b87ce3b8557727e9ed555bcace0c2542727d881e2854fd34428fd14cfcac62e04f6b3da957a4cf8ef255f533f3da957a2d79ed255d83c22e18cc22978abe2b1956e5098e7a3b08ec63b78c223328cb23498c72276933e04a9edf038991941bd10a41b8a517b4cf6a3bf95797b3ce2238a8be1662c39a6625ec73b09ebf3b18cca3088d25662d98a1f48a7a3b85eaf27e9ed17a7cb5e0d55057433905579dce7a3b85e7303882e5212cdfe2125e5f1cb8305782c72e2005e031f48e9255a8ee10a2c28a28c59c70c882c5670ca022c659bf39f8ec155cc0e20b64a972a589ae2dc556b29e8adb1f08ad9536cb163b04fdb43d8fd946cd08a3d7d0f63d750ff3868e122f84faf2d78e863b04f6b3eb8e163cb956a1cc8e662988ad22ad8ac22b2942655c957655b8b222d889aa43f882e421910a3da839a536829e46c50ff2d899ba43f94da0c7829e0d8909e20b50ff66e90fe53659bb1f483862c58ee165ec2a21eb997966cc39a662509b2d8831e2dc9086442829e1ec9099662c7d2784509f4278f6965eca9e2d8831e5f3836165bce8e3a28be1658c5e2750594b3a487da3bb592f27e8b4a28c591727e8a3163ecc123484a2b27e8a29016ccca01657d339e8ec15f3c77e0b7412f2168a7d04ac12a008812d5f2ce7a2d08ec1559cc4a4cacc1232a50933748df22f84faf3eb90920e694d9424cf2e55a8fae2da900a0ec83ba55d94264cf829e46c8f6a442908626d882e3be8b2242451b30c78b6a0d890ff1ec95653ebcfae37a8efa55f50df2d78ec542ecad20c2509f4429085426cf6a0d842c71f282c60e1509355c8de655f50630ed8b460d550270aa82b2015500b2b08f853f0c2820d54f870f08f85112c7d61124faf55d8fab2d19e693e5c8562334f872d18b813dec88e3d9d06244190353cbce923858f1b1f18ee13c5d0624418f6d3c3cac23304f0b3128edd39cc2b60c24e4f06981f536dc9fa37b9e562f84d333728de22f84cc74248f79330cb422e04c670ad8e2e1b94c3f3858ba337d8a0f2ad8e6520bca9e2dc440301c84011efcab22d48a2d1d7cb4a20b8a2d192c14634c462703b8f9643f8f3114bcc663188a7d112ce9238b8ee1104c3ea3198ba1102cc12329413339580af3058ca5016cc12349400f00480ae102994a1d7805a3df90fe3ea8f96662992e0f58626658813266a800e6654133102994a1d7805a3df90fe02b998a004992e04c996e12486266588412670850279c91b25598f960fc83d61698cca112843a30f8c4266e8eda3048be23298caa3688aca399444b11298f202b998a004992e04c996e124840a1d7862679c805a04f8f824408fbe18781d60278fc1149c086015444b102994a112875e0168f7e43f8f9602b998a004992e04c996e12483f20f585be2e380aa658843a31199c20519e2d102c44a1d7805a3e290c64378f7e43f8faa04c996e02b998a0fc801264b83d614b99aa1b38a0e3c28cc6192854a63c996204d840a14999c22e48b9e32f8c5e66f8462115803a03485163518662304895a36888da6718d1e3a78f2d192c0c60058516114452f6658626658813265b844a19286a2283875e0168f7e43f8faa02b83f2004992e0f5875614b851e145813600598f11d7c13265b801264b856a66546d733581461648545192c13265b862665885ae004992e154805a3df90fe4029f161ee4627051844a04c83f278b8f16152444b004992e04c996e1d3999615a8e4e01640173158015016c0ae662801264b813265b8492016415b0568b1904cdebe04c42473088ec104cc246004992e665855e658824604c83f2004992e051999615d9f49091c24619282461d3844a1198625112c2461d3844a189d9963938059112c0ae66283f2004992e11b84a27c7994909ccc5e3389ede118424766a862666584660fc82720168f7e43f8faa02b998a004824614399ba04c992e1b599be))) (q (q (ReplayFast.packedGroup 6 0x5858e1658687ce82d87f23b88eea2988e8e1bb8c5e81e909218ca0933258215819c72282d56173cb962a8038f763d0960a57cc60e06881f5460c8de51291822b5a0663be8b22515964226a839a0ee8f2e2dc95024df90867a8a0920a7a0ba585909a57c60bb828a00e57d5183237944a8198efa81a8b22515964226a839a3cb8b72460950258c90865889ea280360b73879f421f38e6e3b88eea37ca0b3312996d47eca7a0e451f71c891eb3b88eea7d08e6e3a38e8a3128c162f851831f38e2e3cb872239b8e663b88eea3128c163a38caa1fc84ce1b783f242491ea47d91fa46091f226aa0ab2c89099828c7b6068836981dd96e3b748df81da0aa512a0a22b28efe23760ab81d8aca82aa0af59c8ef259b60ab81d8aca81acefe81a60a71ec836581dd44a81d9207481a0a3513a0720e694fa0a791fe480957e8269f4a5868dae1e987e21f187e6582962a068860e0da8f723dd90723f69efe37a966e1bf8e0e3929d2681fc6b6356875a17c52073bf944a8268dea237c8de599a07e26d8b2280d9205827cc8e3268be1481d57e48292065879f4a1e987c67e4831e58b5f4b8268e7a2d78ec63089e767d28ee5826ce7a2486097308a08f3328be181dd44a81da066825945659c8efe2c8839a0ee9676540937e3cb89b682360973be8ef2480944e47fa07259b839a3858f2e53e8e6e58a829e3278c86324831e3daa07a037961a1eb86f678a9f91824c44a823d6324269611822ce2e350a079821ce921e06007069a00624e60833278e6d81fc39a53f607b1f3996e3b848df0ee937910dc8de2d689260d08435512e07a5128a9e598607b2a48a86513607781b8efe3bc967181cc3ba4dd606f1cc966e81acefa59d606759a8efa59850f703790f5818d02a3e4504b3508d3e2f848fb285904a23e605f30b8839816ce923bb60572158955814c08e20f604f29e8309812c08e811cc2e21149332138931810cb5e7d4603f03184617d4df527a7603b2d69e4e0d560374278b7180cce7a80bce163b7602b0428311809cc962f8602330d90ad807c9a22dc601b05c81bd7a0c68e7a0869d805d056423601302390ad803c7ae0c79f91802ca6a2c660072ba835d800c85627a51032ab91013dec0ba1414a1b2078b2e3de8a197ffc08e21042db0a781a60b690533d790517fec13e066438729e838540ecaca7e1488b21381a6414903a2225ff72af8b817fcc6860d55fef39e8ec57facdea08550cf0a781a64335fe71f69fdd7f8cdf61ce8e657f7ce923b85fab0cb8e927ea5fdb3b88ede1e98d360da893a7f5d0563dd412f030812d7cbc912066510f36b9f2d40fccf223e4e2744388c9194ce261948da93d9de060664a53294903e222488f2ef8e050afc88e3d98a15098c2be09850533dc90524335fd301d819a00d811d7f3cab27b9494f795894e23a5fcb21589597f1df563b05fbf2ac9fbd7f0c2a21bf82e57efc34a1d75fbb020883d7edcc223485fb32378b19435c2ca4355faf2b08b79419d0867a8835d23dc81e28688f6412d04a4195fab3b789462c648872cb881e2218a197e9c296381464f0ae8055098c64e0985fa32d08b857e7cb462e15f9b2ba89357dfcc5e1185f237958d45441d10628d5eb739e8ee57a6cb3a2ab8b79796cc72223593339e8edd24cc8d624c51b319c84c21ba510f29c8e6d441df121a751032ce8b8143dc6f646c50f30b290e702f8a7d20dc83628a50d70af8055410c97633d88f624c904e4104db73738db5433cb667df50c73328d250c5c3ee0c5509b2a790992d8c08a7964a972d88a95100cc0e10050b70fb9f210dfc3ee0df4f570fb8f551afc3ea1af42730fb8271234c47e64c43e30f888d1420c48e7a6507f0f59eb50d9cb6a0d944330f68431190c3e2190463f0f8863d191c3e2191463b0f8863910ec3da10e451f0f7851d14ac3de14a45230f78521208c8062084827201882520ac80620a4a2327d8a210ffc3d60ff49372d98935287c9f62874a1727d8a150dbcb6a0db435f2da835d0dacb6a0da49432d9894124fcb6624f49332d9893124ecb6624e44070f584050fec3d60fe401f439801d41dd102435501f440901d3d3d1023d34f834408f81412d0ce4124fb74338fb53d0d0ce3d04f1343d8f1141cd0f643c4aef4418aed411d1064115013404910d40bd01242d502b4049029214d0822144f374208f353fad0c63fa4f534318f512bbd07e2bb4a5341d8a513c4d072294485340b8851007cf120075f97310843f0f6843d7e4c2a60d8cb6a0d85f8f2a78b732d88b717e2c3220e5c3960ab83851efc9fa1ef491701b8915005c3ea0055f270fa9f25192c3ee1925cb70fb9cb578bc3ee78b483b2038839211c80e2114dab2808da9098ca06098441f0f9841d117c3ea11744630fa846114ec3ee14e445b0fa8459115c3ea11544530fa845128dc9fa28d4a2f27e8a2d23ac81623a483f203883d210c80e210454b0fb854914fc3ee14f45470fb8545150c3ee15046630fc86617d9cabe) (ReplayFast.packedGroup 6 0x31c92992e3df5e7e4915d240dea2421944a3bf92d91e7e12604046a731b804200c880e476811a2328c7247142f711d83f639e8ee6332800618d9e7638a8e2229c8a6a2979ee21fa868e1a48dfa3ae8d26850863e0bd83b20998c6e39e957e662833e0f08b1a24088162329e1a32d915246d91d647391be1bf99790bdc2f6046463f00f80427b345af0fd8e7a3b9801a332800618d9e7638a8a6a35185ae18c872a1a386921fd8dfa3ae8d26236833e2c645af16b822e6d845af157822e6c3401b001863639e8ee679d87fa1fc872a1cb863e33286460068f6a849810216b9cb26f7855e74b45af16b9bca1559c05191cc2a850841d18fcec63af8b4e1a088de18f86467098572701464715a856e76d463f6f79d5215d9d2d18ecc2a10745af15a85521b59ce9006c4761209bdd001ce7a2d78ec6164957e79d8e2238a8e7a2d78ec67528b927b8840a3b0a18a3458d1a37f8ee6332a14242b854e3a780060069c4670f9c3a6e89c5e710401b18d877a3b1854e3a7801a16b9bca73a8bf611d91e516bc6b22e587526f1847646d91ba785401b18d877a741a1763e7400718d877a55f9e763888e2a39e8b5e3b19d4a2e49ee21028ec28628d163468dfe3b98cca85090ae1538e9e00685ae00199fa361851f1479c21001cd8600145231d6876672140077289c920019bb5006c6361de8b92332854e3a7863a006a1762e5851e1ac9ca20019c91147ddb277980073038005006cbf600186a63df9efa7b0801a1d99c8611d8b8e696894a351401b1488b9e18f8646006851e351894a1e786b211d8b8e696479f72185da68646a72fd891a0ff807211d9c89148c52a1488136351894a69685ce68640071d6879670a8ffa3fd9eba7be891a001852918ecb92332854e3a79a921d687961e78ffa3fd8fca7be852a148801a04d863a351894a1a99a056a4dc066eb99fb1d98f9f1ac8b97491924a7854b930fa845e0109e151e7cb9e2e5875a1e58ffa3fd8fca3e79efa191863e006851e351845625286a66ec9a061099ea91a9c6b217699f916bdd4a862854e1e785ae2e78b927039c1e1d687963fe8fca191863e09286a66a486866ff4b932e78b921539c2a76f9dae01c87662468f7e7b0845618f86b27235c2b2e78b921d687963fe9eba3f2891a00286451e7ddf27719c2a01c8c0e246a1761e75d4b1ca86221fc5c5f1d487962fd80723fe9eba24645af153859e1fc872a16b8d8a75245af1d9a18e1e58ff67be852216b85ce1159c5d863cd8a74d618b16686821fc61873bf927d860cefe468617f0139ecd85ecefe49e617785d87661d49cf585dddb21d69d0585ccf46425616f803909f2a1909d83fc62a83f616b332862e349840a3519cf62708d8673c616726f8b79858c3ce330615f1538f65856e0ca32961573bf9255040cce214f40fb04080fa0155ba71239ba5854d2864978a9a48e614f3bf9681852cefe5b761473bf9619850c02e00c9ecd80fcc5e80f530f26d899e4c3613f24e8adf2b78b7184ecee63ba8e2a65b4ae72b98f1184dcbc22f38d4584ccbaa351612f1188e2a3178eed84acb5228a61271de87820ce8541848cafa2bf87851d7cab21d7611f1f487f9846cc1214261177b38ee9844c13e071488726b88853c6ce923c6610f2c38925842c3320e241b721881b6256610718ba0fd7dbc1767db61030e6a101818e06220861032d7a1010aec2ba78461030c8835583fc3ba1fe5e1b3329e1983ecf3642c60f725289e983cc8d624e60db0a8a0d9193c2c219357cf2cf97cd83aca8e2a8949582ec3862e09ccb2978a6266e43872bf8afa1f483862d9c7d23b849df2af89de2e24a532d9884e29457cf2768b8543ecbca34950ef3318fdd43ade2a803506f82e836d41ac32e0d548fb2cb881e23e42db21382d9417ce8e3bb4f2b2be8ee12a6c7aa1469cc928ec55215b856a73e4a23157856274f487709382cd21bca9a83a42e327d886e417906a792906e3ca90ee0b8887639248f70a797ce7d74887038882d21ccb2e235888635b88f521bc9f628e8a2221c82e23d68f2a41b90fa21b487321c887e41b90ea39242db03882d983bc2a60a8941d83aca8e2aa94c1225c8ae2258a7d839cc523138a7d838e0e28378a9a2aa8aa252660e32a18a922a29499837d4c62a797a5832cc1683251e747983fd836c29e54648331649f010a4c8320a487bd427d09e512536f037936d835cc5611860d33cb9629833c77e8034de32d08ac237860cb3048ebd831ce7a3858ec23b78b5643160c318381f582fcce21504fcf3358fcd82be06a82b60bb7f5893d7ccc7027cc60b7051854181ee09a2d78e7a3b18c220cb87c678e878679d8cca0fb8a6a7b3a0732058b1981bcc32381486f21b8e497b1cdf2085544b2c88b71237c3c2237520739e87e27b18ee5378ce7a3859ee23b787e27d08e6e3b18de23728c4a82348df512920623756173229f55460cefe59948df2379182480944e47f967281c963a0e683ba03889b253e8ef281b966e)) (q (ReplayFast.packedGroup 6 0x36692495d7cc0a565cd9e36e558311680422f852070299205512c0ba3178459496c0a610f524b02a85ee48152471ca8505481cc4610e51e70b59441476ca8651251d71aa95a946ed02e3e951b73179f2546bcad239b42eb0ba8875457c0d20318959403cac60f383091b6ca7a3b78ee231786da1184fcb2678fc93fdc97626097613f2c98626a975d2e5ccca3474a2b2ad8b4e3798a29020c8aa306808221148fb2a288f92e4cc123088e5d094c25205380552a6c14615246bf0208c1a22a88411a9ccd630a858e34945af31d8c7256f400739e800643745234b992564749232142cc761be842671e40072d780060ec872e1fd42870a18a2d006d1da3bf91d1001c00639e801a7d2881679d8a6a2c68e2a29c8a5e7b88b923b9998a20380322058bce0138bb20108d26752840a142862a0468d4606f88ca27c8959142c3421fe400739e801a7d29e762ec8ee6346800681e8b95001cd1a39e801a7d29e763b080322ec800629e8a5e7b8957e142841e19d884a1a0868a1de87f61fc8b92138830e237a1523bf925649f8a9a48c450b39e801a7d2881679d8a6a2c68ec2010800638a8a722979ee255f83421fd87fa1af866e061872a1cba15a14886a66cf401b39e850a0068ff600b804a0668b5e2478ec5006c5ae83f9e7638a9ee2188a15a00645af14283ee0f9802e2ed8e7a169884a7bd450b0f983ea2ed800679d8e2a29c8a5e7b885ae3fd862a1fe83d208882322308ca21428fca2e791d63bf91cd3fdcbd22ed8e7a2d78ec60618d2516bde7638a9ee23fda15a752802e01285ae0664ff70069d4a2f48bb639e8ff634990dd3fdc01a16bce7a2d58ec679d8a6a1b0872a0d087f5006c0063f28d8a0018fca0fb83f21de83e60fa8ff616b9bbe6fb9bf26ea85ce00692153fdc3ee0fc877a55f91b646f8ff67b891d60fc800679d8a5e7488e4675b8efe1fa8cc24734ff71ea91ad16bcfca00b83ea0fc803e11d85ae128811a1cb9c6d3f2c3ee0fc877a0fa9c7275d9d7e733875617392153e7cc2630b8ebd2e7cb9e126848212b99212e7cb9e129847664e4b9f6e999251eecb563448ec51e7d91a6bc84726b445bb3da8c767a545af16b84a611d993d16bdc7211c997d148dabe6b884766cf451f2568d450bdc69e095c256198401b6fc87566ef40070018e7a3b98902332801a0fba07a151804e7d2401b18d877a7b88e7a3b99e7638a8902001801a29782f64a18bb23328d263518b56859a1850bdc2f682643e3081823625642f718d877a7b88e7a3b99e7638a89020018cca0068a5e37e8eba7b392823498d46859a179006ce7a3b98902332801a0019e7655f874e0f8863e2e5a12e0bd43e32ec8bb67d242f71489c3e1d49c39006ce7a437800679d8e2a29a8e7a3b99ee2332801a8328ca2102863e349872a2d587f61fc862e35188da79083722c6401b39e8ee6332801a1ac800618d9e7638a8e227b8957e0bd872a2e3879e349877a14787661d4a1767358e46496925e78642f739e8ee6332801a1ac800618d9e7638a8e227b8957e19183e21fd87f21a4879e37e877a349851e1d9875285d9bc685a82f5147d2464929e190f8de760018e7a3b98cca191801a1ac86362979ee255f83e21e787ea1de8cc2147a1763fd451f1ac85ba1d987526f1847614795a50f8c01a1ac9ee255f83e281e85ae16ec5ba56545af79d8e7a3b980060068cca191875216b868711d84826f645bb31d96e116bc7fa00686b20019e7638a8e2239e8ee67b8957e46d91ba5699e1a4818b42147cefe56843e30018e7a21285ae79d8ee633286460f89be674e855e72fa07a1b543e30018e7a21285ae79d8ee6332864600686b218d85ba1479c121d485561ee9bd240386d63f29eee0f88ec21a19a95147d57e11a9581006c00679d8e2a39e8ee67b8801a2408cca1478b9e1fc872a191840a76c9d4e15a9c212e7c01a240851e39e8ee6332800618d9e7638a8a6a2979ee255f879e2e7a14218f8d263e78b561ca862e1fd8d46236a1662c6915e3289e420dcc3723fe515f18d877a85d9d9e1aa8ff785296e12e7e0ca30a8b9d147ce7a3b98cca212800618d8e9e16b879e3fda0ca30a8c261479d053fdde7639e8ee6332863e18d877a0018e2a3888a6a7b88d262d58ec237f8ff685d840a328872a18b87f635188de2369e420e98b1a3fec14e06f4ff747b91f27864f9f856841e2e7dd06708855e76c4b970fb8ce285f8545240ce7a43745af1fe87f21cb88dd006ce7a437801a0019e7639e8ee633285ae240862e1918f6a12284766fe87ea6b24b930f08cc116bce7a3b98636001801a332879e16b9e76240862e19182363619c1d240de7638a8e7a3b9801a3328d4618d800629786321ca87f62e38d262d5a1660ec9e7639e8ee6006800618c872a1fd9ee266289012e3c41637e8691240ce2a3328d4618d8e2229c8a6a2978e7a55fa09a2d79ee637e8d2618f88da2c6831a0cf832a1a381be0f99e42256904a838896a2e489022e3a1812e4d2e6) (ReplayFast.packedGroup 6 0x389599098c326098604f1f187f57d2df4a7445e1306885fe07c424f0c89e120e2813e0936003232a0022315fcf7f39bf223160432979fdd797c3b20a09e5d1fbcace1fb602721581b11fbc0761fb86ee08984ca02e81217f8d0962689015417c95e259885627c4b973088b964178d1d645ce927a18785441d9162ac91057f2d04a8165efb1f1832e3a487860ec82821cb9efa1fb8146816858282f5fc33b1859e7825faf0f9868d1dac51a1da5f93105869d7d6cc7231d934d7d4cd3a83c5d83008802606f5d7b23581a60d79fd624d5c732d18aae71c5d736fa8a227305a337649cde1d69d71682da6a682855e68c5cd37349d0a760875a76d5cd375e9cfa1d49cd175ec7661d59d797d2dcde3909d1905ec81227f8a7d059c16605e80557ccca5629b83097beca5e8135ef721680d57bbc8ce2308c1a42b5ee70c983f21988bd67935ebb269899e25d93ed7a5c69e1a38da21984fc30cb8fc140fd03e81045277a7827e1495e8f2d4832e79fc2960d55e6f2729fc92dfcabe2718b7d093c2c20938055788caaa7cc4a1b2a28a1972ccaaa72c5a131ca9a113fdc9863fd4a231548a21786c86e8375e0f0a9a0a1779caaa7f048532ad9fe1202c80a2145d9f2d19e7d289cc2e2895d7f31284091b6c0ce1b642eb02d82e975dcaaa83a5d6f0548539100cac27d043d70f58401097c3ee0974be70ab8be5410cb464104b3b2ab8b390edc3b67075d4f2b1a1610ebc3ae82e5d2f2d09fad378cde23c35d230f391012f9c3a62b6494f27e8be5055cb1a055894d410c3be79b4b372358b364105ccf1a7868e3688e0572cce0e1bf8e490e0c3320e05ca3038a0c1722c80e2d49c730a58a2d71bcdea3af50df39e8ba24375be70ee9be5717c32e1f1a0850a1cb520a15be718a88016edc45e2345a5f1d28e1646b594f2d7829637f9f514b7c4e21074ba32f38bb27884b9f2c58ec5234cb9e2e888d26ed8496653482f037882d4a6c7722c652932d7881627f9299264dd3269785b273b497f25f8972264929525fd2ae25f92910a1caba0a1410f20388120438ace2304ba32e799726f9847271845232f8801a1488efa2e88be248c92dd711c4e67835a0f1399f054b7df7a00187d21f187a655f925e4b6928646882a64b7831e42752df26d899e45081864af523339e88492e8d2f238587322e892de48c8a622b48aca45e92aa26a9a0e66c91a9683cb223cb9c464a352334b78f2e4a3873238589fe01488120108a7e7d08dae63b91aa68392320b39c5b1f387f548ccb222a19232498a00e3db9ea279290862878b7209989aa26d83064aa810e4525a0f46a92de2c88f2e4a39a0e45e83ba45289b6711d09a48f5a0f0f19232452926226da16d63bc7d2560c39a1fd52332b489fe2048e1e0ad8a7d427d09e0d845232f89232148529b3a1832e2c6523300692e656083b248c839a467523348c83ba44f52330d6916e3cb927e38587324bb880e00c89fe014881201380420758a326839c46474811a186929a2b288c229f82ce1f387f23ba9e8e48c81a21ec98ed4a6d1d24a68caa31e99721f999ae1ec9231711ce161cc9c5a327811e711840e75286221f384621405c5b1cc8e6e2b2811e6849c472378d2233e878e6675a1310386221455a0f03880de4a691d22b2a081560c01a7de92e54aecdea3d5cad21cf9f41148cbe2148801a4b9873201487f61aecf2e1f38661148cbe200692e63cb8be200692e614886ba2f8927e00692e61cc804e01092321528f56480862a188913e47495821f387d2495919e06f84260689a1a683875a6844f57153851a3d58dea1a49e0e13982153d5c54e4bb8d221e38cfa73e46bb1cc87f5148cbe200692e61cc8801006c816204804e0108efe3bc92ee00187d21f1919e15292321489c4600686ba34e92c6259895606f821a0878801148cefe3bc92ee0019232010957e11887d24678e36205881234da1361ae819e068895a44f89c227292ba328929a3d587de18b85213d5d23239e880e716881e21292d51aecefe3bc92ee00187c649f87d2467831e55fa1560a992321e9836e3dd9efe717801a3d58801006cefe3bc92ee00187d2467957e85582a61f1927e0c787a60db8f723f68e0e48c8e361bc872a1ae84260065c5f17e85f217d851a109920218891d1711c816204819e06b89664b14f5748c919e01380421f887e60ee83b244f81be45b81a218386fe68d48e70518f5506cc1b22398959710cb963478cce3b74b3b2ce8a2d289ca262115c3f322a02570acc4a3368be1708cac63305c1f2d1933d6ffc3b22005bfb00880360665bf30238c267bd523f48f92422f85bef31584b6307841e00884596f7c53a14f80266ef554f06a954d20cc14620c50830f6908118ec08a18e5bbf2ea841d6ecc14614e5bab022841d6e9cc561155ba30c79f5d6cfcc1e13b9ae301f841d6afcf363e35a9722d81216a4c0ba1175a07317845567ec0c6114597f02e845964fc0ba114593b02e99233158459492c7327d64d9b)))) (q (q (q (ReplayFast.packedGroup 6 0x3888e2a3bfa27a39e8b6e0a780061e98b5a3b18d0a1ee8a9e89b9236148521b0cb9ee5006cbb2006494f33a894d0b8caa60b84873260887146cc4ea46c42bf2a282bd006cbc200648877e390963d1829e075a25e24e88864858be27b19c3e06586321fc5217499a24648548871bc8746221882e56b493b49aa246486493789e8e162a7829e59f8f727a88f5e42189362b2893a5d187ce1f88e6e32795da2ca89b67e355db576a2625c057472b28e163ba8ee23a38d46321873239b493b2b29ea24218e16069898a829893a2dc8d363a28e8e2ca8eea1f88e6e3248c8634e923d24dd67e7a8908689e8a9e24d89b62dc91da2ca8a325e649377a89086069898a24da0a62dc8b2a34e96a159fe27a385829e89797460c79e468039ba20d787a60698eea3b88e8e59f8d461c88c4a3179eda39b574726da2123be9745884c29e069835e0da8ae21e99f8e3ba908634da21189eca9e0a78efe8a2831e8a6a27a7ef9e4289a819e0d7a2937a8908626d8b7189ee29a8a281d63bfa2928a7898a89e629f7a890867e3a13e89a62930a7a2918a6e28a3bf89b68a68f767a88f424219f8e2ca977689196d58a6de468a5cefa5b562930c79fda0d7628b8979f373bf8efa5d641ef8978efe5c9a28a26b8a964258f4607b81a25a64dcf2ad8a9e3738e1264b8e660999f3524dc9ae06989358a3c0de56b628b5c980e25235fdb06981a25ae506f34d8a3d3eece9280b4aeb3ee8f7528fcee21e981a6262893a2918a3e7f68aea41b493721389358a1c98a2934a2f2d6890e28b62833178d4556ed35a03895b989fcc8639b627b26d93f189dd36203895c189ccefa503626f26181ae34ea0a60da625f3a487c68978ee589acb2a2c897ad7e4c72a7e46263037a261899c9b643d592f2ad992d07ec19607e861a1858f69898c6f60b95f9b010804e20481be2564a4f4139ea2069836a0d98a4e7e65e5330a840e34947371cd9e51809c9ca8095e5b2079e59882c08a882605b3a4832e1e19e861928a6a816607327fa07181bd40279196c9778e06e1a35d037789d021569d45897c32e065864a1e15faf0fc9fad3d4cf52408625b2818a021985e530459e51895c1ae4fd48d304a8cb223462532448906255624f40790a9892c60e0689a41801c1a65b6426309f826151cd47255f94bd5b6e006293893d5a3d68e78396d9891c1a27285e470c79e45815c8da26ea055890ce2238a9e1e3b1623f03881f52b7cb2642649373dd9ea241590862b789357cdc6f27cd622b1eca22988ec7b288dc366805c5f27bf8f75516c31e8039ba20d981a2516493b3b78ee234d87a682983662b88aea2dca01624e601f2c9a01d88ccae22dc622f38b87ce3ba622b17f851a17c613f0a5875d829cf767a89056421a13d791c1a28294bc72f19e457cfc5626c25ef730083fd073cf0a0734a270258a25481c47e48144471119ef5653c3f20fb877928dc29637f8a366535f170a987b67c5510b0a987b644284267cf6223260884e06ba221889cbba348571b26a89865c662231ec8d3a41b621f0a79e2a0d7621b02c8055885c29e0a994816efc06210153e750093d220793e55afc90e814458b02281461629bbe1504e735af81a64e54aef2bb83651c7c71e39c496f03181bd24cc96e24c6213413a005883c81e2a38b2e28561ff87f8b19882c58a849620731ba0011f5ce2e1f5a059518c1a2518620337e8dda2f85463069946187bcabe87b61ff3a499161e18cea23a61fb29a8edd87dcba63514e632048e6187ccf3e07d5d7b3cf81f1414c84e41450470688f42728503f411903d2bbdea607c4a4b18581f925ed04a3b748d72da88d6069897a75e835e2928aee3db61ef2718b797a1de860c561eb3048ca17f5c1a60d79fd683c61e738a8eed878c18219261df34188257d4c97606b9f51876c97606b836e7f59f51217c4622178c5e25961d72ec8bc2329617f2e9a17d2f1cbb62f18ca1874cbb22f08ca1873c5020058515872c0e62668c7e28661c72ed8bc632961c304fa1b955bd56e04861bf1389f0d86ec0b206f531750d80e64c561b71ca862e86761b31ca862220061af026a02186ac81e6e161a73358549868dda27ee998d867c3c2200615b3c2a159866cbaa2ee8ca5865c8b632c619304485110bdc2f61a4615704f81bd28dcb5228d95768559ffd863c45211580ce14b618b0d18b19253c15e152485b216894d43ecbae43e60431f1a0422e0559f037991951dd4761c086fe56761870cb8e921e16183068860e07c617f2ee8d1d51dd4361be947585ec85a03f88c985dc0b2046591f6479b5585bcbaa2f28e05647da8a0b5991d804c5828494c2f30ba01185ac60e5a0616738b8ee9858c59e34a45477ac81462c68e8e15161573088c2628d61532eb8bca347614b1e39489850c85a2336127051819914cc5321e160cf57aa0ce78860ff2d48b1983ac7c61fe60e32d48a35837c7c678e4f7b3de8515830c7b26e860bb5bc80e24e960a31f387f13decf7a0476087) (ReplayFast.packedGroup 6 0x8555bb3858ee9525cc567c9479b30187994c5d31656e80ea03793c54c5d31652556bb3068845576c8f221e882141fc89e20e4d9b300806a366907d4e1c54e349479b28487621e68dc5436c0d21164cbf2258cb11b2cd9e09290d9104ca621b284111d4c52a6d887521d99b0914ac7521d69b0d117ccbe14a4413104845e0338a7d366cf8e284a1dd22ac8aa5764407366840524bc1e224b93855acc03600981215a8db2a11a9ae95a4c03600981190c0c30222e812909bc24a09b568f39688ae32c567f3678641485c06648580ed0c4c6aa0c455f711b8405576cc1a32b54bb2a99e7151ccb262689f8d516c7d2001533f06981f675e52cb0f3933d4a9d90636299193b3c24a2848d9e09b8ece370482b09b8f5220a426b09282694a7d26680089f14a2c04e00c81994a0c04a00b8199499caca2b089f1238c8e2259523f85f840948acefe48a52373be956148acefa57b52176af83d547dcef255751735588efa55650833bc9711054c15215241f385c81f141bc51614180ba11843134289ec24968b9a19042530c4830a02c807a09450470c782a61eb836d093c34a093501f2fc9082208901e3e6501713c82fe0464ffb6b185526c24ed33a4a1fd2aec39a3b4428b2ae82893b4c3222d49e7d37bd60a3bf960d294c0e62944dcf1c587f536dc7ce38b8ab647d4ceb10985f5218c956257886206f4ae32b48e6510ec0aa16f84390e2c3220e24a97339853d293c9b27284a4b26ba23d291c9a280d9e0d28fce0e1be9f1528bce923b7493721f88211dbc76e78b493357f8ef25849c223308e7a2d091022779d762978b8658195fa3b7896a2738c722078d3658089322139f4d221ccea1504697778869521dcf566978ee23ba8da23059c291b9c2ca1b941ef0ec81ed185cc92321996d0d9c36a0d98a4688c41f74139ea280141ef26d81ee385812e8978b5a07d88763a78e7a55f9ee2826947280b87a61f887e63b18de60a98cca185487704b81ee07d8efa52f41f738581f639e906e80b41f738581f642191da04b8a323be94c907dc1a67a8904e29387a63ba8d365b641ef0ec812e3bf8b5a45c917652e81ee39e87ba3b18d0a51a9ece34e8a3d07bc12e3bf94ba04b8efe5358b2a262a25e523946a1ec8a4e42191da2a594c684f949d04bc1d6897835a2d682d20a781ee385812e39e957e7b88ec280b8ec61e987e21f98de634d8cca28f8616350887626d81f521dc8da79089ba7e68d3207ec03e01281bd07dc2d22db81ee04b8e7a80ba25e0a78e1655f9ee21e987e21f98b5a3b08de63b18cca34d8a3e1858d4234688de37287ba07e8f767a88f427bf9086476887606885fe88a81f6038971d21dd22a14841fb89782d20a781ee385812e55f8e7a80b9ee21e987e21f98b5a3b08de63b18cca34d8a3e1858dca2a79f5e5168ae207e8b71185c1d62db835a0728d463128e6e2b289ee26d86167a89086476a24a5ac46170da945a068969104bc35a07581ee385829e24d86167909fbe2b2819e04b8ee21e987ce1f8836a39b8f727a88c9e3d7908626d8a9e7e391da2ca95e2898970904bcb0604ba019185c9b6185483770f8e6d185c35a2db82d207b893638588da0a78b5a221831e18587a61f387e26e8909e3dd9ea23d090867e38b2a2928ede2c18db63b48ab620d8e6e37b8c5225989562ad8e6e8398a2e030887536dca325b24a4b22186161e99ba27a890867e38b2a3dd9efe3d08f723d7829e0c7909e0b481ee24d8b5a34d8d3e3508a4a2eb88360658db623781a288a4a4b3508d3e292a2464aa92a65da8dce2f84a4b48f8dce5b2461722181d62db81ee24d8e162d68ee23ba8e8a3a38d421859f8e4768b2a2928f763d08db637b88363b4e2465da4def3a38e8a89192a61484db748f88365b24a4b830a06e20d923d185c93607b8e163ba8d423b888864219ea28308a4a2d688360b48196237861636d80e23be96a136dd016425483737b8835292ce8e3a28efa48f48872a7a25e22187a61f38db62dc90864259ea23d1968e038a2460658a4a57d4db70a78ae22ca83625a7972a24ed0463dd41fb07ba02e385a25e2d690864259ea23d19f5e5a3893a485831a038904a1b881fa2958c9639b488707b8936385a25e2d68ee23ba8b163a28e8e35088862ca8b224a2928e5d38db665b88372ad883507bc9b60b4a27a39e835a0758b5a00187ba3b18d0a49988da3b48ede34d8d1a1e9829e8978efe07b9e427ef819e237836a3dd9ea27bf9086476974a88a96c507bd26689e8e7a2db835a0758b5a00187ba3b18d0a2368ed23b78d421e98ec23bf81ee6e88f763d08dda1489236891929d07bc2d2499a27a39e835a0758b5a00187ba3b18d0a2368ed23b78d423b0a25e3bf92864a081ee2f88b2237597493b4ca5e29e8a6a29c863e3b68ed23fe8965499e27a2d68e7a3b18d1a00187a60a7a25e3bf9fda0da8f767bf92663b78d3628f965a5d0a22a5ae52673bfa27a39e8b6e2d68ec634287ba38a8e2249992ca1485267)) (q (ReplayFast.packedGroup 6 0x6a449177c19b1a01b8dc11d8c54e7c2444309d9b1209b886a5b69ab61199b0a15c9afe13884b66409ada01980a656596da6ad9b0a15c9afe1399b1a12d9ada31082766c484e2640846641d9b250c4c06e1d842775b69ab61538c3609d99026cf92de0c442771109b065b69ab61539eca119826e21a82766c9868a19d9a826c29b0201782d615c824a6bf84b66b680a642a44435b69ab61539eca1378d7509dd6da6ad854e7b282766b684b613083132459afd09dcbfa5b69ab61539eca119826e21a80a609d9a8201782d603c8f3a40b9b0a15c9afe1399b1a39084410a2c24a0c442772fe96da6ad854e7b2846609b886a19c9b0a6c085721aa9afe1399b1a3908c4246e9f9509bd6da6ad82766408d7655d846613984b61379b1a6b69b062fa8c425829b1230d809a2118a0a09b9b26390828a19c9b0a6c08eb21aa8dc64968a2742890d10a2c09a30d826e6c98e422119f122d2828a6a0992e0b58f92527426f0268c362118a0a28986766a09b0201782d6092826e0c48f49582cd765b69ab655d84e66c684b66b68c4209d990202984de6c18466019887e6c290766c995971a286766a09b020b5824a42ac0f20c48f3141dc87e2fa8e423ac82123209a8242a867241d95966c055775b69ab615395767c19b1955dc27664096da6ad854e7b29b1233c887e55d868a6c9867e6c29b063ac84b23af95c555dc27664096da6ad854e7b29b1221f806635d8dc26a050230298c42123843d370deca6c48bfe7c39b262848762408841a6c28eb23718dc23908d9e6c186666c04d776bf85726c2491735d9b1909dd6da6ad854e6cf9b1a09d8d766bf42775b69ab6153807e4b784e230c8c366c99b1208996b204a819a0b4828223b9a82245806e28482750bcc0b60bc81193e4c90e5824c0b6ad9ad61599ac51d9cc0a21f84a61d98f8a3e4841a40b8dba2e68c81210c08e210957642b561758596db15d9f3d585db1e1579b714b7c07e4b7560b2209b15580cc8283e80f146ed1ba3204ffb3d49b5e3919b953d4ce3e38e9b513a0cbca34b4ceb3a0960233a85563fe42773d48275581c54e34a56033a09afe6ad856a6c24e83580854e57f808a30a819a6008d2a3498b5e3a09e05580c54e022819a57f863a580835258285566019605582c54e18e980a581de063339e51580c54e022819a0ca95fe7a78d2957fd5fe5809b1e1559b71580c5721569b0957fdafe6cc85666ca55fb284806e1b24e272b28e251c9caca387872682055831938a7d53dcb0680b547761a98661aa9829194ce7e19443a303d9f6d0e0ce167f742af0ab83a20e0544779189a280d45331038531500cdea3af89225b1961608553ff0a59ead4dac81e3409b8925ec7322b28e167d08e6e37c8dd21858979439c3c21fe50cf0f091012fcc3f20fa86dd24dcbf224d505773d9c921749a6540fd8f221f9a7540dc456681a1e533adafe6ca855e6ae4ae73048d1d250cf764158f722da884e06b8ae6250473f1818ce909ec2aa09e873d40ccdea1cc9c6e5b1a0c50adc3b20ad4a1b0ac90e524ccba688947673029bbd1acc76617386b259e48eb795894623a44f358283c2707944613c9f662cf95fa2a997ce2e08b864da8ac225a89be038960e5808c722139f4640c9ea241390ce0eb94f513cd5fe70794463ea960e2aa89324da89a64ff96122d091027fd960657e8b2e31c881e0388a1a13c9e5a0998dae40f90354ffcfaa3bc960d4fec44a2a581023b74a234fe8a3a2889cad4fedbda705855a6f147ef2ad8b4e31342b70ad872e7b59e5e29787ed4fac0de2a49e2a6e853db0a09e5e86f868d4f1cef25b453af1f087ca19851fb39191f94e6c49e1219bad4e2cc4a33285214d6dc8e11b9c0d095c7c655f82554cbce7a85651fb38f9dd914cc622684850602ea12d0cdc0560cd8531266c7ce38b8a7e209cb063b844f326682bf20782bd0bec3a27d842130178bee21f8a12209a24e320407b0be807a13c821285d439f39e8b5e0c8839e3308a562978a623b78156229438f0e387c600191fa50051331f095810e3c38e4fe8b464e2838e4fe83c20e393fa44c939a752935a0eb932e4eb87b24b28b8279a9ff62e18a562978a624ff93c64c5812a32f8c7e66b539b0e393fa0eb932e4eb92ca0c791321f3939a4f69e6a86c93fe4d6947638391094f6c38e0f093f944cc38e4fe8f8644c93ea4f653732d0937144cd1fa44c94014fac38e4fe8a5e47e94022d088ee4dcce7a5f29ebe64c51fb47e8ef24ff51fb0e3900a4fe438f3be8efe5009f7a4ff424f1f4839a0c883860d5828e09342531f483a60ab83960e399ba29782511dace761e3876944ddfb22f850bb2809049409c3b242e818e05b902542ec2821cfc73e42e4c4f3b082163998c4e7d542df0a886fe0b74b9f2d78b9d44cd38a47e8d3639e8b5e44d9132516a07a826957e0018ec61ee932e4eb939a1e98d1a4dc851a1808dda41293ea06ba01641151fb39e913244d8b5e89099313bbd1fa3bb56c737c8c12) (ReplayFast.packedGroup 6 0x2d891da4219ea280396221f38ee22c596120b18876319425381a8f2e58c8b2228289b6094950247690867a89e465844253385920e4848b621f482522d994562378ae27e3838a1ff9642425819e17e8f4629242c751588de42682c654045f309e85f259a87ba28c96751eecefe05345f30539f7a8268dfe460450b2c98a45053c27a59c945a05342570198935053c27a59c9f7a09e967239e814e3b887a63b7966e53e8b6255f8dee586881a17c964a0958f6a681932e14245f309e967239e884a5988a8e55f961a38382a634d893e58a831e48091fe2d88b561ee8ec63b08cf23328dda880904a4e28c5e59581ae0db8f723dd89423f69efe432963a28f8f6a2839376183898e36585f239186b61d69a4d283c62e864481b59b827a59c8e7a21296622a3957e5868e0e53e82a637b814e3b887a63b78d3624f962a0c7920247f8b62067a03e0db8f723f68a3e3da82565928b561ee8ec63b08dda412938a59581ca250862e8649639095c27a59c957e58682a639e8ee21e98ede24f962a0c7920247f8b6223ba1da5958d4234fa2023af90c643e9f920958b8d053d66e24f962a53e831e09e967239e920247f8a5e29e8a6a29c8e2e38a8e2258687ae0a9800637b8eda21296622839e1e053a0991cdc3c680a414f53e82a6592a1da5958b2e2a3920247f8dae8808eba3c18cd22558966067814e0db8f6e3dc9e4a41c8fda2878a168838a3e099881a58e8f6a1cd89ca513a1ba8819cb1283d62a0c7920247f8ebe3b1a2022bd8b5633b964a75ba1da259965524fc27a81e967109ece9e82b8efa09e467b01080520b3817909ece1609e8b6219e8a0e24f93762ba88de1ae4aeb2d8867a7d08aca58e8e162839f2a085827a51384f23da80ea2378f2e732962a53e87b22ba86f671696192bacf6a2d88aea315845611687ce02e99852bac4f22d88aea109961a305c7ce1bb4aeb7208ea671d493f13c827a5138b6219e82167d08aca58e893e0758e1628386322378f2e1ff8aea58a493f48091fe32590e22baa0d119ec4f209e944e19e937648091fe3858b62183893e58e8aca2b88e6e3b88c8632787ce3da845618c961a10986f6713493f13c827a513867a4dd8c163cb962a48091fe3858aea3b88e8e24f9656350909124fc9b213c8d3621381aa24f905a3d18a4d305c67a4dd827a51384f248091fe3858b6256ea02e28b962a2b8963a2bac7a626c87d253e831e8919ea67d74ae33858aca1858e6d214d99265685e2639467b37d827a2d888de1fd827a37d88de2d8867a3da86bb18b880119ec7ce58686ba2ee8f2e14f962a09e8df6237944e13c8e9e2d886f61099fb6214a02e2be8b160618356592867a33d9a31214cc4a3179c7a35b9c7d1aec4f248091fe38586ba3da8df2374996e80b8ee21828d3641287a61f487ce3cb965653e961a58a81ae1098aea41146bb18b827a3858b622008852237427b3be90e62d88e1646b91fe4808ae230590e209e93da1ae50ef4e699451aecb626ff427b37486ba0ec8279439ce9e82b50e338595ba82c8ee1434dc5268e85d272b50b368194f68634b631cc8b6120fc42670d9c521d69c491b1c6c66814097025883d40bca9e36ec2a28984b632d88dba1ca8f6a40b8c7659b50777c590ee7834b633bf8b613f7c4566818c623ba4b631c5961e40b8b621ca8f6a81a8d8a0018f4a58387de6b74cc73f78cc6411502f36ea0ae1c58dba40b872a3da80061f78dee4cb8f4a109860a718502f851961d3d2c4566818e2a64c4dbb2d8872a3da83b62d18f867fd8b8636e968e16e8f4a5f3812a41d902e42acef25155077514902f4db99193d2d1024068b467fd8f9216e8b860ed8f6a8148f4a3bc945259380ea35c501b5998ef259a4f9358f8ef25904f4b86a96513b3d61e3bc962136ecb622d18b8636e8dc32d189127fb4dbb3e18a5e4dc4d7320799b608a8129340c81e66d4b630f08b6235c8d0235dc7e20014d730ec94523bd944d340c3b25154bfb26890f52d8cb621f8800681a4b631ca87161fa87e23da86f243983ba0e6966e586937653e8aaa0a88e0e8988dee3d68fd27c54b4b06981f687c4917037831e887482b2c98b711d8ccca7ed426f21881c9002d6da0028cf230241433069ffd002c26e002855a159854e6d99b2a7b284e66db814235c9b69050c08a08d890e808819a2d88b5205083551c3ca122ff824a3b38d0220a44431d3866109dcfea1c3426f2ff800a15685665b68cf21538c0a6ca808a09b846613784e213984b66d199126db9aea019887e0298c4209d85d2678813e081819a23b89364068d0640a90a242c8f3a4968c821bf80f109dc87e0198cfe407426f33c96da302800a159854e7c18d6e6db400b5b6854e6ad826e21a82766c4800a6c19b0a15c9afe137891619f9a81002d6da6ad826e21a82766c48bfe11087626c9854e6c2808a7c185723ac841e6c69afe2e98e422459a8219c9b023678dba43490e24289ec23419eea6b68cfe208800a019967e64086a2))) (q (q (ReplayFast.packedGroup 6 0x2ec8b6e1484a4b2d983b60f0805230281ee00c804e01091762929f664a883ae46897ce450811e07080e206998e1292cc0a0148c664b683c22d192f207b8bce2ec92be3478cf62039ff687492a2292881e3569df52e8c3d2440481b36c92d50e5c7d20e541270a793e9014cac20148c0a2f58bb22d183c23199ff687481262068e063fe8f526e5481b0f08b467fd8dc2014881a3918ba23d4c72a31c8c764714ba30d681ee203803201380424379b4a070811e677990e069887e44a481b3028dc20f08b467fda1d20d681ee013804243781c267b81a606b9121049cb460f08b867fd80320108dae38e8f521ca8126646881a3af89122e889e5206cef245e92aa03a91e1014cc0a0ec874e2f580522ec82b61988282797881a2d78e7a7f09e0a4b7872e7a542b71f382b50e2c7d20e24f570e6a11d3c8dcf272e856a6f34dc33c883ae35ccd723bc91a935ccc0a3c883c22d181ee00c804e0109d4e4539ff6462a1d231c8d7286d9116070811e03898f606a918535cc3c22d19ff64628c722e19d4e4538c66465880e45f80ea35c8dc24634f233c88efe4674f2366c8a7a1f4a1363ba4ecf34e99f537bcb5e7fc4dcf2d19ff533bcab284a4caf0a5a0e1245caaa1c08915325c0ea66d4c8703a991931fc31e8884c672ab9c89311caca1d1a0810e4c1c60e4452b6d8852a6ce4c0b4028b65235c29e2354377385837605e482b25c88290dddee20dd8f0d2e3cb460cba0710b8c33281c41ef0b881ee81e92d107bc1ee4b38b8e3bd92c52e3c2e22dcc3c21ae42e32dc92d207b92ce3bd92c60b883ae464481b2038bd61cb82860a086950b8cb724b481ee4b3880e71c92c236c8bd62ec8e062d183c2206924e0a98b6a383805219880322f080420ed91667fd86fe4a582e209986961ca91ca32b812631f80ea6734b7307b92ce206924e38392722dc92c67538b4245986fe0a883ae001919248987a60c79ba244283c23dc91ca7fd8f5e86d929652e912d2dccb6e07b92ce2b0cbce006481b206957e4b4481b20692c607b8ef64b3481b1f3881905ecac205e41ef07b8b7126bd61630241ef1cc81ee63b919125fc7d21fd41ef1d3900a4b1873228c92c22f580520c78e1607b924e19887ae25f8f560ec93da200497f49382a60d6867a2b2909e4a5897e26b818644b41ef40292c628c92c22c88a861cc87ce1fd83ba44b81ee4ab94464894b733cb92712d9cbd62f78bb22f38bc2148410f25a810e25f4b632c18a7d07cc1f22dc4b4b68b8e466894b372d08b792a9cf0663e4a4b213881e2cd4a0f0618d2924fd902642875a644493b24e942a038958524ec0de039945d0f6c3da3118f2123fd92a11f9bad237c5028358515222c93a78341cf39e81cd20ecb1a23f8f65194cdda194481b0f08dcd1cdc7ce38b87222b88ee11aecb4681045bb0388aa20a7888a39186b9053caa655c4097292893e206814e2d8809659d85ba4de83d25f38d2a7e0964d16ec81a025814e0eb94fe29285ba2cf92ca237945226f965a1ae9e3658f46bb069829e26c905252e45bb206809624f9676292814e2d88d2a5938cf60f09b5513cca5e3e140970538b6e13c8096042cabe3e1409724f814e0eb8a0e0258b4a0688a4a2068f9204290aa0a794ba3d88f42293410b206893e3e4814e2928b620f392ca7488b3e4068b662078839025c93e206814e2d883d25f389de4408b663e4901a20786ba42a8ac64b28afa0258cb23c2862e04287361b69e91025cb6205383d25f389de44080964b28afa2b18a4a2069da216e862e04287361b68511025c0967ee83051aec81a24f814e0f489de3e4910240697ce2d9881e2928b621ae8f6a32c85ba03aa1a11aec14e0f48b621ae483b6d2a05e20e8c1a3fe4a4b05383c22924b4b3bc937d292c14e0eb893e2068b6e2e394fe3198a5e2af8ac63c68f92514962e0c78a4a13c87b20949d9e4de42530a781a2094836d292c81a2e3814e3198ac6514893e2af8f920eb94fe29285fa2db8b625968982321961e1bd8f6a18b937a13c80e234e8b49321ca62297957a1f3a1661bb8e8e8a04c673e1814d2e3c93e2068b622e39c5a3b34b8f053893e1bf83b642a4b673bc96512baca5e3b74a4b05383c22d88801291cb3e4b24a0f3bc9501282ce4667b4943332a1f643148df0539e9a2378b8524fc14e39e8b423e183c28268a5e2e18ec664c8c2224490c524ddc7a69585d273648770fa83e6141484b0de81c9206d00a05347ff22d89f11eec4da64e45f36bc84a26ac42c70ee880109edc461a442537a98a4d053c14e3bf8252516827a40c94fd09ec14e3bf82520b1827a7de8ded0b1d57e7de961d09ec5f2094814e3bfa09a39e8b5e3b18c220a980061e9a07a2a1a26e09e91f247b962e589a032372904909ec2a600187a60c7909e26789b67de964e0619379094c14e17c827a48392122d8a06a38582524df82c654087d20ea9cca47a42c70b1a06a483921226189aa597897a59042c781a8f2e58c8e1648392122c88a0a) (ReplayFast.packedGroup 5 0x2d08e7a81c880e0cf8b3920acb662039df22dd8f85073cb66006880e00c804220a8f0e2d08cc2708923a2df8aae0738b86456921e48b89ce31c881e448811e03899b520ad2421e58faa2d9481b31c99191e5cef248e44431c287961a88441071c13e082894a03181c51e6c06e1e6441329e84111f6c5ca24b47d7019901d07bc07207b42df2aa82dd18ecc0657e45bb2c98bf9163ce2e4fe44472ff95d90f3c23a40543cb1638fcd0ccccca63e41ff07fa1c10c0c4fe0c0431330183110bec8160cc42cb0b282f90efc59668343931688639057c15e22143672fc8dbd0d6e08a88b433b0ce99150ccdf9a00642fb03f84450b8ce1a31591ad0b6cf3e3d09ea242383650abc2d603c42872d68b5242b41ef303a0620f541d34c3931a26994a9070c1c26be85b66b641c317085aa6c841bb2eb9f71069c7c206ea109067c81a4bb410f1039e81006cb661f58019014ca5e64c401b067835a0438e3601481ee01380420a18266006926a8748aa22608c722d982ae070912606982da07499ed0abd26a2a8884e0f48ba25f3927621c926d006c10e2f3810a00642870438bce0068052067810e38d81ee2038b3a49d8b460ed8f860f091622af8b8649aa1d225a8c726e185ba2079126061926d074c3ce458419f067805207482860eb927d0a1c19e07dc39a78041d3067810e3bd8052074945a4a341d31f0833201380427809fe60ea8a7a0e4419f35c810f043900a36c810e0148f2e49f410f043818607d410f0b881f6014928604392e606782fa468419f07d83ca07b80524a1923a0678bce0138bc2010835a0748d463b3410f014928607d82e24af880e04382fa0a192da476908641387d9067c19e06b82ae46842e34af80524a181f60ef92e60ee917607b8a9e20a9086413897201492860b887db46881ee7d492390b8c7c255aa10a06782e234d99490efd2be2038bce2ec929206083be41092f2319920a34b92a24da92d907dc1f601492861f5ce922e341f745081ee07d81aa48e41f7013804207181f50b8d2924bc8b2a7e3908641382e107dc1f6468914229291764b981ee26280524a192924bc8b2a7e3908641387d634d82e383c92be2d68e920b847d70cc8e921f68eed07dca4a07b80524a192e645091760cb898a3a4a0722c79f8e42181f68a18d361f5925e1ed9239292c0527be9285014cc0a0148a4a370945a4684dc3302805229281ee2d78db24b983c27539ff645d92a20a78c7e48e4db32f38bd62f78bc2)) (q (ReplayFast.packedGroup 2 0x2d9801a2038b4239ea0720c6833e3859d2e0dd8a2a7b8817a271918648b87a60a6921e2cb8a8a0d8881e3db9e4a2858dae35d84010cfcb660738bc22ec923a0cf922e2138b362af921e328899620a484f073923a0cf922e2d9801a2f08bb225a89c64878ca220acc7220788290cfcb66) (ReplayFast.packedGroup 1 0xa6ce72068a255073d04a80c417b0068b6605e922226f8b3e2e1801a2d9817a48889be2049e6608083ae0be417b05e9242302879505ec1ce))))) (ReplayFast.packedGroup 0 0x33f0cf9d6235b9d650cfcd4e3569d5d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,129726),(2,22859012653),(3,14317711826952),(4,14315832778760),(5,31320526479),(6,105667),(7,7154040715702963204),(20,66444505),(22,16455825725612),(30,12736898866825),(32,31328406153),(37,88108),(43,17075374771368),(62,3500750622851404937),(64,32126884011),(66,115401),(67,2328765536669722301076),(73,785105595571998831121),(74,13766483845257),(75,7223873141223953),(76,16867604918952),(78,17349448419500),(80,31326310597),(83,9856644067895313),(84,31455794831),(85,4512023838823888015),(86,8811239545853579),(87,53303467),(89,6837678436328070),(94,99886),(95,3699788614818141318),(103,4547524318470662752),(105,14250072424081),(108,14321486209675),(109,14321487258247),(110,33349817000),(112,8385585190298159),(113,32132910735),(114,27690344591),(115,4566420392318436514),(116,7895338560037400),(123,2678969353654309),(124,1750639675715887630),(125,95903),(126,21918982287),(127,41492105),(132,1108916030425909963273),(133,33484296376),(145,17419644291804),(147,50939039),(148,1317235756244677137),(149,22279223282185),(151,48849579),(152,93843),(154,18973426985476),(155,4294759097229713034),(156,16448427742887),(157,14046818465239064),(158,2254708166550431815842),(161,30659676804),(162,7009610039469812233),(164,55939717),(166,8880637338467855),(171,2436269262683152583684),(173,93849),(174,25543392915),(175,1071787896534285455880),(177,48324753),(178,13837221043335),(182,9612010123181582),(183,19257708261908),(184,17142202322585),(186,12528190827145),(188,6520674013221508),(189,8601641915870372),(190,27968486544),(192,16040811896969),(193,12665898739848),(196,22280832846357),(197,15146515781258),(204,17349448422060),(205,1182384384219665763208324),(206,15146520508043),(207,16386971754544),(214,15695874715298),(215,19657937923086),(216,19662099985430),(217,586227236880787430946968708),(218,19662099983374),(219,10066995192540174),(220,11084677324422),(223,31858448555),(224,65371323),(225,58015903),(226,42024590),(227,28491950096),(228,62214309),(229,41759897),(231,34016172191),(232,7085412149961353),(235,115359),(237,115353),(239,61170341),(242,33885083301),(243,6521293828852868),(245,20075359784997),(246,7335878853892539431),(248,14252095660689),(254,20072003291652),(255,20079520534565),(257,2003119425784651268),(258,17074301029544),(260,8106861544951447),(262,204661),(263,15691170269828),(268,10347922430381574),(269,8282786502117537),(270,10351221367918095),(271,10351222039006726),(272,391944566591926617823349332008),(273,11407237869474308),(274,95927),(276,24471752326),(277,30917873831),(278,30914203270),(279,10492441101620746),(280,30917873286),(316,126689),(322,1750498178957590033),(327,4313690220284972174),(328,8530729333014690),(329,4564479745154684038),(330,6697285622725691),(331,15903245291158),(332,4511775483139545769),(334,25009673866),(335,31455795371),(336,31452124810),(337,7755017959331482),(338,31455794826),(351,23801450149),(354,44912805),(355,48060587),(363,7895065823597152),(366,3418182885061137),(380,4185192351450550822),(389,8848419869525154),(393,5316783586016496644),(398,8536936703509),(399,33213237383),(400,21043474884114),(401,8706857874051237),(402,62740651),(403,6836922120737924),(404,66447031),(407,32936921749),(408,16655125669522),(414,8670225161075864),(417,6203733590430247),(421,4548370807283344532),(425,31863166629),(428,6556808622396967),(430,59078304),(431,31326309001),(432,17211733940890),(433,16449639108775),(434,2237908869945502212),(437,62223531),(438,65621655),(439,13081444705446),(440,8811239547181722),(441,8668436978558087),(451,1081100528981955848708),(455,14868010840724),(457,33472999081),(461,17138178420386),(463,2787442124183145030158),(468,13079559566899),(471,28642218644),(472,17350254254764),(473,2238015594116172297),(474,5660923447027194394),(475,16449637537418),(478,25550480554),(479,147225),(486,4371124198607381),(487,4185192351471292457),(494,61165193),(495,28641167508),(501,1894190812849786377),(502,7257891174375951),(507,2338007311236588990626),(511,8213379964543113),(514,14256690570497542),(518,8173787726254600),(520,11406618723912196),(521,64595646),(523,896327230841352891409),(524,121515),(525,1178142571488059790021282),(526,2309813579989415174276),(527,842207615721697510972969),(528,16798207543956),(529,15696547383940),(530,14181890072719),(532,2198483185216870440456),(534,16933632420999),(535,7297070828166278),(536,4294759446736347274),(539,15421656855129),(541,15967660888739),(546,1443724125808636433),(547,8883537140631764),(548,8671395410446998),(549,8671395412546198),(550,4439754863674731657),(553,21516594318),(554,8741766837915785),(561,15970888681608),(564,1172994738615584632676393),(565,1126911498020117295633),(567,3321064998818615430),(568,16386830994574),(569,31455797931),(570,2208356487588320457866),(573,1587452352362197524),(574,4088820295309897),(575,2996169743511343652),(576,129772),(581,2181820919266419214),(582,20079520532996),(584,66450676),(588,33885114028),(589,2143142954645827121199),(590,7048439703020041),(591,6274522053375496),(592,16455818647724),(595,53310635),(603,11497396838026),(606,17138985567394),(607,48316575),(612,3537026258733922351),(614,29043027606),(619,16240656597037),(631,30251761809),(642,8173788531552782),(643,33885083793),(646,8670227166728839),(647,11970670340647444),(648,8315629300906029),(649,191271),(650,34022468292),(651,64609467),(652,127701),(653,34013026464),(654,16240626391589),(655,10915477798539807),(657,59087513),(659,9575172044759566),(660,285798432680011037745097745),(677,33737496747),(678,61437099),(681,4547983161795631258),(686,109215),(688,58820217),(694,25140739734),(695,1750216704517750297),(696,8848415572717730),(697,17349179200204),(698,65658073),(699,1443336614530523662),(722,4185826080065868814),(728,17281662946454),(732,115387),(740,17144229513944),(741,8883399703238846),(743,66443419),(744,59091601),(753,8739492913825416),(761,49102489),(764,25549696675),(773,16929735396502),(779,32939022533),(783,65383096),(785,33484804777),(787,1197059743353617554960546),(799,2784589848002070),(801,4184979313560670745),(805,2143357926889411858969),(811,64072388),(812,33347178664),(813,8739490763428382),(815,4476242225764061334),(816,34016178336),(817,21379690544654),(826,7189729393057837),(827,32805065412),(832,2143357926891024847368),(833,207685),(842,33885100204),(844,4566420599288202402),(861,66417313),(870,2111524679241976341),(874,17212950832818),(877,17139789033122),(878,9857678891561489),(883,59085472),(888,17419506910370),(891,17418959536282),(905,8776878597959816),(915,4902736579635454472),(920,7085755747341444),(928,8883192468707500),(933,8847113526539938),(934,2125489689979423114394),(943,66447596),(948,3970570573867218586),(961,16318114931866),(962,65655527),(963,34022474400),(964,7588219999861902358),(965,174879),(966,126139),(967,207637),(968,3753199043803634218),(969,17074569463976),(970,64600766),(971,127675),(973,207625),(976,217873),(977,221969),(978,34004881575),(979,201493),(981,90271),(983,215833),(985,4511354647745732740),(986,23129511976),(990,1097437019286539520254084),(992,201509),(993,115416),(997,8177645703238280),(999,66439877),(1003,66447547),(1005,217901),(1006,65395899),(1008,29577003161),(1009,8777846443307177),(1010,14183645102673),(1012,211767),(1013,20150927780904),(1014,215863),(1015,25549164711),(1018,204601),(1021,15420595675727),(1023,204605),(1026,127713),(1027,15486618512532),(1028,208769),(1032,20217633197577),(1033,17137233380505),(1034,208709),(1035,9858297366852113),(1037,17205418348711),(1038,33481134776),(1039,1921997211314451157518),(1042,8531072656442530),(1045,4185333223974271023),(1047,4295322396969738382),(1048,30239437460),(1049,24262142864398),(1050,29577003156),(1051,4187445528637821604),(1052,215929),(1053,2127673134846066193),(1054,16455287541928),(1055,8213655246444741),(1056,8881879388569654),(1060,8777776389260450),(1062,1750639123141246489),(1063,1750392832935080982),(1064,199463),(1068,17140188532903),(1069,12806295212199),(1070,8424761344230562),(1071,28506688165),(1072,8881877515522064),(1073,16455824414892),(1074,217969),(1075,115413),(1076,3176526907431739439),(1077,6838365632402564),(1078,30922330279),(1080,8776950940794018),(1082,812721562863855217672),(1083,2996169743513440806),(1084,8670227174593159),(1085,1750639122602799633),(1087,8777913827689634),(1088,59091616),(1089,8600133716504724),(1090,2127673134846066202),(1091,11979542804607061),(1100,49115295),(1101,605607847986775398770361498),(1111,14321487269511),(1116,8883534302867486),(1132,4439752590419635349),(1133,32122162831),(1141,2327574293319519064103),(1142,47270111824),(1145,2327321528790430001673),(1149,8881876167344158),(1150,16798722586681),(1153,10351839844781577),(1157,665327331016819347974),(1158,12531010440324),(1162,17350638223912),(1164,129749),(1165,8883525434524190),(1167,8883536067401896),(1169,15966585310372),(1170,34022485208),(1177,17140329846928),(1184,27425588880),(1186,27431622800),(1190,4511354647482300075),(1191,2300806873320189403272),(1193,15966582935560),(1198,66450073),(1202,59095193),(1207,15691842407049),(1221,3826100923738925065),(1226,16317849112744),(1227,34022216360),(1231,3875789103709713),(1238,3752846776486359593),(1249,16317982808109),(1254,5851883828957705),(1259,16655795961490),(1264,14183645126737),(1265,17347404677166),(1273,2328115997146575047184),(1279,64073941),(1280,8918783374742178),(1285,3716535675418321423),(1289,6128983214411520585),(1297,896327513761860304401),(1298,32122162825),(1302,129695),(1304,7258430177813007),(1308,24202295128593),(1309,3807524265697766960),(1317,31316856463),(1326,9856648229432337),(1334,34021161115),(1363,2328006287038678049295),(1369,16455825723560),(1370,33200881823),(1371,445679537688322351061863556),(1375,129719),(1376,1163698193149439382459524),(1383,4184979313552273937),(1390,65395902),(1404,9575653082669576),(1405,10280716258265604),(1407,16241463476269),(1408,290638987776135951605304324),(1409,33885100077),(1443,16040818209448),(1444,11565311006345),(1448,6203878411358757),(1454,16040144767620),(1455,28509049029),(1457,33482459832),(1478,7261749535613498),(1495,13097123768985125),(1522,66447585),(1523,30252810385),(1524,66450140),(1595,94367),(1607,4257882987718301721),(1608,31316856454),(1612,66448622),(1615,24471752329),(1619,49903267),(1624,4293623424367744527),(1627,17279518606498),(1630,1749476389053805076),(1631,30914203273),(1634,128159),(1644,81558),(1647,34021172956),(1648,17212541867162),(1649,93855),(1662,24471752335),(1665,32125833383),(1666,4257390680574286350),(1668,31183950472),(1676,4257884227614307896),(1701,4204719950711295108),(1719,3176385745946435113),(1720,15691170269833),(1743,31317904009),(1768,19662107328025),(1769,31320527015),(1770,30646816933),(1772,48847019),(1773,1097713684418779420888105),(1783,12804953034917),(1785,48323217),(1787,16035439791781),(1788,62236869),(1790,27425579143),(1802,4530145099213014178),(1807,4494115958587740834),(1808,17350387943628),(1814,48328352),(1815,95922),(1836,13237654558633497),(1837,33733826186),(1842,56967327),(1843,4548369845210663060),(1844,8316592448919611),(1856,4403828865601927213),(1874,49896105),(1875,66437785),(1883,25009673871),(1884,4257602202076471341),(1887,17074570515112),(1888,21244223109),(1895,59088529),(1913,19257708261896),(1921,33612211339),(1923,19661164658193),(1924,9575653086346769),(1925,4566173758381447842),(1926,8741145934869076),(1927,4566173758384342178),(1928,9859944751049745),(1929,17075374771400),(1931,32126883466),(1932,30255718605),(1933,59087561),(1934,62487739),(1935,16383207117454),(1936,27836912270),(1937,19661701529105),(1938,213845),(1939,13353362459780),(1940,16317976498853),(1941,16455553885338),(1943,78472),(1944,32138435755),(1946,33479309472),(1947,14252096430734),(1949,66448574),(1950,17209454072986),(1953,8811239537989274),(1954,17209454057099),(1955,55932576),(1957,6556962062936210),(1959,33999107220),(1960,211743),(1962,10351220562611727),(1964,27295045803),(1965,66444478),(1966,15420849431117),(1968,199475),(1969,33481149112),(1970,26486067365),(1971,17005177570466),(1972,16452047937679),(1975,4184979313560662545),(1976,66450110),(1979,1996074744839839223940),(1980,13081841052814),(1981,20080728494117),(1982,95897),(1983,217903),(1984,31854777994),(1985,31317905573),(1986,32928518309),(1987,32929829029),(1989,5588619149530911263),(1990,34022742221),(1991,65663678),(1992,8424899991936154),(1993,30914203279),(1994,33484271767),(1995,8353081678959748),(1996,14524547674772),(1997,17350642942522),(1998,17205419664531),(2000,33484288184),(2002,2254762350482360162346),(2005,8918925657080994),(2006,7048438648984080),(2010,8670227180917398),(2013,11565311005318),(2014,129785),(2015,32125832838),(2017,33481142456),(2018,49888921),(2019,24202299088921),(2023,59089056),(2024,34016174240),(2025,8883537143515285),(2026,8670502059351739),(2027,48318100),(2029,17350253728940),(2033,4566243645827679394),(2034,2273317041793425569442),(2035,8917963847602824),(2036,7191378926837897),(2037,1016014860795746200593),(2038,8739896604500495),(2039,64584891),(2040,12426759483957768),(2042,34022478008),(2043,66443484),(2044,16865848279194),(2045,30256763552),(2046,14041896525444),(2050,17213078738074),(2051,38401764895),(2052,14042574692484),(2055,24202298038801),(2057,27835835019),(2059,65663726),(2060,66450158),(2062,3699788616697973892),(2063,32125832847),(2064,30256756384),(2065,16864778488452),(2066,32939020485),(2067,49115296),(2068,28507738309),(2069,31998188233),(2070,29577803436),(2073,17140191686306),(2076,33612203674),(2077,8671741699261602),(2078,129723),(2079,100792313205839156148804722414595086),(2081,1847958942590418821641),(2083,4367909821669803170),(2084,17143958958249),(2085,4422058708693517474),(2086,129780),(2087,4367733621030212258),(2088,48328368),(2090,1750392832536624665),(2093,61429931),(2094,2327899046457281884681),(2095,32123213450),(2098,66441957),(2099,160001680983323423639778745396241),(2102,8738252460667415),(2103,122043),(2105,16042699105430),(2106,49111200),(2107,8736602387934743),(2109,8424486197076111),(2111,17208512713882),(2112,66403988),(2113,49894033),(2115,8847524773337796),(2116,27686674054),(2117,8389991567293602),(2118,4277481785309874312),(2119,46219423),(2120,29712021162),(2121,14041903603844),(2124,32138447566),(2126,16385888058530),(2128,8177645701632135),(2130,2069391371005626440216),(2131,15417622162478),(2132,33886689996),(2133,21244223110),(2135,4511354647738386477),(2136,33885100209),(2137,62487735),(2138,7893819191747089),(2139,17350658479828),(2141,5921439236297348),(2142,8177644760814215),(2143,33885114060),(2144,18702447427089),(2145,49903274),(2146,17209452237973),(2147,14871640494247),(2149,17073757835401),(2150,33347719848),(2151,59076784),(2153,31858448010),(2155,28507736741),(2156,45437600),(2158,10877042234505),(2159,32929827465),(2161,33347162275),(2162,2182738192483231761),(2163,3321064998818619016),(2165,33347176104),(2166,1425850945823847446),(2168,62740113),(2170,17074301029576),(2171,30256766665),(2174,65658067),(2176,8918513877615778),(2178,27425327760),(2181,8878989144768023),(2182,3500503231390880388),(2187,122039),(2189,1015689508846934176782),(2190,1015635465651405730830),(2193,4902736167184380433),(2196,16387099433670),(2198,28368792755),(2199,105147),(2201,3419213677212177),(2202,8883532682281565),(2203,1750498317336067606),(2204,8883523555475984),(2205,2291005065728112996873),(2207,8777844702417592),(2211,1848031001423823249929),(2212,19735533105169),(2213,17350625641006)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27046,get4 s27046 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27046 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6138a1201a97ba01789fa2998a5631b887e232963602a82d20e4985a199870e60f40ab2998a5601a8c6e23297ba27e841a4c5408f01a97ba5fc805e005981227e8a6e29586f20b5830e023846612d84e660998560298c422fb8e42084984e42f886a580408f01a97ba0b5801660489fa7b2984e284943612184b26099bee615406b023984200598121388b0629a8af229580ee1a2986201a92de6cf8ba630a985639a98463b2985a3908eb202a95ed03bc01660485965fc808e610801660484e227e8a6a29592de6cf9eca2e98c32615984e6188e6a2848e4257780ab122997e609408f00598121388682618867e5fc806a4b79eca30a8666613985a611983e3ac863901ac0161659811018cc4210e40170189856600831200587ea610406327197f202a8062005984213f806a61488b60ff812901ac0aa01889fa020984e005984213f806a0fd80ee60e85a604c97de078838e28498623959d7e0234133018807602a801661084fe0ffa17503bc06a153806227e80826138072303891a3e38d0609980aa005984203b80b22c28af201d83ce0d540ef25a984e2c08a662bc895a167985a24988f2208886a25c40ab02a8063018844260e406304c9852018808f35a985d018c13261480623639855018d7ba04c9852079806212583fa3e38f3627e8c4a02387920fa802e60980a603b886a21e96ba613408f5ee8132614806212583fa3e38d0601a89fa2998a5661684466138c1a02388460659eed04cd7ba01884960fe8f823ef81ee1f5985617181325f781da08681c6609421b01a854e16f861d04cc1ee171886a04c894a08689ed171d7ba07b87d6615886a01884960fe8f7e42880166108a8a61741ef5ee849601883fa3e38f3624b97de04c820a07ba0f629241ef01a854e07b41335ee888604c98560c4cd8a60e421b086980104cd83a01884960fe8f8e3cd8f7e428801661085c624b97de04c985e1709826135949504cc49601883fa3e38f3624b97de2858d063e28ffe01a854e0059842312894a2c7982602980ee07598020d297f204c831225c81ef23b890e07b984d0c4c06a1538a0227e8c9a327889e61383126188e063a787a2611413301884960fe8f8e34180166108aae227984e0c481326184aaf12580620fe8f8e3cd892e2ab4b1f13591b5171c86a1714aaf5f78aae35f98592abc912279894a29245c760e80166108aae6178c4a171932a1cea1e9171c06a0fd85a5071c06a153801661084d607186c65f7984a171861d2abc06212583fa3df90a200598422a2c5c260984d6315932a3559859170c5c24814a172bc8a562de488700598422bc8a561fa8b810fec06a15383f9220cc4a1e447d727e88811d9c87e1f5406b01a844300598421fa9801106c22e60043ff0bf980101ad83a611856a02540170fd806a60983ea611841a60e856a124876631583fe3e28f823fa8fbe110861e00597de172985e221879328089fe304a08d005cc560059f261a884da1c18a165ee4443600983a1e497de0318441292cd66617479307581da07897ba614807602e84da6a54443315845a11884da1a897ba1c182d61e443ff106983a124984615a83fa0ff844230098591d9c41a60e984615a83f61d9888716980951d9c766600444327e8072110476727e9bf21d997ba615984e01a982602e841a60e8492611856a2fd83fe3e28fea01d82220d297f2221886a04782d21c44887106983a124984615a8bf60ff8f8e341806a60983ea28089fe35783126179862317a0951d9d856106983a611856a1bc83f627e80da1458a8a21f84436fc984d106d84601a98260fa8a0227f8aae6178c5e0dd97ba1068cca2f88c123088c2661598626138e423a98765106c06a6098aae61783765ee849e018984622183fa3e28fea10684ce2c79ba5106c06a6098aae61783765ee8062127984622183fa3e2841a3ff8fea6168b3a2808a066158a4a6138b666188e423ac975e110983d2d9c9fa2958c2e023890e3e5a045292c06a6098aae61783765ee8062127984622183fa3e38f36341985a21f844661481c65f780a22924b3b01a98262ab985e31798462cd88860258a6629b8a56188899a6814b373328d452c7c6a21c18a170b58a152abcd362a8cb0687e488321a887e220984e5af98512a2c06212483fa3e38f3601a9826357892e61791b65f7492f02881da03b47930d297f11d3c87e5704713391871102ac222600406b600806a02a86aa60f8a021a88a0619898461d38f8a3ff882660e856a1e448271f9882502ad80201a8f8a3fa8f7e428882611b87060d297f224b82d65ee898a5f780aa10c85be1f99839292c2ae285406b01a89fa3038c026139bf2616406b57d806a285d7f2271c34a600482729a8825262c07627f8a0604fa21925cc9e64f0985124bc6f27eb488715d855e616428b0a28f3121cc9fa83f484f010804e06f482b2a18509207ca8a50947971e589a626793c91e5d3be26d97611ddc03a01181bd100c7764a643771329449) (ReplayFast.packedGroup 6 0x1f387d21e98ef23be95e647395a2474958a56c943a385a00e068831e3dd825243295be25e8aca07295d639b99e22638d3a31b8eaa36547573be94e91d0c62210a870e1d087561fd87ce1f48ef2221900a563475710a87f61f186221d595b6188842a1fd87d21d594f218a88221c387a60c788891d5c62218a842a208870e1fd87ce1f48f0e2d08cc25f29ff62e19fee21b8a5e3768dfa346875664c89e64559152412488b510825237395c5208c822564474310a87f61f387411c3c42a1fd87ce18a86221c3888a1d0935d222cefe3be93624ae9365221cb4621bd2ca7fd8b8679a896a53b943e570888a569484703894dd208d3427538f0e50a8756563481b6d482d6646480b160a12114ac6de31785291f5c03a7a547931e487f61f487ce3bf958a56894ea1bf81a26d3a0f6677479326d89a6573475717e8dce04a8cb20eba04e71687f61e987561e480e256694de56b9e0e0a886fe38381a23dc8f766d19b523f69efe81f47936438e466464757561893a206470f18a86224be862218a870e4d7842a40293627168dce4d18cb27d686fe6d4470f18a86224d087564c987921c3838d1e4de8e4d281964d486e62b7470f188862a1d593264d08b221c3934a1e490991c3c62a18887c61c38f2e1eed3663bd93611e4c9aa4d389864d5911e4468efe25e93611d5c42a25f475331c95c51d3c68e7a5835600e92191d0cb4610a8fc20a0859641883267a547137978282165868e7a5803a096956d1c3c32e3a1870b16087851b9c9b6267935114ac4561168e2e1b943a714a87520e987566c047073be959110bc70610b95e51c1c00648a86973bc95e910ac62a188854e10a442f001922910ac7161cb87de1bc86963bf8ef2001842a47791e21159a062e98bba845442b00194424d995ea56495aa0a88aaa44083ae38395e253c89f62da87b60689e0e6d89aee6798f721e8842a10b81ca3d78f12400892a52e88091a5c7161cb87321bc958e4d8943e56982a2001922a57983ae53b9e0e3dc8f5e37394ba57046431cb872a04a43073bd95a503ec74203e830518ed4720a79065187e07a14f45c77398e3a73644ff88084ab7d58921124ca6a79590fd121c74670f821511ecc2a16692de242859a42f9eca13988cd111cdca36a4443081a11110fcc1a2248a7e3288ab6211443b30784e6329441b1f387c60bd43ff2b288c10fede1a21b8a862a494cd0fdcefa53343cf1ea95090f1d9a63a8999d0e9c7526cd420f08399450c4cefe558430f26d93a50abc02a048420f0839c910a2c5d21789c9909acc2a846421b1698a22025421365a848e74e420f1299bad07bc1ee3558d8263241ef6358d6a63141c7306907d04cd8ce6368e4262740836068492624406b3ac98d1018c3ee28089fe3358c2a2f840173ac97c5000c9c65fc80166048b0627e8a6e2bc8a5604c9842000867661881c602081ee6138a12301820e1688392018830e3b094c9018c46601a983a00598120f9898a6cf84be5f798566098e420188a26371420f5fc8016604800219d986204c81c602081ee6138a120f98b0627e8a6e2bc8a563b294ca0c39f320e983c626295560e397de06896c907bc016604806a60e89fa86b9bf2243985a3609851020d862610806a60e801660483e62c189fa29a8af229582d65ee980226282225f781ee61390be6fc80822288eca6158e6a6148e42078940d07bd8020b597ba08882d26188016604808a611806a60e8b0627e8af228481ee6168eca15c8096103811a57880ba11e982507bc06a60e801660483e60b597ba26297de600822227e8a120e381e261482d216889126cf9fd2615886a3908799071d8623a99845000d7f260f81c6000846604c984201a983a00598120f982d65ee898a12f84ee5f7982661586aa0188fa23fa8e461c2400307184665fc983e092813261081ee60986aa1c18fe23f990a27b08f4e190826a2e6800210f41ef071846660f97f204c9842005981212f84c25ee9856017826a3c78fee1c441c7071984600598120e48eaa61641c700598122c18af20e48ec65fc8132610806a60e8a0227e8a6a29b8a561a58e6e07187ba5ee830e12a91e5071d83e610806a60e8a6a29b98261ba847a4754133005981219986821ca983e618806a60e984600598120e4985a15c8eb202589fa18e984e065a1ad03bcea618e40ab1038095023c20e85d406b00598121658016604808e7c3806a5ee8016604808e1a297f2017846612d84de139982661098560298c4202a984e21f82ae3cc90a210f86aa19d983d02ac0a600598121a297f201789fa42f886a19d82ae0a2983d023c06a005981227e8a66295986202380aa11984b613784e660998426158bee39080ee86b90be24388cd03bd85631097ba0298016604984e21f8c8242990a210f86aa19c983d02ac016604809261897ba2998a6a2959eca19f841e6139842307985639a88ca39084b21d3408f0059812023984213780aa7c1985502ad7f2005981202398421379eca)) (q (ReplayFast.packedGroup 6 0x3c94f3335f8d8a7744f230f99091124cc3212448431cc82c5193c64e22945bf0618b5a20087f23b5884109cc58e09c45b316c9a2a16a9a1916cc5b216f4f1f63a85b26574f1362b855a00041e705188021fc834a1db868d078c1e666581e263a4f0f1418c5e41b41db07699e10f5c3d67bd9dc1360cd82145484302281960d088391b2c67e1b286822109d311b2c67e1b29aa52ffc1967c146cb2ff806e1a0866675186ca7474eef1ca82c50bbca5a2978c6a81d40b702d82f204682ee2004ea32968965286c3b60428129048c12204a8ad228644af12b847e72446cb2848ea21b241db0769911172c0c620081bf0e681bd16dc5ca16d85b269b4d9b32c80ae21a8d9a7514ecf3b3992a12b9c113b3c49a125999923fc8fe125846a6514e9731884613a0c19602541e707981da6984e736ca8e5f0d383422c64e573959d3e3539d41395cd7e3599ddd1f2c7ca1fc4de7081894a329a1120b099b10c0c302379443b13d87ea10e4e2b3388e13160a0b5379c8b6379a19604a8e52286424322d8241379c07608a9a95375c9b63754de330a859a4b74dd72678dd5090c24227c4dd726a93bd372c72a2004b7b3a48ee67f789462978b79371c54e0664dc32d09fed265cff65d989965df4dbf26593dd36cd3aa03a934933dd38203a9341211c0de2114cd74c680e6526494f335894e0568549292ce164998a492a2ccf62a2979133dccfa33d96491acdd1a7619dee1ac9ca52ebcbae2f28d21365c00a6e64d8f0029a89360c0763de4d732eb8e8135acc7a64649736dd85d66c241b719d897105ac8da27081b605a4d5f73d9db21739c91355c51a5b7842656c4d073909d39328c89632843db0f68fa533fc0e20399431330cb2651148eb2c088e9087c21e83d4c1738b8c15104ca6e10444473848445329c21e7b445331ca85311fbcde61fb4c831ce940123acaf623a4c7326ca24531bcc761d44c6739888cd30fdfda54381aa552475f5dd875e5e5417f204881605f4c0f037990d302cab63974c033a591352fec95a0064bef3c18d212e6cafe5364b8f2e386912e4c0361184b8f443868d14bca7e14b90d92dfdaea1749b092ddc94201441533a381512dacc4a84c8f252d9d9323439ecd2d3da3a6589cad221c23223045a716988852ceca9a0864b1f65ba02d2bad04a0724adf7248d6e72549835c697225c689825cf4aaf11a9c0d2aac4267274a8b33f8095292cb927104a3b1c59c5928dd05e27a4a272bd8b0e3b04a232a5a02d285cb565f449ff34c8ec10eacb563469fed05fc966006416b05a817d053c26605341a70ea81a523dc59e18c439f0e7978223d8efa5e248f723d94a627f92ba5e149ff0e78efe5e048f70e7978223d8efe5e148f70e797822a788f654e957e5bd80061e982a65a992b64aca03289b977a3508d3e34ca09923dd2b64ac824d0e7c39e5e2900a3bc97850e7c39e54ea07a5cb831e75394a64ac92b6378978655f96f61bf8aaa383829e5a980061e98b426e888f64428f7209995ca41c8fda1ca86b67fb97ca18d8c2236b868e392840e1a98d5a59190c61469ce11d4c75257b492f24b9a361749c4d24bc5aa16c9a1524acf2224b855e24a492f24b9c0d273c72a0e449c76809bda16c9bc5172dcfe1729a2925cce861e2495705d841d24bcf221559be124adcf21549d35246cd7622348a322388a2157856a6bf48a36ae88931559ab5223dac66c285526ca488b20488162558019221c09621bca2221b888615585726f548876fa85666ee486f2888a3a15d9d71208c4ea7c1481f1959f391f5c23e144479f1cc9fe91d5cb2e20747430df8a963b1440701c8c0e10147132d38e7e3758ec116fc5be70e470f0029b1d1bbcb4279e8cc1191ce1e7ca86ed161cba6223443b0c28f6906cc43a1f187fa18881b110ec09681e87c610e9b7e16183ca15387c6848a059161c7c66b286461619b0d191c7c610e88326df443b153800a192a0dd06ccf1a38a844a83787c63a490366bb81b26c3843a025800a6df8cca16186466b245871579b6110ec44a1f187126d887f61de8ea619b9b8106ccf1a29c844a83787c66bba07a3cb9e6210e81b21c485866d88eaa6df41b318ca0be80981b232c89ce090870e10b443b10e83ca6de8d6e6df47130c285820018f2e1c4a12281087421098efe5c447433bf96d11c4d6d6109971517cc71217c9ae51c4c7126d4846e6b4471311d848a6b0470f1e7847612398fd014c052330442b2baa18d0c2c70e10a87f61f187ce1f486221d087120c2875626d8efe1f5944256495b653c922a4268c3e2c895e11f5df7a0658a360fe95a656394ee1e4c50a57447570c287121d0870e10a87f61f187ce1f4862a18895a253a95b250e95ea8038f7241c9f7a82681965798dae1e486fe72c8d5a6d6430b0c2842a1fd87c61f3862a188818e797828216587d6048430b2b3842a1fd87c61f3828216582ab0c282aa7a547131d0870e10a87f61f187ce18a862217e818e1c487f61f487561fd87c6) (ReplayFast.packedGroup 6 0x6f8236023863205b80ae28d8b022c3829388b842906fc08e07981433da8f7a133811b31791b6681845a1f38e2e0348ee22c38cda14740c3128830902bd9fa671896d023c0ae0468182030808e49989f222d87327e1408f0798622160818e1cc81420c283b21f9808e0a441430508d7a7059c9611b9d91050d35a76240c3079811a188858202b80c2050830a1f981be0878293179890209041bf0c287e656e40c3079811a1888582060854e02b8f7a06f830a10e834a1f9839a2408242179a1561dd80c23cb8c167a542431c1958906fccf635e8f89050cfba079411b02b81e6046822618c874613e8f7a4999f85046c1e6046822e025839626b411b02580ae07986321d1850e32789f20508f6a38a84b23cf88aa21e8795041da9e6a385626ab40b37359d921589bf502bc1e624080ae3d380b218880960418de638a8f61041c23618889ea27c81ba0a2813e066810604641bb1888856384a0126ec88e2760872a44c411b08d862227c85de0a287de04f850e0668c9a0a4808673340b308d811a18c824216080b208788ea17940b31778f7e16f40af24081e63da8f7a38a80ae188862e13e80966fe81be3ea40af2408f4e0798f6a38a8f7a32c8b6a02b82060608476179809648a87ce1f186ca2a28d5673e40af3da8f7a875a1c60798e2a240863205b818e06e80b207986323de8cb23da8f263068c4a02b8cee2da88563958ed610b8fbb3e387ea11c4cf733d999511cdaea64484726b14fab3e98efe3bc94093e9e2725014f4f3e5a2965b341bb07986323de8cb23da8b6a215895a2c38b1206e847617985bf1f9830906ecf7a3da8f263068c4a02b81ba0798f4e3b8878638b82f61fa85be3e5cefe4f145bf16f96ad3e4d3923bf938d3d3c7de1064e577bb8a5e3b888eb1f787e63e4411b18c8582046439738a88e906fc4b23cf81de36689ae04f81bd02cc0b285da1ba793839511dc8563d38e56179895a1f787ce1f98eda2bd8b123e3835622e82ea7da420f1fa8355046c63205b818e11d842e179820e02c811a7e2a1b911dc7de1f984760c24f933e3830926cc9b21e54f8f3e390ee71d4f8f3e384724e69bf53e3d92a11b99813dfcf7e3538f8b7059c9611c999d3dfdc9a70684726684f7b3de9dca35b9dc53decd7a3619dd13dacf6a7738d4e7724f6b3588d7a7774f6317a85e53d4c8da4574f3717785eb1f989ad11dc5ea11d9d8e11b9c1133ddc0e11c9c8d24ec93a33d92fd22ac8aa77045e71798f352fdda0611680361129e2d2facbea2fd9c152ffcbfe7744b7f2df99e13d3c0025fa85d260b45e71799a1a1739a29179c5e61769c393cfd92a66785626574f376969c861749ce93ccce1e2c1811a04a8aca43c447711d85e91dbdbfa04fa156066808684044b31db9dc9128c4a2704992a12c9bf5128cf3212784a26664f3376384a666045e37759cf61789a65122dcea701856276d447712284766fd4f2311584522e98022107448f17787e625c420f123820d28bcede28b8a953c4de3a2a58ee5288cfba28846cb1b29c952ffdc121589cf5123cbfe11d848e64a4e730a69511395c39a0e24d9b3169a6934fc85e1188b0e3188edd316da021589a292ffdc126668472724497325c9ae9177cbfe1779c9a1739cfd2ffdcea76e85d672148f32a8a1663ba8a5e86345eb7249bae1289c75177c5ea1779c3923ae0de6ec428b0a29c9a70e85e2686428b23a828a1759a6d23adcfe17b9a2922adc0a1589ced1dbdcf21589c0d1b2dbae1589c39086ce7e8329c29079c1e674f8bfe39581e622a821a61b9d3e3128c1e23a8caa2b286ca23c876d23acc5a086453f0ec874a200421b0869d3e14f832e3a4864a065814661b8d7a74d88ea39c48ab0798e5622a9d3e34f8f362ff4d3f74f88aa2ff8c5b61b8c4a13a84ee74982c61fc880265a8ed60ec83420d3834a3979e566a98d460b586e225181d274d4bff35b9d392dec47265a48ab6f6821a74f853e192854e3d39c5e3c687c61129a0631687f210b9c5219a847211d9aa665a9d3a36688aa74c49e3278818627b46cb2ff8c1e1b24b3b0779a3923cc8023378cda39745bf6dc9b6623c9b6914fc21a3388b39126c49a11a8482704449b6eb849a72441e739581e60658096064853e192821a3c488421d185be3cf48437c1841e1cc9ec514fc196025864a0868f123cc8f3e30785be13a8f25079c1e640281e62108e56079853e0868f3e49989ea34f8d421cc876f1fc88027d08ed60d3834281c8f2114fce560798ce23cba20a2ce449707290ba05541e70798e550c0c54e14f41e72de81e63cd8f31079c1e61db8f31079c21a878821a3388b7a0798d7e3648f3262b9c16772830266784962ce87c610b4b7b3cc8f4e13a87f22008ed60d3834235f8d9262b9dca3979e0623a476f2d1821a0518ce23129e622cea1ee0cb9e262de8eda1db869a0d29f9e2e08a567ea4b7b3a48b7a8029fdd3d3c21a338864a2ce87c675244930f982161248e6d3cfcd7e3649dc93cdcc1e))) (q (q (ReplayFast.packedGroup 6 0x2b280be22f40cb20488162fe40b701980b6164806602d81467c040b7032806602d8c2a0958231126c5a204f9f2d08ccaa280b8afa2c585a22fb42130848232714425780c80c9070cd3212a40cb03281c208ec23a095446f13b8391095dd423569d3908ecd663629dd508cc21212b41c303280b608e823212880661028cb24cba17e27581c108cc23a03280b601985a2208849a74d8232200423b2a880b609584ea032806630a85a2200849e137846e08e891222244df3d3860e3ea423b1688aa230a83e664c823a11b449f1278f4e126846e2449d35095c06602d932e48f82563d344af12b9945128c4ea0b1448f0e48065032c06602d80ca101c62e0e4423b3429ecd080c18234a41c3126848d02dc1c20ee823a37280b5076c20237241c308e80b6119806607095ba1d187d2140850607f84a2244891e10141c308e8066070890624481da0e585de04f87d209b41db01989123d38d1a025849a24a41c308e80b607681c23d341db019945a076813e76081fa213848206641db7ad823a02d83963e481da491846612841db0768501128c6be1ff8407101849b3588d92750448f3599dcd070c396177849e07087e211cc7d207f85010a2c72a140423b02d862e02d806616780ca1d1a03280b96c63338d21032c06616780ca04f8472241891209b87d251685de3d340cb019828a032891208e9eb63d340cb019859e85880ca7ad823b1f9823911cc76e85844077239c0e7739a621019dbd0a1cd863589dd5091c912032ca360328b5e2c3824508edb763589b69032cd263348a3502dc0b608e80ca1288221032c23a02d80660888396177849e04f80ca80ca02e1f48b0e07288622448a49032c2221f4884e85581fa07280ca8949bfa120860e0a1446f3498b5e0d08f0511ad81a61b855200042771cc96c508ec0b6123822356282423bfa03256340b708e825e088823a0978076124806602d846e11c8276048982e11a981911cc492097a1c6102a19611c8c52126898a5fa986e62c89621f6446f08e825e124807602d806613d846e11c8d6609d44731028cb222ea0e508ec4de08e87ea089847108ecf8e08e81e511bdc9a706846e76544f760b981a11b9891137c8f601944a734c8c4d088c2225a89ac509dc492097986e7149bda0488275128c3960808971127dc5272b85d6750449b74d8aae72344931269c521a19d39097c25e23f9c51120cd162d9447f34c9fc50dec2020de414b0528a2d050c142837a22e42d447716d8b4d0b8c7463158c620b88c46360437b031837a85541db1f881d910ed93e10ccece6f6996a1299d39020c52e020986d0f5cf1e65a41e307883d665a442b38b8f490f5cb3a74d41db0769b290e5c5b243442871ee935d048ce5239682f22268121084c212120847e666427711b846a749425f23f8b7a6f642573078f2632c85de0a2a0561f481c9087d2de6cf8c3208541e76b19aea11b9b45071cab62b290bd06fcc1e18a895506ec66a717414b3188b9214e41433178bf503cc37602be22e64f40a33079079023c7e63b84067079808e065818601980a2079808e06580660ef80ae38a8f7a379890e0f9819203c814221084e21378216389817a30c89e23749049050c1e601983be02b8f7a3798e2a03c89023d340f306f8add028c4b618c407338aa0de0974067023818606581e601c806638a81b9019c1e602381960618072025817223b81c60dd81063cf86320508d9a11984ce131890e0288bfe22a806621f825640a8f3a03c85ea05241c70238196079818601c81bb02b84ce18c414b02c87f60b58149041c96e671a03d01cc08e05c81962d681e601c8e2a6ec9cb60cb9e8662b8d4e62c4073079808e061819618c846624080961b281c609d874602c810613e8bfe3de8bea3108d6e2438de67059cfa69a88aa7aa80723e68f8257d4107023819602581e6061863224081c609d874638d86ca1198f3e02981ba087810509dcf4e087c0961b28f6237984b235e9cfa26b85ce1f98489071c08e06580961b281e6061863211980ae13e84f63cf80a6071808e065809607989023cd8f4d071ce3606e85de04141bb023819602585ea07940af0e580ad041c48a02c87f61ab834a10c81063e882d609d414b0d2810502bddd23539dd5023c1e6023859602b84b618c8f2208b8a3902bc08e07983be02b81e602381ba13784e2165808a0ef83e6882928a6fe819a793813e05289023de8a3607192664a7849230d8285071cade3d381bf4158d6e73e85d269a41bb02381e616583be18c80af08d8f79023c1e602381be08d89f202b821e38a8c5e24081ba18884ce13180966fe8bfe02c8d9a1188e461c999c63e98f4e068917106ec08e02b8c5e079837606f823627a89f22158632681845a15386a203381ba38d92661c88e1e14b885a39b981a5f19892071849e3f583d506ecc5e11680ce68181e60dd87ce266842e22b871612840af07981be08d89ea27c808e02b862213381ba0258bfe0e5cd5a35b9ddd02bc1e6) (ReplayFast.packedGroup 6 0x2ec022019883202e84763d3806602e817e01683ea80b8cce3a29c3e08e40bb01980220208cca02e8faa07889120918ae606240bb01680660088c5e33283ea1d196c61fc88023b587ce7df80422f88a020d086c28544023020806600888f6008805a02e957e6814023020805a0fa8066008859e02f817e55f99323188e221189e1e6fe40bf1678cca3178d4655f81c20488f527df402300880bb019883202f808201683ea05f84760468f91008c06620c80be020805a3328c5e351957e0018e7a1b69f7e00880ba6fe89123d440bb1688189008df7e03480223328c5e3b68d460fa8c1287a84c21358882790889610f8d26078854e3e480ba26440cf1f98005032cc5e0ba40bf016806602f83ea7b882ea3d28e7a3328c5e35186c61b3845a5b1844601081cd02fc0be032805a0fa806680c8e7a2d78cca31789fd02fc0be020805a0fa8066244929e27a880e3099bf21c481cd02fc08201683ea0198c5630484d632780ce13b8cca35180be032847d091cc2a1688d2d062c72a145416b0e48431046c1e21208245033c17e01680663048c560fa8b1d020c066016826a020811a0a44083019826a0e4805a20c80ce11d82ea0888f4e88b808210e40cf019826a0e4805a0fa8cca3179a06351997e116803a010816a0338432062828610b418b332818a34782031c896c5062cc5e0fa82021b19ee1033ccca304828a06240833158c126489ba632a80ce1c88e1e2b280810b3c3ea3158c121858ca90a2cc5e0fa9d7e55982ce10482890a4caa218aa22e0a482ea1158afa2c58ba62fb42eb10a9931046cc5e6818b3618a957e04689c234a42cf2729e6e2b280ca2bd84a50a2c40a55988823948e5a7da42871f39a0509ac62e3bb425f0a18d5a773425b20c847508fe22e837817e01683ea01982121188f4e00da1a611d42135b18b1d02ec9c631784667df8f0e02780ba87a886a48583d5080cd3208541ff0618201062ccca2b9818a0cc41e73748215044c5d21d940bf2bd839502dcb5e0c98b19016c06602d8cca02f81120168e2a167a16218c833234887622eb89122ec8bb61218f4e07987de3578d8612b41e7016806602f859e2eb80b63328d222ec876204486322ed84863d38c2a0cc8e2a14381e61fd85e60e681fd079cd2230a8bae106405b04480be01980061f787e6016863216681e60c2405b02f806600180b6188805a07087e66db8d866da41c3244812313d90c5016c12202f862201980b65168e7a0448cca312805a2cda1ea2d589127908ec20be81fa880412301980be188800602d87de5b18a16431411301980be18a8a0e01980b602f840618a862e332800618787de1f982060898f8e0448b7e14f411301980061f7862a5b184dd02fc0b60198212044823e09a825a0b3828a24781c21d2825e7dd807602f803e2208121097c28a09790c2078849e3328c4a5598d4625483fd070ccca5b181c10b3c06608f839109ac23e044806602d8cca39e8d1a12a80960e4846a2418e5e223425b061811108fc0b6019825a09a8f4e08f82ce1ca84721fc42cf0198cca30a85a2348426b044806602d8cca39e8d1a12a809609a846a1b0891a0d0880109ac2125168eee0be8e7a0448b563b080b60198cca0f9a202312849d096c11201980b633287465b18a16070c19634841172418e5d044c21201980b6070828a070806602d8cca0448d1e3d3826a08f8f5607f411302d957e13e81121ca8f0d044c72a01980b63328c4a35181c287a8c1213e80063b68212044945a0be957e39e880214088ba03f81162d7825a07e8372125425b215895a2c09f6a0ba82ce096868d044c1c208480b601981120a2dd7e127411304480b649184ea0194113070806602d8c4a87a81121288289070c21202d8066070849e3858cca2b9848e55941c31248e16084806602d8cca1d18c461fc87d20be84fa141850231281c113ec06602d84eb3329e51124c06602d8cca13e8182016448f2b292490e5c95a3ae8a5a7d04213019891202d821283d849201984ea1478396124848d12acd1a187449312489120194493084806602d84ea147872a27a894635089f233287f2144850621d87d23b68ed61f3807e22c80fe0458c2a19e8d1e2f88b5e79399c1084c066244806602d82120608941084c06602d84ea147894a14b82120e5c49214f823f20c8395084c06602d84ea147852e2528d4233283e630a86a634790c60e5800605e8eda14f821208fa202200866612a453f5638efe562452f4918c2a431872a1f5a1b1147ccca312840a87a8d4622d894a7909e520a244eb019891213a806602d8cca13ec79e09d8d1d13dcc2282644eb385806602d8cca3048c4a351894a13a932a79088ae4928d1d13ac4ea0198e1631184ef24489f113ac0b60198cca3128d4627289c2559805a1d19be5137c18643141c35b18d1e14f8076047803e07044af7239cf21739dad127c49e3648d8674e44ab7d58daa785449f74d8d8a77142573f2899508cd1fa73540bf04a9f76)) (q (ReplayFast.packedGroup 6 0x2e18a1a037861a31d968e65c87de07799ad055c72e0de8e0e0a981561ca80261bc8ef20b983c25d5940a5ea837657a42e73bc81961cb837a38382a6055872a0b995ea4d98b462e08b863738a1a5a38c6e7b795c50b9c72e0de8e0e0a9815600986f231d83960b997a90e5c72a2d18b822e18dce286968e814959e4f98c964f442e70c1837650241571ca82e60998ef2534932251094ca05583c22d18b863738c7627d8a8e26f896a5288a5252f42e71ca8ef2534932251083c22d18b822e18dce286861a31d8356297968e5288b163b880e60b9437b1cb80263bf818289a8b6e0fe9f360a18faa8a4a00e48d43771eb81250d6cb260d643070c197510d6c99e42643370cd95161ec96810cdc7ae0f343073bc97550bccc7a66b82e71f799710afcb421cc87161cb84660018d763d297ca1f79ff61a088d1077c7aa54441b336e8a4244241a73aa99d1046c11a5b3402781e8025067c60a186938d009cb72009415740283c24c894b2535810a44094a287294c9046c0de18181a2641815667640271cc802667187c21ca81de0e68ada2f9811a2ae81b20638bb22f5801a474925645b92e605e819e38181a6109913e0bc80de65441bb2a48a1d009c1821f180260d38305009c7c61c58025055d69286e402706e811a1ca86f21cc802653a958a57995a24d7829e38387b67838f723f686b618d9c5d009c1ba0cb818e1cc82d2653811a1ca86f23a49c5e3c68ee6009a07240d881e19b8a5e29e8a6a29c8e0a01581964ff81560fe80d603682e60af95590b9c29e0b98f5a3f481f67c58f4d07dc3325c341bb112811a1ca81f606e906907dc3b21fa943a4c69466506835a51e411b07d811906cc39a0638ada29d8a6e298956a1f0994e05b9581046c44a04683360dd81b254743732c9837106cc19606c43070c187f90ddc336046872a065818206c933a53c85ba55041b33cb8a9e3bf81b10cdc11a0cd9efa5204337046818271787c61ca86f27f78e0a19a833651b94424c8907650843370ec83361fe435b10987b618181a271599fa68f411b1cc811a0c1c7de0cb8e921c2411b046835a060872a0c18b2a1bc81963bda0da4e896fa0dcc9a220b435b060872a0468a9e83a8ef60d6936256394ee04b87910d6c11a1caa0ea3bd87e23a49c5e40d866e06580223a98372109835a71a86064cd43735ab85ba4e4435b1ed8aa90cdc80a41a411b060872e065811a3bd947d046dc5e19b87c61cb811a7f78a5e4ff83fa3bd941e51a850a52b425f2a79e0e1df8db900dd51a097950d009c04e00d802601183150afcf2e0af91f50ccc28642042df55794d2783877e0b741b35c596d65e587b614281b20ee940d0c5d94e0cd42fb3bf97750bad69a5cd850a5b842e32db957e00183aa1e981d242782a63bf947d0abc03a0ab42cf51a943e442947d0afcefa81e83110aacefe4cd429326a93f625e93d10a2c3f20f986910a1cefa07842730fc8bb60f98bda381869109acbbe16182f5097c60a6b7425b2cb82bd091c08a210423f07589b108ec20a12640b728180b506fc62e06f422341a874d084c71e0aa420311ea1ad078cefe5c541df67e84520b09ef1076c73a37ca091073daaa7558a1275a41c337c90e1062c102288417f37d8c09048c31e048416b0c789aa427414b2d686e27c841432c896c904fc1a288e41231ec8769046cef64c741071cc87ce2fca06503ccef24f340d329583162a59e89032cf161d540c714aa22d030c1023c440bf4c780bb3bc932102bc19a3d9813e29b88a5020c98e393406754c80e24cd405b01680de039949d016d3ce03a931d010e27650f4023016802202b8082016802201080c6019862e1888932118a22e04f8105020d57e01680220318081010c05a008804202bd1b688b99f9010c05a00880ae1348041020e03e02040af016802203180ae02ea1561ca87ca87340bb076802102bc02204f805a12e84c21728022082849d020ce9664c40431fc837a2004023008805a01084ca03c40430168022010997e31780ad010c022016804201980ba020825a3d340830168022134808201080ba12f82e208f40bb13484be136a0a23c34043016802201084ca0dd82e9010c05a0088042032997d010c042008805a13484be136993288b8c6241b4043008805a13484be136957e3c34023020806602e88f602f804202e80220168f4e050847502fc0be010817e02e8082016806618c859a23ca02e1f787e60b380c102fc04205f80ba0168066050a02e11d82ce05a8221010c0ba020805a0199a0601088f675f816a1f3842d010c0ba0168c5e1168042681806633283ea35182020d640bb02f80d201680ba13380220198f4e188a22e8378d2a052811a17840bf01680ba13180665b180d205f80220fa82122ee80bd046c91209740d301680ba133802202080663178b360348f4e3ea862234a82722369e4213b915e21787ce0468d8673c9a621769dad046da6666681de77140d30198cca01680ba13180225b180bf1678d21) (ReplayFast.packedGroup 6 0x3a98142526875606594a9050d16e45a8e16311897a50e94b634e873d043c0da3cb81b228c802663b810e3be94825a296e6547970a0a7831e1ec830e427410f0368f2e06c8a3200998ee3858efa0a489b6043942255582a22c891da899908a53c8f5e188840e311821254d81270539e95043c2a60438142019812e049811a0c787ae426909e5b2424309095b682a95e1050c25e05090f50a4cf2e451933a4c8939607d914a4ee838e0a98a9e0c7a26e0a4909d09ac40e084834a7a5421300e802a04788dd06cc0260ec8ad20a088021658211049ca9e54a969e04b82b9043c19653294b2508932220a946d036c0da2ae82ae04380da2d48026008812609a975250192e65c397b2533955a4b896ce0c7a00e39d8eae3dc8f5e0a581965e391062358dde380979e41282be57986f606c42bf0a58026188840e7a5803a00a87762378d3e04785061ef889e78f426b036812604382ae3be94d62a781960af41270a580267eb8b5227e832e7178e921f1a186065818e196865681c85364418ed20c58e0218f9fc9043c0da2ae83323bf91f604380263bf80da0a58faa0a886fe3838f4e1ed9e0e3dc8f5e3f69e221ad86361a3840e1a5410f3bf82ae04940db067802663b80da04382ae0fe826a503956253596d6097850a57b979604ba1b109ac02663b80da3be810d036c33200982ae0fe8efe0498ef2502955e5b482de78382663dc8f5e7798dba03682e257a410f0ab94ce50183fa55697b25e98b325c3802609c96ce0689e0e3db8f723dd9e4a3d78f4236e95e6188840e2e3a1b20ba826a41b834a04342eb5b392e63a487c6861865a14c8536293a09e5db42e76e881520da42e30439a110abde5e0a083b20099efa200802618885960849e962b382ad0afd796558940e5d68cc25b5428703fa14107dd3ba1ec9395077cef24e4419f0a181f5060ce1a2b2a27d055c33654883365a587b65b740670c28065054d6964ec81a25484067200802706080665168025046cb262c8839d00dd4ae531949e31e8d01009c0667de80662d78d7605b80267fb8d0e1528d1633ca09a36b83aa55f872e1ca8dfe376866e05580367e882be3738a1a014896a279811a067815224fa08650b419f53894e623e94dd054c11a803893e3dd893a3d0a181046d11e446904900dc0662d7a09a35d9ff20c6872a00187a655f872e00d811a545947a568939e054970d046c0361cb80668268dfe0fe81562d7957e1ca8f4a19b8dda05b80267fb8d0e1528dae00187de1e983aa1bc82ce077811a53a950a067883d046ce0e8038f723dd90723d08e4a3618c76860958900dc0662d7a09a35d9ff20c6957e1ca80061f783aa1cb86f200d811a3bf9519046c2e23bf811a56942e33bf93a100dc72e019a09a37f83fa0558b5e35d9ff20c6872a55f8f4a00187de0ea82e60b88efe00d94ed0b8c0061e983aa0a9a00e3dc9ea23d79086807839e42782e240b86e50b9cefe0b04157019a09a376872a2d79fee34580061f78d760ea957e1cb80260559fa20af8dce01489e647091be41242cf345933244f913a4f7938e0c782a6120a1da41293ed0b0d31e4f893360d69391055cd16055927a4ec973249f969612089a6183904a27a9b2d055cefe54993b6055948d0aec50a5ce41572a782e9046c466055811a533415711981560ae946a51f82ce29085090aee0da0dc41575be94ae09796ad054c29e788877e0d8407b28f81a233140671cc80660eb80660e68156019839a1cb807a06599c605497165e597b253585ba503862a84741531ca80660c8839a6718026008a11e3a98eaa1f4998a0e283860ae8fde3a281527fc866216786b101ec0660eb80660e6807a055c30a847407b3bc80660c881960e684662ae818e1f4998a66c9cca0e1838a1fe8e8e3a28a7629e82c20d59ff201e862a165859e3ba8442350a0f67bb8cb28148c3a3bf92ea14840671c5818205580660b98286433970d0b9c066433815645c80261cb81560b9a0ee01986f20bc97b25d6940e65ea00e0998f727a88f5e42194ba51c875d0bcc0261cb81560b986f20bc831e803872a3dc8f5e0dd94065798dba290910a5b343778038a9e2caa29289c42f37cd97510b9c3f653541570608066433833201990ce3bf91f61ca8efe05580263bc82a2502a0ce5d541571cb8efe049cef2534406706081561ca872e00986f2049806657b95625d6940e5eb837653541271ca80261bc93a251f97065b895a654681261ec9685019c1560de872e1ca80261bca0ee07783c22d18b822e18dce2868a5e5a382e653b941e4cd806632d861a66699723a987de6738ee22c59ff10b9c72a0f08b462e18b825a38a822868dce00986f20b982f20c2a2764a942f301690ea35a97250b9d48e1eb943e4c7861a190805a32c82f252741df50194ce5e995e65d483765564157060837a1ca872e05581f60f08b462e08b863738a1a3bc968e31b96f256a8c8652041570de872e1ca80260558ef2557952a4ce94f250883c22d18b82)))) (q (q (q (ReplayFast.packedGroup 6 0x9809507ac59612d9ba9077c01a24c8d222f48cca2c741d385294d1070df360c141bb7ae81ba261898e4f741bb7ae93d626d977d043cf860f08ea204341b32978a72232890a23341ab0029b8d05bc16e025419715a8891063c01a1ca8835060cafa843404f3a18a9500cce4275a401b2f08bde2f58bb22f385220069d9e00c804e00383c27e789be066417b003819905ae1ae30b869d053c80e3e787ed050c3d283a412715c855a08c41071d6898103acd6635f9df9036c56667f40cb6c19a820b59901019c06615a85766cc40676ae85726b540276ec886d003c00e18a80260b1400f0039f7a01940c708f8dd636f93c9020da5269286aa687406700380820f08dce0198026867862232c8b4255f80ca7fb4083153800e3a780221e890064048b5e0318106009945a0018e7a0eaa09a7fb8f023768dfa34380da0ec87e6020816a26d85222f08f0a053848235089ea30f9a423629a79031c00e009957e39e8b5e3b180c60f08dce867806686c8cb2032c59a03240c70038e7a2d78ec6343892237e8dda001945a041802603180ea03687e605a85222f08f0a05384823178d4204981423bf9509049cefe55140c70038e7a2488dfa3768b5e3b183aa001957e516810600980c603687e63bf8ac2053816a78584823c28d363178d42049a14e5a596aa5ad82a60c789a67f54127068812505ac34a7eb414f07e803612040c70038e7a2488dda2d78ec600187a60ea957e51681063bf80c5036c00e39e8b5e3b1957e0098802019a1b216680d9050c1aa049c12639197ee6889a4625385aa2d241275f9892e2538b49043cb427e89ff6279410781e800d020c08250140eb0aa9331036d32e032cf4a17c40c74ec82ce4e740bf66f82f5020c2c24ed403707e884e2ba400f009803600383c2716407b31e9775003c03601e80be6718082558955e4ce91a646a9026508802626d87ce88b87360418196752852a499800d02fc07a020803667180223a98efa556919a4679332409941a1f38db61cd8196752955254b884654f823e53a8c7a096400f04a8846003407b0328022020854e01e87a240190123c0407b02f80ca01e8f2e28c803603682d200987ce0659f1e2fc9d4a04689b603182427e3818e03790963cc800e3d189f257c817a1cd40bf036829e03280be01e40db01e80ca0368a323cb81b2532949251b8a860658cc252c40db01e80ca036407b032803602097b2503844a01e96d67cd81a20c780ea18e80f304b9795032c1420b48efa00d812638780223a98eaa00999c61f38f2e56e81967c78bf275287f228c8d3614a85fa0638f3203280f204381a279187b23dd9efe17d842230586462988b96041884e69c40cb3cb913e4e393b24f7838e1cd87b26e880ca4f241433be812600980361f38f2e0ad81967c78bf2752948a519916e0748ae250e812a1ec89f233599a9049c0823be940600d96ce01e83b2533844a5d49e463dd8f4206887ce1839d4a10b80de07a40f35aa817a56289a603c8105043d27e56c81061cd823e03cc0de499800d03ac2b653540bf452914600d8f2e1cd8db64ee81f64f4816a0e3408300d99c638d8ef20208312557408300d807a0ec8ef2009844a3bf940a53497565b481a224595ea188a0a101ec0267164037009808201e900a0f080360b48dce019a1b22868cb202f96ee0168d6902fcef21c08c7682e998d00dc07a020802600d9262520818e0a0900e0ac90627eb9e4d01ec0820eb8026020900a0f080be0ed8dce019a1b2286807a1bd8c0e4f4939681380e901ed4224c894d651ba04e01e949102fc02602083c202f8036019a1b228686f63034037020819640283c20ed90ce373806686c8a1a8148cb23bc805a00d40bf020900a043812602f802640283c2373806607780ea03c41270ed8081043c02602083c281340db4c891464529025020c0da0098f2e63b81b20438126545939e51e96de5a09e463dd8f420208c725ba408300998ee545939e3cb96de5a081b27918f763d0947a4959252060897a85a80de02096fd049c0da3cb802663b810e05581b228c8142502955e53497aa0a98a920b98f723d78dba57a8182188840e5dc821204941433cb802663b81b2050950a506814e54b80ea53a825e019414f467919a54293323858aca311897a42c94ea07295461bd842606a9a15050cf2e00998ee05581b228c82a6050814e0b98f723dd8f5e3f68f4206e806606081c2097c62209a41c356f8c7256241830198f2e06c802663b8e162b28c46060903a19e8e6632491ce562860e424897a2b881c22c781a207287e633797e239741bb1bd8dba2908a927c596c1053c1420a98f2e00998ee05581b228c938e0e38b3205393ca0088ea603a935e188840e08482e67a58f6e0999e4a06e40eb11986f603a842604a994242d9a0667e8851053d38e44e913e3858aca311897a42c935e07293ee1bd842606b9a15050c2a63cb802663b815606c8a32522931a51994c20c781a20db8f6e3dd9e4a7bf8022) (ReplayFast.packedGroup 6 0x41fb62f98da04c97fa3a98799077c67e0f98a56077834a05c828e07e88020ef81ff85e858907ece8206e89d20008022159980d077c91206ecb022998af22958926230846e22f419707e9809053c00e1ca8379021c72a016402b021802a13e80071f7800500ac00e00a8086273834a1fe883205380221f181960cc414f021802a0d289ce20c800e0fa8ce900ac83202189ce003814e0ee802a02187e20d381ba07f81de1c5a18612741ff3eb8ec239f871612741bb05383420d3800e0d68f060218c2235d836d053c086003872a0e488a1021c086003a09a581410f38f9d15021c00e30884fa2d78eb602188020b1a19e0d0883210c9386133810e123808a0d68b19043c4ce28d81ba0088f06000855661d408713e8c22003843202187e67ad4087308800e4e184fa2d780860d58b122c2a10220c8c2200384323ad814e11fa15e855808a0438a3606e84dd053c4fa2d780860d583260ca8b127eb8832308800e10c862e0898236081817607f805a25784fe2ee814e2ac8aca6fca19a231414f3988c667bb814e102408713e8832308800e10c8eb62d780860d1868a19784823348f061bb9e7a2998022000855e140822608d83e22308256607450312381ba28d981d120c48200344ff09584dd13ed60600344b3544878e541429b27a84b1099c65209941d7075829a4ce44f7672999a159996513bc00a64741bb25a81ba78f80c513acc2a11c44df6c59b6a1579acd126ca6e2998a0612644cb2968a62035448b1328489036da0a316857603644b306e84b2137856615d9bcd137dd0e1579c2d136c9ee06040db0369a090dcc00a6e441fb15797fd02ccc2a0248379014c3c20dc81fa136800e01c805202c44db0dc800e1f7872a0dd8236135cb8a2e18a5e3ca44d326b800d014c00e58180061f980510fac00e0f483e90dcc00e0f083720fac14207f80250dcc3c22d1800e33a837200341fb1bc81fa8674373110832e12e41fb1bc8e3600383720f489de18ba04e32c81fa014960507ec44207e43730fa8371133d6063348a26120cc224e143eb00396060f08053014960610c8c225f243731bc80d20dc433b12080c23b883ea29a8339100c15e1008045034c00e0f08b463e180d21fd437300383c226b41fb39181fa2ff40d312e8772034415b47e9d8e38e9d99011c15e107815a0dc402b011802a37144cb13285661579c25132dbca15d9d09013cb5e0138ec5131c25e0d544bb0d58086101414f0538a2912bc07a1d44247091800d086c3ee086423b022823909ec28a09e41af30f93f24cd81ae4e444ab00084aa155856661e44ab61b855a62b41d70758e720a6954d129d4165189411126c0d601540b302c849a6f08576737449b157856670043c70f19816608857260643c70f1856a15d98790f1d8ae15b986d01acb062c0849a01a98a9069c3c63a981a50a3c28e09f8055128c4a612a84a264944ab15b857264a44a765d993615a999d128c57665a449f1988699126d8ce2c6421b3128219125dd5271985ce730449330a813907fc54e07f430f153830d066c54e066404f153804d02bc54e02b413b1538139077c54e35c409715381dd003c00e025448f1539ff9062c54e06240d315380d1030c54e03044871538931087c54e08744831538f1111fc54e6fe447b1538a2d11dc54e6b844731539ba911ac54e3c8445b1538a89115c54e2eb42471538245114c54e2fb444b1538821111c54e1d044431539bb110fc54e2a9443b153883910cc54e431442b15392dd109c54e1d8427b1538279108c54e163441f1538a95106c54e75b415f153815d104c54e4a0440f1539fb50dfc54e0df4407153a1250ffc54e151416705980950fec54e6cf43f71539f050fcc54e6f7410315381010fac54e82f43d71539fd10f3c54e19243ab1539ec90e8c54e7ac439f1539cb50e5c5a2025438b16680950e1c596025437b153841d0ddc54e18c437315385390dbc54e34b436b15385410d9c54e348435b000835a1558552606435b61b855e6054353523878e53543375ec878e5d441ff7678b7607f43330199b2a6ae86d61579afd016c00e7c28059039d30650c80e6521405b0e48ebd010c05a01043177648e4277443070c5830675743171558572744430f78d8d2500cc0320c385667408d06749430f7319caa3909cbd0c2ddea741856676c43071599cbd066c22a5a4819908fc35286240670199b726b1856e6ca421b338823d006c01a08642ef00682ed0bcc01a84e42eb006864d0b9c01a30042e300684fd0b7c01a12140fb00680f90b4c01a2b842cf0068c810b0c01a0e8424f006824d0afc01a185416700681650aec01a14942b700690d50acc01a70f42af006a09d0aac01a80e42a300690490a5c01a7d542930069ecd09ac01a65b42670068365097c01a793425b0068e99090c01a787423f0068be1015c01a015407b31d807908cc3d220042131559f4900cdd5e00c9d2907ec1fa70c855e74441fb15d85666f441f7003a0b5009c00e)) (q (ReplayFast.packedGroup 6 0x2d183c2131404301f804a00b800e402805201c80b201d84a21ca80420508025010c3b6042804101cc07200b40b301f804a00385a60fa840501fc0b200b807e0268073012800e1fa807226b40b300b807e026804a0f086ba009409b022814d01fc0b22768b3e0128dc200b800e40280e61f787ea01c8b82810872a2958a5e2988cbe26b8a4678d872a04a800e1a0809a19983a601f40e72ea8b3e012800e0f0a042036c30257f40b32cf804a00b800e78c8b862958a5e1fa87e23c68ee22c5818230d83fe169403f00f802900bc4f200b83d208c82367e7402f00b80ad026c1a612b84f500be19e00b8baa026804a1f984d200b80b286740bb69f9a661599a2d02cc00e1058375027c15a035856604385c5026cf1a2a6404b00a83c200fc9127e7402f003900a026803e012802e027817a2919e360478bc60dda19d027d00a0f48ba25f382722d1802a7fb409b0268b427fb9e7600aa19e1f989127e8406b1298069026e19e0268b3e02780b23ba87e607a83be0bb8b8102cc0b202e40d70359daa38e9da5035ce4638f9dfd02ec09a027800e10a80162cf83ae3b887e62e097ce2e1837632984b6132808a097843902cced602b40ab0d9813a3a38edd027c09a2cf809e0eb800e40280ae1f997ce2e189be24481ca03681ae3bc81d5026cf862958a622af8ac602680aa02bc3c21fd40ab00a80aa003900a1f987ce7e78236279847e0f583763508462328850d02ac09e00385ea3ba409b0268f85027cf1a003810211e409b295800e07a83be02284720bb862e3718b460f09e063b587f5024d69e4ee81a254a408f0cf8d8a03a407f0398db233fa28d01ac06a444824d01ac00e4bf86024bd92fe01a932201f93060488ff23ed806a4c893061e392fe1468cfa15e407f3cb931e02e806b01a9f7a4c7406b003a07a4c192fe51692f655f93020a98e7a4448efe4c68b425f28ec63088dda00a8d0a0a4830e3b7930a0a88c7e4c4406337a828a0b340172c18a6a0238b0a2bc83561a28672018800e1a28a563e1802200580aa0268566000406329a838a2c18af23b084923b740170e183be022809200783e62c28b062818a6629b8af21a28eca1e28782018857e0518e2a2ea805610a80d608187e60a0806a6038a6a2958e6a27e801e42f80ae005807d01aca6a29b86ea2c18af23b28b0a01a97d6622820e82e9481005c01635298de39098a1005ca6a29b86ea02c97c25ef97b6005809d02cc87e33e977502bd8aa35298b102aca6a29580920ef8e6a2c18af23b2809a000988e04c98ae636875a3a99759026c38602283e615f8146239841a2ea842a12640932bc8b0a19f88260d540632c28b063848789007c06200783aa02b4063007800e02480f602689fa86b83e62818a56243814601580620a14093007809a27ea1ae0f984e602c406300783aa01884e602a809261e40af27e80ad018ca6627e8a5600782020ea80f6323806103dc9fa6fc84a902cca062958172243828601540af3a0a1ad02ac01e0ea85fa02689fa86b8c360f98a022818a5612a890e05180560a1821a07b409f1aa9715024c01e0ea8cf202689fa86b8c360f98a022818a5612a890e051987601582860868d5261f401f007800d005c0165f6407f29a8a6e1ba8a5639a98c2625988660c98ba3ac86aa390971501bcc1e09e401f007809206e83e62998a5601b807e12aa20a05180f6082822a12688ca13083f501fc01e02481ba2998a560ef88ca22f84e20a0819901bc01e2998a5602c806e1398de2232406f00780b219c868a0f98a0201b98a662d986e62088063018d9e01f83fa22082ae13097c662c8cba60b83da170407f007867e01b98921a298b629a80b23f18c2a02481ba0f98b062c08a662bc8a5623288be62a834a262822a10c8e4202b97ea25981ad01bc01e06e8a66295806e23288be0d2822a8828ce901bc01e02c867219f81ba0f98b0a2c18a6629a8a6e29583fa46c888213088c21a9823a000878a155986661f982a51d97e21d685ee59e401f06e8a66295801e232800e05983be077401f007839607e867607f801e378986661b868230c81ba0f98b0a2998a6a29b84760fe84be60a86ea51d843261f8c6a018825a000875a1759679007c1fa30c801e10a816612a401f0078166000401f07e81fe02a825601f86760f98a060f79f0e26297f661c986661e97e2092806e201875a04d845e3ec801e027816d095c38661b420f62686aa60d416f05b805507fc16617e81fd07ec20e059800202281ba21a8b0a2998af229583be0e188ca22f8de2138819a0d590620bf802215981f903dc3e62818a6629588c222f83fa03d420f05981ff06e800e077c02a12a416706e83e62c28a062998af2295a20a0d582c222140f703d816506ec1de3a081ba26e89d60f98b0a2bc808a24481fe0fe844a0fd84c213984aa0518356126884a1fc41ff06e891202281de3a089d221a83e62818a6629588ca08384aa05181fe015420f2c28af286f802208381fa1598072) (ReplayFast.packedGroup 6 0xea80220028d8e6e29b9e03b9b4100fc7f600780320ef83e60158902009800e25f804e1f3803e0dd870e002837212d84166bd8efa3568d8636581aa7b499f207585d20a881e63d3403f003803e00883be18b820608d83aa091846a2319f363d3804648a878e01e8935013c00e797803f08984e20dd403301584d1007c00e110804e200834a003801e01480b9007c04e200839a008800e013801e1698902009805a1e982c620083b200f8a3209187ce3858c4600c8efa4ee809254a972a524969e26d82da29340331e985a61e3805e12c94224ce85fe14682d600c83fa655405f0c7a2160d89ea2421805e0e393d226a91d9017c3623dd8f4226d909e78496c9016c04e1fc405302980b100fc0220e683b200387ce0148ef61e383525a693b600f95262a7812e1429735014c1e23bf83525b5940e5588a9e04b850a5e5404f01383ba00395fe01383ba1ca800e0fc8065013c7321ca8902009800e01585a61a085a601f802248a8faa19f83f60ea8ea60c1861232b8e3a35b81ce5eb4047008800e48a87ce06786f61be8351010dfe251c403f3bf96e1009c00e00f804e003803e00980b6062800d00fc00e01189ae011800e009890202d803e010821e0089e5e07484ee1a2867201b8215011c00e00f890200980b61f98011010c02600387321fa80b63af8b9e37b403f009800e169803e02180bd00fc5a6022800e12a805200982c620087f200883420d389020cd82461058032322826a017a15d00cc342169808a12a808e0c18ed63628d8635b804275640272408032009800e38d803e3bc8f9607092ea093955e1ec85ea122403f009800e0c0804e2f2803e10880c21f782f500cc00e11080321ca804637283b21fc800e1f38902018404700c872a38d800e1398022011809a19d805a35b9a3224081c1016dda61599cd9011c0321389e5e003802213984b61ca8e46027868a19d890200381d213b86fe1f986de01140330f9800e01683aa0fc80320dd817606f837a30c80c900cc00e0fc806a00c40cb00383760ee81860588206089823611682ea23180d616b87161f781560c240bf1cc80b70cd802101ac00e1ca868211c844a2ea81f601f802238e8305018c02207480461bf801f00785661559d29015c44200340475c4878e5b7403f0e8841e0c0804603140370038b561118019007dcaa15c9cdd000c80200a80060f98d12008800e00f8bbe0158002155957e00d801e8968aa224498660a8810661d40573eb832e06d403f2d5829600f8dda3b04003001801a000805a00d8dc900fc2960909f1900dcb5639e81167fb401b033800601684e279780861fd84e61e7862e10583e62d588ee39e9fee1f4a09a3428dda1a282923b7891224780360a884e612d84e2006803e01a80ca015881a6a14057391990e6d281126b9403f28299dd006c1ae67b8d8667a40072d59fee001801a0d2868e1a7834206481723a08d0a2418eb61b080b60d6a07a1f980d9006c03e001819205c81863a08b5620092320398d0a34489120dd80620068b0a2e683460c98dda7eb82220aa82e203e82b638c886629f8ad60ab80fe7f3401b00180e620081863a0837624189123448d0a81e803e06481722d580ea7a7827e01887f639f8eb60a2869202f80560b882ba4eb844e86e826e006850d03ac0ea1b0403f3a083c200f89ad001c0f63a08006169835a39e86c103dce820d0800622840eb0658001015c71a098826648c89220a2869e1a482e201582b60a086d20b288662b58b61039c9ae3a040db368866237e866e09940c721ca16d02ec02e00840a33a48339026c09e0358e4615985c5020d5e648a800e0dd8902061802901dcce685b823e1a740472bf8b0a0cb8045017c14a80b40137b8838203d800e3be80da7c78e8a2c18afa56e8cda4028e1603983e6028810219d8c32011826a0a88c5e30c80ea003868a0f98b162be8356091808a02683ba0e6817e119818e311848e1fc816a08780c627a81d60468a8217e801202e808268799d640f81f20178075040c3e67c78e8a56e8cda04040f70369f1e3a295ba336800e03983e603d81030b7824503dc3e60039f1e3a28b162c18afa56e8cda34d9ee24028e160e0867630c868a011826a0a88c5e03a845a73497325a5973e18089761258356093822e548933e4ec40eb0f9800e022837a0638c4684181c613640a33a28cda0af82b202840db0039ee203640e756e83820409f1e3a295ba03985a640287321fd822e0d284121a78df20a88299039c1867c78e8a40295ba1cc8a321fd834a7eb869e0b48df281282a213640db09d8095029c5721599a9901fc0a601f403316984720fd8c3200c40b36a885566aa403300c80a604982120c5407f740807e75a40a774085721559d1901fc5667314077029862640840730e7815e39740530f983ee16940430d3843900bc00e00b872a010805208d8375014c02e01087ea1f784d5010c02e010867e01f83e6012808a0268baa01483d200381420364053003847e))) (q (ReplayFast.packedGroup 5 0x88af22d48075008c00a009802a00080161f9832e003802212e403300aa07a000402b0f0802600284d203480260028b3e00a80ae00387e61008a562e0402b00387f20f18401009c04a00a80238978001006c7f60d280020cb878600287f2001800e1a78e1205780c5005c14600383c601c8801002c0120058002861800e0058002004800a0d380a1005c3c2002c00a00384722ea81f6005801a007c0121fd401b1f786661de802e0004017003800a0e495fd002c00a004c02e1f18001002c00a0f9800e005801a051832e2d6872a0da80121fc401b8618009005c00e002808a101a185004cbaa2ee8bca00582e5002c0021ca80ad001cf2e000c00e002802a2d6800630a800217e8de20059e5e0088012007801a00984e611484920c68b160c8803200e803680b831100dc0060028c2a004800e00d8012001800a30a80020078de20089e5e003801600a8b5a00984520c8831a00684e612483ca2c585fa00c803a00f812e0c9800e115802a88ba02e02a866206c893e03882f900fc5fa508949251b89b61ec81a22bb403b003800a0018c2a00880121e3803702581c100cc1d200c878e05495225a5829e0d78f763d08c725c881b202a40335d5955e5b487b214681a2094a2365dc8d3a81597a1009c0060e48009007c00e05d862e0de401b004800a00180020058c2a00a8b5a00384521248b1680b8fa9004c002002803600a40030018012021800a0078001004c00a001801230a802a2d6800e0d084922a88451004c00e37284e9001c00e004801e00680061f888a1001c00a004801e006872e00987161cc872a003802a06189060d680062d687fa0d0834a397869a369866200e843e121842e7dd9bb5009c00e00a835a0018b5a30888a20d08451006c01e004800e002802a0d680060068801007c00e0df8009004c00a003837e004401b244891e0d28436103869d004c00a00a801a003801e1ca80261f98011009c00a003872a00981da0254027002800e115802a2d68a3a0bd8c227e98192088401f003800a00a81860dd40130d29fae1a78c2210982f1002c026240801e015800a00c800e1f9848a008839a1f9800e0048f4e7cd87b21e3831100cc01e00287ea0d29fae0e683ba1f9805617e8902009800e008803210580120bc9f363ea8f4e34d878e14683120c7813d00cc0220ef839a0ee83b21fa85fa0039f0e091809a020835200c878e7cd40335039562037804203c400b015800e00c803e1ca86661a0867e) (ReplayFast.packedGroup 2 0x60ee801e002802e00087de8618e2a837400b00183ba00487f9001c02e000800600387c60f39e39001c026001800a00385a61fa89ad001c00600a80021f1a185001c02a003803200181460e78019001c00e002802600a801605780320018e12))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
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
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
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
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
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
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h94 h96 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27046 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z906,(zp true [7,41,61] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R u96 (R Z1677 u94 94) 96) u128 128),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R (R u96 (R Z1677 u94 94) 96) u128 128),(R (R u96 (R Z1677 u94 94) 96) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z181,(m.conC 1 (by decide)),Z181,Z181⟩,⟨Z1036,(zp true [14,21,61] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1975,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,⟨Z2754,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u70 Z381 70),(zp true [21,47] [32] 0 1 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1205 56),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨Z611,(zp true [7,11,26] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1433,(zp true [26,38,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (R (R (zl 63 0 [62,61,59,47,31] (by decide)) u32 32) u63 63) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 37 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z962,(zp true [11,19,61] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1780,(zp false [20,27] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,20,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [7,59] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1091 u87 87),(zp true [14,37,61] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,(zp false [3,18,27] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u127 Z2830 127),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z398,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),Z398,Z398⟩,⟨(R Z1278 u26 26),(zp true [21,35,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.1.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u96 Z1456 96),(zp true [28,38,59] [] 0 0 (by decide)),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨bk109.2.2.1.1.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z996,(zp true [11,26,61] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1856,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨Z2652,(zp false [18,27,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zp true [14,21] [32] 0 1 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1124 70),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u56 Z2055 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2856 56),(zp false [24,30,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [28,59] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1348 90),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2242,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z772 u111 111),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1515 u94 94),(zp true [37,41,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1019,(zp true [11,41,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1885,(zp false [33,57] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z348,(zp true [19,28] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1155,(zp true [19,35,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2079,(zp false [3,39,54] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R Z2971 u26 26),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [38,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1388,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1388,Z1388⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u96 (R u78 Z819 78) 96),(zp true [7,35,38] [] 0 0 (by decide)),(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨(R u96 Z1601 96),(zp false [3,27] [40] 1 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u90 Z923 90),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z186,(zp true [7,11] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1040,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1040,Z1040⟩,⟨(R u70 Z1985 70),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2777,(zp false [20,51,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z385,(zp true [21,61] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1213,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1213,Z1213⟩,⟨Z2175,(zp false [6,18,24] [] 0 0 (by decide)),Z2175,Z2175⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z616,(zp true [7,11,38] [] 0 0 (by decide)),Z616,Z616⟩,⟨(R (R Z1439 u26 26) u32 32),(zp true [26,47,61] [] 0 0 (by decide)),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z983 u87 87),(zp true [11,21,59] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1807,(zp false [20,39] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,19] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1096,(zp true [14,41,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2041,(zp false [3,18,57] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2843 56),(zp false [23,30,53] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1284 90),(zp true [21,37,61] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2225 43),(zp false [6,27,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [7,19,37] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1467,(zp true [28,47,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 10 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1000,(zp true [11,28,61] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1866,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1866,Z1866⟩,⟨Z2668,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [14,38] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u70 Z1131 70),(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2060,(zp false [3,27,54] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [35,37] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨(R Z776 u111 111),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(zp true [37,47,61] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1023,(zp true [11,47,61] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1889,(zp false [51,57] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zp true [19,47] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1160,(zp true [19,37,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2086,(zp false [3,53,57] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u90 Z2976 90),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,(zp true [38,61] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1399,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1399,Z1399⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩,⟨⟨(R u96 Z823 96),(zp true [7,35,61] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u127 (R u96 Z1608 96) 127),(zp false [3,39] [46] 0 0 (by decide)),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z936,(zp true [11,14,61] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1754,(zp false [17,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z190,Z190⟩,⟨Z1064,(zp true [14,28,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u70 Z1989 70),(zp false [3,17,18] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2782 u120 120),(zp false [23,24,30] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u70 Z390 70),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u96 Z1238 96),(zp true [21,26,61] [] 0 0 (by decide)),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2179,(zp false [6,18,51] [] 0 0 (by decide)),Z2179,Z2179⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,11,61] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1446 96),(zp true [28,35,47] [] 0 0 (by decide)),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z988 u87 87),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1102,(zp true [14,59,61] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z2047 u111 111),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z455,(zp true [26,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1306,(zp true [21,41,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨(R Z747 u16 16),(zp true [7,19,59] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1475,(zp true [35,37,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1004,(zp true [11,35,61] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1876,(zp false [27,54] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2675 u120 120),(zp false [18,33,51] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z308,(zp true [14,59] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u70 Z1140 70),(zp true [19,26,47] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2064,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2064,Z2064⟩,⟨bk113.2.2.2.1.2.1,(zp false [27,33,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1360,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨Z808,(zp true [7,26,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(zp true [38,47,61] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2505 49),(zp false [17,18,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 57 4 (by decide)),Z159,Z159⟩,⟨Z1027,(zp true [14,19,37] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,27,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z363,(zp true [19,61] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1164,(zp true [19,41,61] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z2096 u120 120),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2983,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩⟩,⟨⟨Z589,(zp true [47,59] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1408,(zp true [26,28,59] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,37,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u96 Z1657 96),(zp false [6,23] [40] 1 0 (by decide)),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2521 113),(zp false [17,23,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z957,(zp true [11,19,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1772,(zp false [18,33] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z194,(zp true [7,41] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1076,(zp true [14,35,59] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z2017,(zp false [3,17,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2786 u120 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u70 Z394 70),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [21,28,61] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2204,(zp false [6,20,53] [] 0 0 (by decide)),Z2204,Z2204⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,14,47] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u96 (R u90 Z1452 90) 96),(zp true [28,37,47] [] 0 0 (by decide)),(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z992,(zp true [11,26,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1841,(zp false [23,33] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R u56 Z2645 56),(zp false [18,24,51] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [11,59] [16] 1 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1110,(zp true [19,21,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2051,(zp false [3,23,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2852 56),(zp false [24,27,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [28,38] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(zp true [21,47,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,30,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z752,(zp true [7,21,41] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1506,(zp true [35,47,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R Z2457 u16 16),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1009,(zp true [11,37,61] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1881,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨(R Z2679 u120 120),(zp false [20,23,30] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z330,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),Z330,Z330⟩,⟨Z1151,(zp true [19,28,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u56 Z2068 56),(zp false [3,33,39] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2958,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1371,Z1371⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u96 (R u78 Z815 78) 96),(zp true [7,28,47] [] 0 0 (by decide)),(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,⟨Z1586,(zp true [47,59,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 59 2 (by decide)),Z165,Z165⟩,⟨Z1032,(zp true [14,19,61] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1955,(zp false [3,6,39] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2734,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [21,28] [32] 0 1 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1172,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1172,Z1172⟩,⟨(R Z2101 u120 120),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2987 90),(zp false [33,39,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z599,(zp true [59,61] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1413,(zp true [26,35,61] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u64 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 64)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),(zp false [9,20] [40] 1 0 (by decide)),(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 29 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(zp true [7,47,59] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z183,(m.conC 7 (by decide)),Z183,Z183⟩,⟨Z1037,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1037,Z1037⟩,⟨(R u70 Z1979 70),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2759,(zp false [20,30,51] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u70 Z382 70),(zp true [21,59] [16] 1 0 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1207,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z612,(zp true [7,11,28] [] 0 0 (by decide)),Z612,Z612⟩,⟨(R (R Z1434 u26 26) u32 32),(zp true [26,41,59] [] 0 0 (by decide)),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z970,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨Z1781,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [7,61] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1093,(zp true [14,38,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2025,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2025,Z2025⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z406,(zp true [26,28] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1279 u26 26),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,23,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [7,19,26] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u96 Z1457 96),(zp true [28,38,61] [] 0 0 (by decide)),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 47 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z997,(zp true [11,28,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1858,(zp false [24,33] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2662,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1125,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1125,Z1125⟩,⟨(R u56 Z2057 56),(zp false [3,27,30] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [24,53,57] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [28,59] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1349 90),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R Z773 u111 111),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1516 u94 94),(zp true [37,41,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1020,(zp true [11,41,59] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1886,(zp false [39,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.1.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zp true [19,35] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1156,(zp true [19,35,61] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2080,(zp false [3,39,57] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z2972 u26 26),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [38,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1391,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u96 Z820 96),(zp true [7,35,41] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(m.conC 11 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u90 Z924 90),(zp true [11,14,38] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z187,(zp true [7,14] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1041,(zp true [14,26,47] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1986,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨Z2778,(zp false [20,51,57] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z387,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z387,Z387⟩,⟨(R u56 Z1217 56),(zp true [21,26,28] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2176,(zp false [6,18,27] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z617,(zp true [7,11,41] [] 0 0 (by decide)),Z617,Z617⟩,⟨(R u96 (R u90 Z1440 90) 96),(zp true [26,59,61] [] 0 0 (by decide)),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u87 87),(zp true [11,21,61] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,19] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1097,(zp true [14,41,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R Z2043 u111 111),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2844 56),(zp false [23,33,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1286 90),(zp true [21,38,47] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [7,19,38] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1468,(zp true [28,47,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.2.1.2.1.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1001,(zp true [11,35,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1869,(zp false [27,33] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2669,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [14,41] [32] 0 1 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u70 Z1133 70),(zp true [19,26,28] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u56 Z2061 56),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2863 56),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [35,38] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1541 u26 26) u32 32),(zp true [37,59,61] [] 0 0 (by decide)),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 57 1 (by decide)),Z139,Z139⟩,⟨Z1024,(zp true [11,59,61] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨bk45.1.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z353,(zp true [19,59] [16] 1 0 (by decide)),Z353,Z353⟩,⟨Z1161,(zp true [19,38,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2088,(zp false [6,9,39] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2978,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z579,(zp true [41,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1400,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z1400,Z1400⟩,⟨Z2294,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,37,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u127 Z1611 127),(zp false [3,51] [40] 1 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z941,(zp true [11,19,21] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1755,(zp false [18,20] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z191,(zp true [7,28] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1065,(zp true [14,28,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1990,(zp false [3,17,23] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1239,(zp true [21,28,38] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2201,(zp false [6,20,27] [] 0 0 (by decide)),Z2201,Z2201⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,14,19] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1448,(zp true [28,35,59] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z989,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z989,Z989⟩,⟨bk107.1.2.1.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zp true [11,38] [32] 0 1 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1104,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1104,Z1104⟩,⟨(R Z2048 u111 111),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [23,53,54] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z459,(zp true [28,35] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u90 Z1335 90),(zp true [21,41,59] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨(R Z748 u16 16),(zp true [7,19,61] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,(zp true [35,38,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1005,(zp true [11,37,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1877,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨(R Z2676 u120 120),(zp false [18,53,57] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z309,(zp true [14,61] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R Z1143 u94 94),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2065 56),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [27,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,61] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1361,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨(R u96 Z809 96),(zp true [7,26,61] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1572,(zp true [41,47,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 2 (by decide)),Z160,Z160⟩,⟨Z1028,(zp true [14,19,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,27,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(R (zp true [21,22] [32] 0 0 (by decide)) u87 87),Z372,Z372⟩,⟨Z1165,(zp true [19,47,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z2098 u120 120),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2984,(zp false [30,33,51] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z590 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1409,(zp true [26,28,61] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,37,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u96 Z1659 96),(zp false [6,27] [40] 1 0 (by decide)),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨Z2522,(zp false [17,23,51] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z958,(zp true [11,19,41] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1774,(zp false [18,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,41] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1077,(zp true [14,35,61] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z2018,(zp false [3,17,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2787,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1254,(zp true [21,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2206,(zp false [6,23,27] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 Z1453 90),(zp true [28,37,59] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 42 3 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z993,(zp true [11,26,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1847,(zp false [23,39] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨(R u56 Z2646 56),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zp true [11,59] [32] 0 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1113,(zp true [19,21,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u56 Z2052 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2853 56),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [28,41] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(zp true [21,59,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z756,(zp true [7,21,47] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1507,(zp true [35,59,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨Z2479,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2479,Z2479⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1016,(zp true [11,38,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1882,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1882,Z1882⟩,⟨(R Z2680 u120 120),(zp false [20,23,33] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z333,(zp true [19,26] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1152,(zp true [19,28,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u56 Z2069 56),(zp false [3,33,51] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2963,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1383,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u78 Z816 78),(zp true [7,28,59] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1589,(zp false [3,18] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 8 (by decide)),Z174,Z174⟩,⟨Z1033,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1033,Z1033⟩,⟨Z1964,(zp false [3,6,51] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2748 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,35] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1173,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1173,Z1173⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2988 90),(zp false [33,51,53] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z602,(zp true [7,11,14] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1421,(zp true [26,37,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨Z883,(zp true [7,38,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R u96 (R Z1674 u94 94) 96) u128 128),(zp false [9,23] [40] 1 0 (by decide)),(R (R u96 (R Z1674 u94 94) 96) u128 128),(R (R u96 (R Z1674 u94 94) 96) u128 128)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 30 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z908 u26 26),(zp true [7,47,61] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z184,(m.conC 6 (by decide)),Z184,Z184⟩,⟨Z1038,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1038,Z1038⟩,⟨Z1981,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1981,Z1981⟩,⟨Z2768,(zp false [20,30,53] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u70 Z383 70),(zp true [21,59] [32] 0 1 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1208 56),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,(zp false [6,17,53] [] 0 0 (by decide)),Z2155,Z2155⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z614,(zp true [7,11,35] [] 0 0 (by decide)),Z614,Z614⟩,⟨(R (R Z1435 u26 26) u32 32),(zp true [26,41,61] [] 0 0 (by decide)),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z971,(zp true [11,21,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1782,(zp false [20,30] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,23,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [7,61] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1094 u87 87),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2032,(zp false [3,18,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2841 56),(zp false [23,30,39] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,28] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [21,37,47] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,24,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [7,19,28] [] 0 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u96 Z1458 96),(zp true [28,41,59] [] 0 0 (by decide)),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 47 2 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z998,(zp true [11,28,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1862,(zp false [24,51] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2663,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z289 70),(zp true [14,35] [32] 0 1 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1127 70),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2058,(zp false [3,27,39] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [28,61] [16] 1 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1353 90),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨(R Z774 u111 111),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1517 u94 94),(zp true [37,41,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 55 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1021,(zp true [11,41,61] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1887,(zp false [39,54] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(zp true [19,38] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1158,(zp true [19,37,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2082,(zp false [3,51,53] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2973,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [38,59] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1394,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z1394,Z1394⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z821,(zp true [7,35,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u96 Z1604 96),(zp false [3,39] [40] 0 0 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 33 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u90 Z927 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1731,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z188,(zp true [7,19] [16] 1 0 (by decide)),Z188,Z188⟩,⟨Z1044,(zp true [14,26,59] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u70 Z1987 70),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2780,(zp false [20,53,57] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z388,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z388,Z388⟩,⟨(R u56 Z1220 56),(zp true [21,26,47] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z618,(zp true [7,11,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u90 Z1441 90),(zp true [28,35,38] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 38 5 (by decide)),Z35,Z35⟩,⟨(R Z985 u87 87),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1099,(zp true [14,47,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R Z2044 u111 111),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [23,39,53] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,59] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 Z1287 90),(zp true [21,38,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨Z724,(zp true [7,19,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1471,(zp true [28,59,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1002,(zp true [11,35,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1873,(zp false [27,51] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2670,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z296 70),(zp true [14,47] [16] 1 0 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1134,(zp true [19,26,35] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z2062,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨Z2893,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z512,(zp true [35,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u96 (R u78 Z806 78) 96),(zp true [7,26,41] [] 0 0 (by decide)),(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(zp true [38,41,61] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 57 2 (by decide)),Z141,Z141⟩,⟨Z1025,(zp true [14,19,21] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk109.1.1.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z359,(zp true [19,59] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1162,(zp true [19,38,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2090,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,⟨(R u90 Z2979 90),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [41,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(zp true [26,28,35] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,37,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u127 Z1614 127),(zp false [3,57] [40] 1 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z953,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z953,Z953⟩,⟨Z1756,(zp false [18,23] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z192,(zp true [7,35] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1067,(zp true [14,28,61] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1996,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨(R Z2784 u120 120),(zp false [23,27,53] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u70 Z392 70),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1241 96),(zp true [21,28,47] [] 0 0 (by decide)),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 (R u90 Z1450 90) 96),(zp true [28,35,61] [] 0 0 (by decide)),(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z990,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z990,Z990⟩,⟨Z1837,(zp false [23,27] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2626,(zp false [18,23,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u70 Z277 70),(zp true [11,47] [16] 1 0 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1106,(zp true [19,21,28] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2049,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u56 Z2850 56),(zp false [23,53,57] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [28,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(zp true [21,41,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1490,(zp true [35,41,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1006,(zp true [11,37,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1879,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R Z2677 u120 120),(zp false [20,23,27] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z310,(zp true [14,61] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1149,(zp true [19,26,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u56 Z2066 56),(zp false [3,30,39] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(zp false [27,53,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [35,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1362,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨(R u96 Z811 96),(zp true [7,28,35] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1583,(zp true [41,47,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 59 0 (by decide)),Z161,Z161⟩,⟨Z1030,(zp true [14,19,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1939,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1166,(zp true [19,47,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R Z2099 u120 120),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2985 90),(zp false [30,51,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z593,(zp true [47,61] [16] 1 0 (by decide)),Z593,Z593⟩,⟨Z1410,(zp true [26,35,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,38,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u96 Z1668 96),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z959,(zp true [11,19,47] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1778,(zp false [20,23] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨Z2574,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [7,47] [16] 1 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1089 u87 87),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2020,(zp false [3,18,23] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2797 56),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z396,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z396,Z396⟩,⟨(R Z1275 u26 26),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,14,61] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 Z1454 90),(zp true [28,37,61] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 44 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z994,(zp true [11,26,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1850,(zp false [23,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(zp false [18,27,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 Z285 70),(zp true [11,61] [32] 0 1 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1119 u6 6),(zp true [19,21,59] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2053,(zp false [3,24,39] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [28,47] [16] 1 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1343 90),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨Z758,(zp true [7,21,59] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R Z1513 u94 94),(zp true [37,38,41] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1017,(zp true [11,38,59] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1883,(zp false [33,51] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2681,(zp false [20,23,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z335,(zp true [19,26] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1153,(zp true [19,35,41] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2076,(zp false [3,39,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R Z2968 u26 26),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [37,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1385,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u96 (R u78 Z817 78) 96),(zp true [7,28,61] [] 0 0 (by decide)),(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨(R (R Z1594 u32 32) u63 63),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 59 5 (by decide)),Z175,Z175⟩,⟨Z1034,(zp true [14,21,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R Z1969 u6 6),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2749 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [21,41] [32] 0 1 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1201,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u90 Z2990 90),(zp false [51,53,54] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z605,(zp true [7,11,19] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1422,(zp true [26,37,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64)⟩,⟨⟨(R Z904 u26 26),(zp true [7,41,47] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),(zp false [9,53] [40] 1 0 (by decide)),(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,⟨bk49.1.2.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 30 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z920 90),(zp true [7,59,61] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 63 5 (by decide)),Z185,Z185⟩,⟨Z1039,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1039,Z1039⟩,⟨(R u70 Z1982 70),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,(zp false [20,39,53] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z384,(zp true [21,61] [16] 1 0 (by decide)),Z384,Z384⟩,⟨(R u56 Z1211 56),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2174,(zp false [6,18,20] [] 0 0 (by decide)),Z2174,Z2174⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z615,(zp true [7,11,37] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R Z1438 u32 32),(zp true [26,47,59] [] 0 0 (by decide)),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z982,(zp true [11,21,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1095,(zp true [14,38,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2038,(zp false [3,18,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [23,30,51] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1283 90),(zp true [21,37,59] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [7,19,35] [] 0 0 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1466,(zp true [28,41,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 47 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z999,(zp true [11,28,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1863,(zp false [24,53] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2664,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [14,37] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1128,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1128,Z1128⟩,⟨(R u56 Z2059 56),(zp false [3,27,51] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2859 56),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [28,61] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨(R Z775 u111 111),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1528,(zp true [37,47,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 9 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1022,(zp true [11,47,59] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1888,(zp false [51,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(zp true [19,47] [16] 1 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1159,(zp true [19,37,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2084,(zp false [3,51,57] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2975,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z559,(zp true [38,59] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1397,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u96 Z822 96),(zp true [7,35,59] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u127 (R u96 Z1605 96) 127),(zp false [3,39] [40] 1 0 (by decide)),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(zp true [11,14,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1742,(zp false [17,39] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z189,(zp true [7,19] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1063,(zp true [14,26,61] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u70 Z1988 70),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2781 u120 120),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z389,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z389,Z389⟩,⟨(R Z1222 u32 32),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2178,(zp false [6,18,39] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,11,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u90 Z1442 90),(zp true [28,35,41] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2329,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z986,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z986,Z986⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1100,(zp true [14,47,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R Z2046 u111 111),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2847 56),(zp false [23,51,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u90 Z1290 90),(zp true [21,38,61] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R Z746 u16 16),(zp true [7,19,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1474,(zp true [35,37,38] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 48 3 (by decide)),Z88,Z88⟩,⟨Z1003,(zp true [11,35,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1875,(zp false [27,53] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2674,(zp false [18,30,57] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z300,(zp true [14,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u70 Z1137 70),(zp true [19,26,41] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u56 Z2063 56),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk49.2.2.2.1.1,(zp false [27,30,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [35,59] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u78 Z807 78),(zp true [7,26,47] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [38,47,59] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 57 3 (by decide)),Z158,Z158⟩,⟨Z1026,(zp true [14,19,35] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨bk109.1.1.2.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z360,(zp true [19,61] [16] 1 0 (by decide)),Z360,Z360⟩,⟨Z1163,(zp true [19,41,59] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2093,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,⟨(R u90 Z2982 90),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [41,61] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,(zp true [26,28,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,37,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u96 Z1656 96),(zp false [6,20] [40] 1 0 (by decide)),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨bk113.1.1.1.1.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 34 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z954,(zp true [11,19,26] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1768,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1768,Z1768⟩,⟨bk113.2.1.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z193,(zp true [7,38] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1068,(zp true [14,35,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z2006,(zp false [3,17,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2785,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u70 Z393 70),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u96 Z1244 96),(zp true [21,28,59] [] 0 0 (by decide)),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(zp false [6,20,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,14,41] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 (R u90 Z1451 90) 96),(zp true [28,37,41] [] 0 0 (by decide)),(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z991,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨Z1840,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1840,Z1840⟩,⟨Z2628,(zp false [18,24,27] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1108,(zp true [19,21,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2050,(zp false [3,23,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [24,27,30] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [28,37] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),(zp true [21,47,59] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z750,(zp true [7,21,35] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1503,(zp true [35,47,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨Z2435,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2435,Z2435⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 51 3 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1008,(zp true [11,37,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1880,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨Z2678,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨Z320,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),Z320,Z320⟩,⟨Z1150,(zp true [19,28,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2067,(zp false [3,30,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2946,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1365,Z1365⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨(R u96 Z813 96),(zp true [7,28,41] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1584,(zp true [41,59,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 59 1 (by decide)),Z164,Z164⟩,⟨Z1031,(zp true [14,19,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1943,(zp false [3,6,30] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2731,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [21,28] [16] 1 0 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1167,(zp true [19,59,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z2100 u120 120),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2986,(zp false [30,53,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z596,(zp true [47,61] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1411,(zp true [26,35,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,38,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u96 (R Z1672 u94 94) 96),(zp false [6,51] [40] 1 0 (by decide)),(R u96 (R Z1672 u94 94) 96),(R u96 (R Z1672 u94 94) 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z960,(zp true [11,19,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1779,(zp false [20,24] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨Z2575,(zp false [18,20,30] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [7,47] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1090 u87 87),(zp true [14,37,47] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2021,(zp false [3,18,24] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u127 Z2827 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z397,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),Z397,Z397⟩,⟨(R Z1276 u26 26),(zp true [21,35,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,23,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R u78 Z698 78),(zp true [7,19,21] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 Z1455 90),(zp true [28,38,47] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 44 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z995,(zp true [11,26,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1853,(zp false [23,54] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2648,(zp false [18,27,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z286 70),(zp true [14,19] [32] 0 1 (by decide)),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1122,(zp true [19,21,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z2054,(zp false [3,24,51] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [24,30,51] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1347 90),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,51,53] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z767,(zp true [7,21,61] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R Z1514 u94 94),(zp true [37,38,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2483 u111 111),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1018,(zp true [11,38,61] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1884,(zp false [33,53] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z347 u87 87),(zp true [19,28] [16] 1 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1154,(zp true [19,35,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2077,(zp false [3,39,53] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2970 u26 26),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [37,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1387,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1387,Z1387⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u78 Z818 78),(zp true [7,35,37] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u96 Z1599 96),(zp false [3,24] [40] 1 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 0 (by decide)),Z177,Z177⟩,⟨Z1035,(zp true [14,21,59] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u70 Z1973 70),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u56 Z2750 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u70 Z380 70),(zp true [21,47] [16] 1 0 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1204,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2991 90),(zp false [51,53,57] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z608,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z608,Z608⟩,⟨Z1423,(zp true [26,38,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64)⟩,⟨⟨(R Z905 u26 26),(zp true [7,41,59] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R u96 Z1676 96) u128 128),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 29 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
