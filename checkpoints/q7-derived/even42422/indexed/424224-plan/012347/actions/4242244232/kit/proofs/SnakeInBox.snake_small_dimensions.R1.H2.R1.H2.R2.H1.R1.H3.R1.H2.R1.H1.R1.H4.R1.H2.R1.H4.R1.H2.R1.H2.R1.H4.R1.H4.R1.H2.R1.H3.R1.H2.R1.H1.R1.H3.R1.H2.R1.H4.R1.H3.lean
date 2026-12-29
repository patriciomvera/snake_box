import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s27618 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13424763366416) (lf 3589) (lf 3589)) (node (lf 30241275537) (lf 8741136799678480) (lf 30241275537) (lf 30241275537)) (node (lf 19696141) (lf 30089966636) (lf 19696141) (lf 19696141)) (node (lf 32005804240) (lf 6909212438330380) (lf 32005804240) (lf 32005804240))) (node (node (lf 9808650761) (lf 13770109259806) (lf 9808650761) (lf 9808650761)) (node (lf 15966585310344) (lf 14588952215576) (lf 15966585310344) (lf 15966585310344)) (node (lf 8600133718083732) (lf 17066889347126) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975467) (lf 13491876431914) (lf 66975467) (lf 66975467))) (node (node (lf 10877042234502) (lf 28505319482) (lf 10877042234502) (lf 10877042234502)) (node (lf 91813) (lf 30089966620) (lf 91813) (lf 91813)) (node (lf 128667) (lf 8953900622737486) (lf 128667) (lf 128667)) (node (lf 217375) (lf 13491852308522) (lf 217375) (lf 217375))) (node (node (lf 77335) (lf 14587878455312) (lf 77335) (lf 77335)) (node (lf 34275683999) (lf 8739901728136222) (lf 34275683999) (lf 34275683999)) (node (lf 27577895) (lf 7328538151626760) (lf 27577895) (lf 27577895)) (lf 221517))) (node (node (node (lf 75403) (lf 11566789447704) (lf 75403) (lf 75403)) (node (lf 10280714513697314) (lf 10878093638680) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 32132931215) (lf 17070110579756) (lf 32132931215) (lf 32132931215)) (node (lf 125683) (lf 13075775778830) (lf 125683) (lf 125683))) (node (node (lf 27022144137) (lf 13770111881256) (lf 27022144137) (lf 27022144137)) (node (lf 14641550861) (lf 8952244107526168) (lf 14641550861) (lf 14641550861)) (node (lf 108183) (lf 8953897401511990) (lf 108183) (lf 108183)) (node (lf 33354305) (lf 16241729263666) (lf 33354305) (lf 33354305))) (node (node (lf 9575653213214728) (lf 34134096960) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 5588619149531696150) (lf 17482429013020) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114383) (lf 29967282188) (lf 114383) (lf 114383)) (node (lf 204075) (lf 7331842055243824) (lf 204075) (lf 204075))) (node (node (lf 3361483273) (lf 7892863572529168) (lf 3361483273) (lf 3361483273)) (node (lf 22319685) (lf 17065010288680) (lf 22319685) (lf 22319685)) (node (lf 12674634408300584) (lf 7330462296989704) (lf 12674634408300584) (lf 12674634408300584)) (lf 210267))) (node (node (node (lf 18106885) (lf 14590446446616) (lf 18106885) (lf 18106885)) (node (lf 15828072088710) (lf 20413175832) (lf 15828072088710) (lf 15828072088710)) (node (lf 25469457) (lf 16806958) (lf 25469457) (lf 25469457)) (node (lf 65400563) (lf 7329639273875476) (lf 65400563) (lf 65400563))) (node (node (lf 53288587) (lf 33328787500) (lf 53288587) (lf 53288587)) (node (lf 6319525391) (lf 13766462820380) (lf 6319525391) (lf 6319525391)) (node (lf 23368217) (lf 17483234322490) (lf 23368217) (lf 23368217)) (node (lf 222127) (lf 16799269709932) (lf 222127) (lf 222127))) (node (node (lf 23798817417) (lf 17070935568468) (lf 23798817417) (lf 23798817417)) (node (lf 16257413657) (lf 14177439078430) (lf 16257413657) (lf 16257413657)) (node (lf 58947) (lf 27959273040) (lf 58947) (lf 58947)) (lf 214327)) (node (node (lf 14864921995400) (lf 17061789064208) (lf 14864921995400) (lf 14864921995400)) (node (lf 5876288089845695494) (lf 17477328732200) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62248619) (lf 7328538688497676) (lf 62248619) (lf 62248619)) (lf 207209))) (node (node (node (lf 10231303) (lf 27700010012) (lf 10231303) (lf 10231303)) (node (lf 14107828777) (lf 17475181239320) (lf 14107828777) (lf 14107828777)) (node (lf 42515) (lf 15421642156078) (lf 42515) (lf 42515)) (node (lf 16271069753) (lf 16377289169956) (lf 16271069753) (lf 16271069753))) (node (node (lf 37821060) (lf 26220199990) (lf 37821060) (lf 37821060)) (node (lf 6588486161) (lf 16800796) (lf 6588486161) (lf 6588486161)) (node (lf 48667) (lf 17072526508096) (lf 48667) (lf 48667)) (node (lf 205077) (lf 7330054006658086) (lf 205077) (lf 205077))) (node (node (lf 3898878483) (lf 10464703033360) (lf 3898878483) (lf 3898878483)) (node (lf 8740695599) (lf 8949358694788126) (lf 8740695599) (lf 8740695599)) (node (lf 30726757) (lf 14527773057072) (lf 30726757) (lf 30726757)) (lf 200005)) (node (node (lf 81439) (lf 14175560040464) (lf 81439) (lf 81439)) (node (lf 28104297097) (lf 27669322796) (lf 28104297097) (lf 28104297097)) (node (lf 12886153764588622) (lf 8314800625960972) (lf 12886153764588622) (lf 12886153764588622)) (lf 213919)))) (node (node (node (node (lf 9739) (lf 13770105589776) (lf 9739) (lf 9739)) (node (lf 30107057296) (lf 20412643352) (lf 30107057296) (lf 30107057296)) (node (lf 11688645606020164) (lf 27669332012) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 31736307888) (lf 8600948529221644) (lf 31736307888) (lf 31736307888))) (node (node (lf 4758337232222555140) (lf 15419376713758) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372023466279846922) (lf 7472851201331224) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 42567) (lf 7895067696074806) (lf 42567) (lf 42567)) (node (lf 125661) (lf 16790411339818) (lf 125661) (lf 125661))) (node (node (lf 14177456166022) (lf 33328787514) (lf 14177456166022) (lf 14177456166022)) (node (lf 64317077) (lf 27669331996) (lf 64317077) (lf 64317077)) (node (lf 25475613) (lf 8953903038656608) (lf 25475613) (lf 25475613)) (node (lf 199973) (lf 8175853869497386) (lf 199973) (lf 199973))) (node (node (lf 14433815) (lf 10877016226832) (lf 14433815) (lf 14433815)) (node (lf 66682526) (lf 8951420279105566) (lf 66682526) (lf 66682526)) (node (lf 27037223) (lf 12116138418184) (lf 27037223) (lf 27037223)) (lf 216399))) (node (node (node (lf 99987) (lf 21917359128) (lf 99987) (lf 99987)) (node (lf 60117669) (lf 8736602387921944) (lf 60117669) (lf 60117669)) (node (lf 8389164252632206) (lf 17483234322476) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65399525) (lf 11428946791444) (lf 65399525) (lf 65399525))) (node (node (lf 7048439726935172) (lf 42753068) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641547789) (lf 21223193628) (lf 14641547789) (lf 14641547789)) (node (lf 102039) (lf 30089969722) (lf 102039) (lf 102039)) (node (lf 51571114048) (lf 31180509240) (lf 51571114048) (lf 51571114048))) (node (node (lf 28089589389) (lf 15420057501768) (lf 28089589389) (lf 28089589389)) (node (lf 33201942183) (lf 17072526508060) (lf 33201942183) (lf 33201942183)) (node (lf 12391577405141072) (lf 14522663851022) (lf 12391577405141072) (lf 12391577405141072)) (lf 220461)) (node (node (lf 11960332821) (lf 12526286297104) (lf 11960332821) (lf 11960332821)) (node (lf 5840189336398889988) (lf 17065010289704) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61197001) (lf 15961199505416) (lf 61197001) (lf 61197001)) (lf 211297))) (node (node (node (lf 51712645) (lf 17064347627544) (lf 51712645) (lf 51712645)) (node (lf 7661178405) (lf 13764315338776) (lf 7661178405) (lf 7661178405)) (node (lf 28105872017) (lf 34124362798) (lf 28105872017) (lf 28105872017)) (node (lf 66973427) (lf 6697145205284884) (lf 66973427) (lf 66973427))) (node (node (lf 72205) (lf 26220194862) (lf 72205) (lf 72205)) (node (lf 14910508559) (lf 12081180) (lf 14910508559) (lf 14910508559)) (node (lf 65385173) (lf 14183076237376) (lf 65385173) (lf 65385173)) (node (lf 208137) (lf 8315216164049956) (lf 208137) (lf 208137))) (node (node (lf 6203464102779016) (lf 17072537792608) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 10985778093510680) (lf 17475986544670) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 117443) (lf 14523476500522) (lf 117443) (lf 117443)) (lf 210235)) (node (node (lf 7616011) (lf 7260506942893072) (lf 7616011) (lf 7616011)) (node (lf 102985) (lf 7473265665678376) (lf 102985) (lf 102985)) (node (lf 65918635) (lf 12116139466764) (lf 65918635) (lf 65918635)) (lf 197999))) (node (node (node (lf 43851399) (lf 30115938332) (lf 43851399) (lf 43851399)) (node (lf 22726658697) (lf 7260508016634904) (lf 22726658697) (lf 22726658697)) (node (lf 108179) (lf 17484844941358) (lf 108179) (lf 108179)) (node (lf 33484826840) (lf 12254388970534) (lf 33484826840) (lf 33484826840))) (node (node (lf 6312697351) (lf 14594749278262) (lf 6312697351) (lf 6312697351)) (node (lf 10700453749739536) (lf 33317477404) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 38427) (lf 8739907365280840) (lf 38427) (lf 38427)) (node (lf 214297) (lf 7330466323521574) (lf 214297) (lf 214297))) (node (node (lf 11416121877) (lf 7469551592681488) (lf 11416121877) (lf 11416121877)) (node (lf 17062723119) (lf 17063668118558) (lf 17062723119) (lf 17062723119)) (node (lf 30722597) (lf 16797534316612) (lf 30722597) (lf 30722597)) (lf 206151)) (node (node (lf 10069198377856014) (lf 17474107506704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8177095005538440) (lf 34124356652) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62770895) (lf 11701116228620) (lf 62770895) (lf 62770895)) (lf 217471)))) (node (node (node (node (lf 71301) (lf 15415078076432) (lf 71301) (lf 71301)) (node (lf 22051) (lf 20417886232) (lf 22051) (lf 22051)) (node (lf 11688645606017036) (lf 34124365868) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 125557) (lf 12116139991054) (lf 125557) (lf 125557))) (node (node (lf 20573393543) (lf 17068644167710) (lf 20573393543) (lf 20573393543)) (node (lf 31451858058) (lf 7473263518194712) (lf 31451858058) (lf 31451858058)) (node (lf 6165082517612825622) (lf 7895480012938294) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33349183) (lf 14317315465264) (lf 33349183) (lf 33349183))) (node (node (lf 6581132809) (lf 26894700608) (lf 6581132809) (lf 6581132809)) (node (lf 64309909) (lf 34124365852) (lf 64309909) (lf 64309909)) (node (lf 59095765) (lf 18275397640) (lf 59095765) (lf 59095765)) (node (lf 208165) (lf 13080339181616) (lf 208165) (lf 208165))) (node (node (lf 40185479) (lf 7892176377756688) (lf 40185479) (lf 40185479)) (node (lf 21998972989488) (lf 22560659496) (lf 21998972989488) (lf 21998972989488)) (node (lf 60657319) (lf 14315161690120) (lf 60657319) (lf 60657319)) (lf 212309))) (node (node (node (lf 5509637) (lf 20417889816) (lf 5509637) (lf 5509637)) (node (lf 7394315783) (lf 11565288411160) (lf 7394315783) (lf 7394315783)) (node (lf 21274185) (lf 24442858542) (lf 21274185) (lf 21274185)) (node (lf 125653) (lf 21513662484) (lf 125653) (lf 125653))) (node (node (lf 3938827) (lf 17596460) (lf 3938827) (lf 3938827)) (node (lf 8468586027) (lf 15414394371100) (lf 8468586027) (lf 8468586027)) (node (lf 25473621) (lf 15420031537210) (lf 25473621) (lf 25473621)) (node (lf 201987) (lf 14319999819844) (lf 201987) (lf 201987))) (node (node (lf 23798817423) (lf 17481641819208) (lf 23798817423) (lf 23798817423)) (node (lf 8739122729) (lf 7470652983365662) (lf 8739122729) (lf 8739122729)) (node (lf 7931769028452512) (lf 22053692964) (lf 7931769028452512) (lf 7931769028452512)) (lf 203057)) (node (node (lf 9857679021583368) (lf 14175560030224) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 15694935983236) (lf 7893828866436136) (lf 15694935983236) (lf 15694935983236)) (node (lf 65393321) (lf 8177086256685064) (lf 65393321) (lf 65393321)) (lf 218465))) (node (node (node (lf 43330181) (lf 26213891100) (lf 43330181) (lf 43330181)) (node (lf 14107824679) (lf 17062862805016) (lf 14107824679) (lf 14107824679)) (node (lf 59089609) (lf 30089969710) (lf 59089609) (lf 59089609)) (node (lf 8953906156129462) (lf 11704364717092) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11805197) (lf 30107549742) (lf 11805197) (lf 11805197)) (node (lf 5444222897855679502) (lf 26862442524) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 59093657) (lf 17481623703616) (lf 59093657) (lf 59093657)) (node (lf 211217) (lf 14315683868708) (lf 211217) (lf 211217))) (node (node (lf 7330465535301768) (lf 17484863044704) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 11056284949046314) (lf 14589757512734) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 124611) (lf 14526160865322) (lf 124611) (lf 124611)) (lf 211265)) (node (node (lf 41760395) (lf 8949356815739920) (lf 41760395) (lf 41760395)) (node (lf 10890807817) (lf 8951421621282856) (lf 10890807817) (lf 10890807817)) (node (lf 25028547102764) (lf 14315162738700) (lf 25028547102764) (lf 25028547102764)) (lf 200053))) (node (node (node (lf 70153) (lf 34134096924) (lf 70153) (lf 70153)) (node (lf 31317118601) (lf 20417901592) (lf 31317118601) (lf 31317118601)) (node (lf 6128983214411523140) (lf 14592978744374) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 128635) (lf 14315973287974) (lf 128635) (lf 128635))) (node (node (lf 10615529999) (lf 17068650459190) (lf 10615529999) (lf 10615529999)) (node (lf 7933290003) (lf 13768341875740) (lf 7933290003) (lf 7933290003)) (node (lf 113355) (lf 8951425916250184) (lf 113355) (lf 113355)) (node (lf 212253) (lf 15965226037286) (lf 212253) (lf 212253))) (node (node (lf 9716662896174084) (lf 11564209944592) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 17062196791) (lf 14589757521950) (lf 17062196791) (lf 17062196791)) (node (lf 64346853) (lf 9638995040264) (lf 64346853) (lf 64346853)) (lf 214345)) (node (node (lf 25677872783) (lf 8950593766330384) (lf 25677872783) (lf 25677872783)) (node (lf 104011) (lf 14592978742316) (lf 104011) (lf 104011)) (node (lf 62773937) (lf 6697144131543052) (lf 62773937) (lf 62773937)) (lf 51150883)))) (node (node (node (node (lf 71303) (lf 17480957361168) (lf 71303) (lf 71303)) (node (lf 87715) (lf 15413589063704) (lf 87715) (lf 87715)) (node (lf 6020121941324106766) (lf 17069305270316) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25579378755668) (lf 6696732083115022) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 22722974341) (lf 26216519720) (lf 22722974341) (lf 22722974341)) (node (lf 6588487181) (lf 7895888303269912) (lf 6588487181) (lf 6588487181)) (node (lf 126681) (lf 8740317266225206) (lf 126681) (lf 126681)) (node (lf 17557083503806) (lf 23932727346) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 10884489737) (lf 30115938368) (lf 10884489737) (lf 10884489737)) (node (lf 7664854567) (lf 17069305270300) (lf 7664854567) (lf 7664854567)) (node (lf 48719) (lf 15352396292104) (lf 48719) (lf 48719)) (node (lf 208167) (lf 16791205081136) (lf 208167) (lf 208167))) (node (node (lf 48053911) (lf 6415119933788176) (lf 48053911) (lf 48053911)) (node (lf 101059) (lf 13766462822440) (lf 101059) (lf 101059)) (node (lf 12674634408839208) (lf 7329637663262728) (lf 12674634408839208) (lf 12674634408839208)) (lf 210263))) (node (node (node (lf 9705989) (lf 13765812719640) (lf 9705989) (lf 9705989)) (node (lf 5299825683971458054) (lf 7470652178059288) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 10892382737) (lf 14592978742318) (lf 10892382737) (lf 10892382737)) (node (lf 33353331) (lf 16239310198804) (lf 33353331) (lf 33353331))) (node (node (lf 40704651) (lf 28496930860) (lf 40704651) (lf 40704651)) (node (lf 6589009423) (lf 22560657436) (lf 6589009423) (lf 6589009423)) (node (lf 25473609) (lf 17070110579770) (lf 25473609) (lf 25473609)) (node (lf 207763) (lf 15970877886544) (lf 207763) (lf 207763))) (node (node (lf 28089588361) (lf 17070130262094) (lf 28089588361) (lf 28089588361)) (node (lf 16255315497) (lf 12528165345310) (lf 16255315497) (lf 16255315497)) (node (lf 52837) (lf 28364587050) (lf 52837) (lf 52837)) (lf 205107)) (node (node (lf 7610840062175368) (lf 17474107496464) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 20746823) (lf 17065010295848) (lf 20746823) (lf 20746823)) (node (lf 29153899) (lf 5217064030575628) (lf 29153899) (lf 29153899)) (lf 207203))) (node (node (node (lf 3936775) (lf 42762268) (lf 3936775) (lf 3936775)) (node (lf 14105727525) (lf 20417895448) (lf 14105727525) (lf 14105727525)) (node (lf 15421268398224) (lf 17481623703598) (lf 15421268398224) (lf 15421268398224)) (node (lf 31780409) (lf 13491071125540) (lf 31780409) (lf 31780409))) (node (node (lf 19364385924) (lf 34134096942) (lf 19364385924) (lf 19364385924)) (node (lf 6589012497) (lf 33317476380) (lf 6589012497) (lf 6589012497)) (node (lf 47699) (lf 17482429013056) (lf 47699) (lf 47699)) (node (lf 218385) (lf 8316590553594916) (lf 218385) (lf 218385))) (node (node (lf 4938833749578622995) (lf 5921439209238544) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8740697655) (lf 12528166399006) (lf 8740697655) (lf 8740697655)) (node (lf 28627557) (lf 16383600024618) (lf 28627557) (lf 28627557)) (lf 219457)) (node (node (lf 19528687039508) (lf 15412515337232) (lf 19528687039508) (lf 19528687039508)) (node (lf 5911824443228325896) (lf 24441805868) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 17074804303) (lf 5992632050796556) (lf 17074804303) (lf 17074804303)) (lf 203659))) (node (node (node (lf 9802355205) (lf 21918938142) (lf 9802355205) (lf 9802355205)) (node (lf 31319216777) (lf 17062862812184) (lf 31319216777) (lf 31319216777)) (node (lf 8600134121530564) (lf 13768341880886) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130811) (lf 12117486886954) (lf 130811) (lf 130811))) (node (node (lf 21378702987) (lf 51150906) (lf 21378702987) (lf 21378702987)) (node (lf 10774259677545490) (lf 17066889341980) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 128723) (lf 7895895551027278) (lf 128723) (lf 128723)) (node (lf 220445) (lf 6697148158074922) (lf 220445) (lf 220445))) (node (node (lf 40184453) (lf 19342571536) (lf 40184453) (lf 40184453)) (node (lf 8470158879) (lf 7472852006637598) (lf 8470158879) (lf 8470158879)) (node (lf 64342693) (lf 8383519566338056) (lf 64342693) (lf 64342693)) (lf 212301)) (node (node (lf 7824008820894862) (lf 8951006083193872) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 54367883) (lf 16806956) (lf 54367883) (lf 54367883)) (node (lf 62247633) (lf 15961736376332) (lf 62247633) (lf 62247633)) (lf 26210220048))))) (node (node (node (node (node (lf 9733) (lf 26210235408) (lf 9733) (lf 9733)) (node (lf 30241272465) (lf 8952243033784336) (lf 30241272465) (lf 30241272465)) (node (lf 28615237) (lf 33317483564) (lf 28615237) (lf 28615237)) (node (lf 16386971771056) (lf 8316587332369420) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 9808654857) (lf 14182426123294) (lf 9808654857) (lf 9808654857)) (node (lf 15966585309320) (lf 15413589082136) (lf 15966585309320) (lf 15966585309320)) (node (lf 45639) (lf 17479207780406) (lf 45639) (lf 45639)) (node (lf 128757) (lf 14316510158890) (lf 128757) (lf 128757))) (node (node (lf 14175577117830) (lf 30107549754) (lf 14175577117830) (lf 14175577117830)) (node (lf 91797) (lf 33317483548) (lf 91797) (lf 91797)) (node (lf 8811378329097370) (lf 8741145926484052) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 218399) (lf 15965762908202) (lf 218399) (lf 218399))) (node (node (lf 6565395) (lf 15412515321872) (lf 6565395) (lf 6565395)) (node (lf 50162846) (lf 8951007962242078) (lf 50162846) (lf 50162846)) (node (lf 29150791) (lf 11291504691208) (lf 29150791) (lf 29150791)) (lf 210255))) (node (node (node (lf 83595) (lf 13422886408216) (lf 83595) (lf 83595)) (node (lf 5263725831013024772) (lf 10878095211544) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 32132404879) (lf 17482429013036) (lf 32132404879) (lf 32132404879)) (node (lf 65399525) (lf 15962004811790) (lf 65399525) (lf 65399525))) (node (node (lf 5921439234722948) (lf 15419379335208) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6588484109) (lf 8953893374980120) (lf 6588484109) (lf 6588484109)) (node (lf 126687) (lf 26862452794) (lf 126687) (lf 126687)) (node (lf 33342017) (lf 25543343160) (lf 33342017) (lf 33342017))) (node (node (lf 19499129481) (lf 34142485568) (lf 19499129481) (lf 19499129481)) (node (lf 5588619561984085014) (lf 15421642156060) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 130783) (lf 15349981412364) (lf 130783) (lf 130783)) (node (lf 207147) (lf 8600953361059888) (lf 207147) (lf 207147))) (node (node (lf 7656975893) (lf 8737288508952592) (lf 7656975893) (lf 7656975893)) (node (lf 26513989) (lf 17477328721960) (lf 26513989) (lf 26513989)) (node (lf 65393383) (lf 7330599735944200) (lf 65393383) (lf 65393383)) (lf 212315))) (node (node (node (lf 37032581) (lf 14594741413912) (lf 37032581) (lf 37032581)) (node (lf 8104935117636742) (lf 12527360038936) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 13040390673) (lf 28476208174) (lf 13040390673) (lf 13040390673)) (node (lf 66974455) (lf 6204151675507732) (lf 66974455) (lf 66974455))) (node (node (lf 44906123) (lf 33337176108) (lf 44906123) (lf 44906123)) (node (lf 14910510631) (lf 15415736553500) (lf 14910510631) (lf 14910510631)) (node (lf 31765017) (lf 17072526508090) (lf 31765017) (lf 31765017)) (node (lf 198921) (lf 6204153822991396) (lf 198921) (lf 198921))) (node (node (lf 28093784713) (lf 17483244043348) (lf 28093784713) (lf 28093784713)) (node (lf 16255308313) (lf 14589757511710) (lf 16255308313) (lf 16255308313)) (node (lf 6381115388755739682) (lf 14522669618212) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198969)) (node (node (lf 79387) (lf 17474107497488) (lf 79387) (lf 79387)) (node (lf 54366919) (lf 7472853348814888) (lf 54366919) (lf 54366919)) (node (lf 65920747) (lf 11291505739788) (lf 65920747) (lf 65920747)) (lf 209257))) (node (node (node (lf 18632199) (lf 28496930844) (lf 18632199) (lf 18632199)) (node (lf 14107824649) (lf 12527361092632) (lf 14107824649) (lf 14107824649)) (node (lf 109267) (lf 17070915889198) (lf 109267) (lf 109267)) (node (lf 31773241) (lf 16789606033444) (lf 31773241) (lf 31773241))) (node (node (lf 73231) (lf 13770115551286) (lf 73231) (lf 73231)) (node (lf 8737020433) (lf 26862443548) (lf 8737020433) (lf 8737020433)) (node (lf 42571) (lf 17484844941376) (lf 42571) (lf 42571)) (node (lf 206101) (lf 8174478943081510) (lf 206101) (lf 206101))) (node (node (lf 11415071251) (lf 10464704606224) (lf 11415071251) (lf 11415071251)) (node (lf 8740695583) (lf 21223207966) (lf 8740695583) (lf 8740695583)) (node (lf 28625477) (lf 28369779768) (lf 28625477) (lf 28625477)) (lf 204101)) (node (node (lf 10069194215795726) (lf 14587878473744) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 31325522569) (lf 28476202028) (lf 31325522569) (lf 31325522569)) (node (lf 66969323) (lf 6203875723856908) (lf 66969323) (lf 66969323)) (lf 210303)))) (node (node (node (node (lf 34315) (lf 14182422453264) (lf 34315) (lf 34315)) (node (lf 30107054224) (lf 20413167640) (lf 30107054224) (lf 30107054224)) (node (lf 11687544482203660) (lf 28476211244) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 31255155) (lf 11291506264078) (lf 31255155) (lf 31255155))) (node (node (lf 4758337233296296964) (lf 17063668106782) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5372024291182003210) (lf 7895063669542936) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 48663) (lf 8739492632498230) (lf 48663) (lf 48663)) (node (lf 121565) (lf 12255731147824) (lf 121565) (lf 121565))) (node (node (lf 74257) (lf 33337176122) (lf 74257) (lf 74257)) (node (lf 84629) (lf 28476211228) (lf 84629) (lf 84629)) (node (lf 47701) (lf 28364553770) (lf 47701) (lf 47701)) (node (lf 202021) (lf 8316591358901290) (lf 202021) (lf 202021))) (node (node (lf 14429703) (lf 10877019896848) (lf 14429703) (lf 14429703)) (node (lf 17071673) (lf 8741138678726686) (lf 17071673) (lf 17071673)) (node (lf 61197991) (lf 12253577372680) (lf 61197991) (lf 61197991)) (lf 218447))) (node (node (node (lf 6836920372497540) (lf 26212326424) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15690632610948) (lf 8947708622027800) (lf 15690632610948) (lf 15690632610948)) (node (lf 8389164252630158) (lf 17072526508076) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65399509) (lf 11703824700436) (lf 65399509) (lf 65399509))) (node (node (lf 7048439728771718) (lf 51141676) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 10558616212359180) (lf 13765120637980) (lf 10558616212359180) (lf 10558616212359180)) (node (lf 126615) (lf 33317486650) (lf 126615) (lf 126615)) (node (lf 197891) (lf 31717382200) (lf 197891) (lf 197891))) (node (node (lf 21647138441) (lf 17069305270307) (lf 21647138441) (lf 21647138441)) (node (lf 16930540709014) (lf 17484844941340) (lf 16930540709014) (lf 16930540709014)) (node (lf 30257029793) (lf 29967806478) (lf 30257029793) (lf 30257029793)) (lf 210223)) (node (node (lf 9855475836790792) (lf 19342579728) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 30791799493) (lf 12529508576296) (lf 30791799493) (lf 30791799493)) (node (lf 61196969) (lf 7331424369671176) (lf 61196969) (lf 61196969)) (lf 213345))) (node (node (node (lf 39131781) (lf 17068642594840) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 14176633772056) (lf 5513169417) (lf 5513169417)) (node (lf 59089615) (lf 26862452782) (lf 59089615) (lf 59089615)) (node (lf 64874167) (lf 7330463907602452) (lf 64874167) (lf 64874167))) (node (node (lf 7608843) (lf 51147822) (lf 7608843) (lf 7608843)) (node (lf 5442533085787212814) (lf 24441804828) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 56994457) (lf 14595394670656) (lf 56994457) (lf 56994457)) (node (lf 206093) (lf 12116654317604) (lf 206093) (lf 206093))) (node (node (lf 7329364009621640) (lf 17072526508099) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 10985779033821208) (lf 12528165346334) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 120551) (lf 14523744937002) (lf 120551) (lf 120551)) (lf 212283)) (node (node (lf 15481371) (lf 7471613176998928) (lf 15481371) (lf 15481371)) (node (lf 9816541705) (lf 7895478133890088) (lf 9816541705) (lf 9816541705)) (node (lf 61707947) (lf 12253578421260) (lf 61707947) (lf 61707947)) (lf 205711))) (node (node (node (lf 43855495) (lf 33317471772) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 7893826718952472) (lf 31317118629) (lf 31317118629)) (node (lf 109141) (lf 17488066179118) (lf 109141) (lf 109141)) (node (lf 17144231350488) (lf 22322114598) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10607664647) (lf 15417633194038) (lf 10607664647) (lf 10607664647)) (node (lf 46486161) (lf 34124356636) (lf 46486161) (lf 46486161)) (node (lf 63003) (lf 8951013599386696) (lf 63003) (lf 63003)) (node (lf 217369) (lf 8174891259944998) (lf 217369) (lf 217369))) (node (node (lf 11415071237) (lf 8736188997316624) (lf 11415071237) (lf 11415071237)) (node (lf 17062723103) (lf 17475986551838) (lf 17062723103) (lf 17062723103)) (node (lf 26511909) (lf 5005819820644360) (lf 26511909) (lf 26511909)) (lf 209223)) (node (node (lf 5155429569463331854) (lf 7472850127589392) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8177644761352328) (lf 24444431404) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66969295) (lf 6696731814679564) (lf 66969295) (lf 66969295)) (lf 219519)))) (node (node (node (node (lf 75397) (lf 15419373043728) (lf 75397) (lf 75397)) (node (lf 26147) (lf 13764315330584) (lf 26147) (lf 26147)) (node (lf 106063) (lf 14183076237356) (lf 106063) (lf 106063)) (node (lf 16271074901) (lf 13078212672526) (lf 16271074901) (lf 16271074901))) (node (node (lf 22720877191) (lf 17476666063902) (lf 22720877191) (lf 22720877191)) (node (lf 31451858058) (lf 7895475986406424) (lf 31451858058) (lf 31451858058)) (node (lf 111315) (lf 8739904949361718) (lf 111315) (lf 111315)) (node (lf 6885977045520137278) (lf 15966582919216) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 6581131785) (lf 27700010048) (lf 6581131785) (lf 6581131785)) (node (lf 32795871380) (lf 14183076237340) (lf 32795871380) (lf 32795871380)) (node (lf 115421) (lf 18278543368) (lf 115421) (lf 115421)) (node (lf 197927) (lf 14317294481456) (lf 197927) (lf 197927))) (node (node (lf 48050839) (lf 8736601314180112) (lf 48050839) (lf 48050839)) (node (lf 99907) (lf 12529507522600) (lf 99907) (lf 99907)) (node (lf 119401) (lf 15964429144072) (lf 119401) (lf 119401)) (lf 214357))) (node (node (node (lf 9703941) (lf 21917368344) (lf 9703941) (lf 9703941)) (node (lf 5298136284355380230) (lf 11565289984024) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25469519) (lf 24444431406) (lf 25469519) (lf 25469519)) (node (lf 126583) (lf 13490531108884) (lf 126583) (lf 126583))) (node (node (lf 11278859) (lf 51150892) (lf 11278859) (lf 11278859)) (node (lf 6589011471) (lf 17063668104220) (lf 6589011471) (lf 6589011471)) (node (lf 23374409) (lf 17069305270330) (lf 23374409) (lf 23374409)) (node (lf 203659) (lf 15969267273796) (lf 203659) (lf 203659))) (node (node (lf 28097979023) (lf 14596229081166) (lf 28097979023) (lf 28097979023)) (node (lf 8739122713) (lf 7892865451577374) (lf 8739122713) (lf 8739122713)) (node (lf 15491736383648) (lf 28363014180) (lf 15491736383648) (lf 15491736383648)) (lf 197939)) (node (node (lf 9857679021582344) (lf 14587878463504) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8036632260609156) (lf 8738253802859560) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61182633) (lf 8317823746088968) (lf 61182633) (lf 61182633)) (lf 220075))) (node (node (node (lf 51718789) (lf 24470383644) (lf 51718789) (lf 51718789)) (node (lf 14103629321) (lf 17475181238296) (lf 14103629321) (lf 14103629321)) (node (lf 30253879953) (lf 33317486638) (lf 30253879953) (lf 30253879953)) (node (lf 127609) (lf 12116681580580) (lf 127609) (lf 127609))) (node (node (lf 11811341) (lf 30115938350) (lf 11811341) (lf 11811341)) (node (lf 90673) (lf 27669321756) (lf 90673) (lf 90673)) (node (lf 65385161) (lf 14596199980096) (lf 65385161) (lf 65385161)) (node (lf 213265) (lf 15964957601828) (lf 213265) (lf 213265))) (node (node (lf 75283) (lf 17488075881592) (lf 75283) (lf 75283)) (node (lf 11056284949046298) (lf 15414394379294) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 100003) (lf 14527771484202) (lf 100003) (lf 100003)) (lf 213313)) (node (node (lf 21247108234) (lf 19344159760) (lf 21247108234) (lf 21247108234)) (node (lf 14112033289) (lf 8741140020903976) (lf 14112033289) (lf 14112033289)) (node (lf 121579) (lf 15964430192652) (lf 121579) (lf 121579)) (lf 205173))) (node (node (node (lf 3359904263) (lf 34142485532) (lf 3359904263) (lf 3359904263)) (node (lf 23800924809) (lf 13764315345944) (lf 23800924809) (lf 23800924809)) (node (lf 6128138514200037396) (lf 15417615610934) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33355323) (lf 15965240741926) (lf 33355323) (lf 33355323))) (node (node (lf 10615528971) (lf 17479217511478) (lf 10615528971) (lf 10615528971)) (node (lf 15449482771) (lf 14180660309020) (lf 15449482771) (lf 15449482771)) (node (lf 128733) (lf 8741144315871304) (lf 128733) (lf 128733)) (node (lf 215325) (lf 16240104992806) (lf 215325) (lf 215325))) (node (node (lf 9716662896962052) (lf 19338901520) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 8471207455) (lf 15414394388510) (lf 8471207455) (lf 8471207455)) (node (lf 62245573) (lf 6905775927597064) (lf 62245573) (lf 62245573)) (lf 216393)) (node (node (lf 7821947101064334) (lf 7473262444452880) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 40523) (lf 15417615608876) (lf 40523) (lf 40523)) (node (lf 62771921) (lf 8315625259687948) (lf 62771921) (lf 62771921)) (lf 33337176099)))) (node (node (node (node (lf 75399) (lf 26212317208) (lf 75399) (lf 75399)) (node (lf 91811) (lf 17062862796824) (lf 91811) (lf 91811)) (node (lf 6020685853485732878) (lf 17481623703596) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 25579782195284) (lf 8174475721856014) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 22722978441) (lf 13424769657896) (lf 22722978441) (lf 22722978441)) (node (lf 14642600491) (lf 8740313239693336) (lf 14642600491) (lf 14642600491)) (node (lf 111255) (lf 8951423500331062) (lf 111255) (lf 111255)) (node (lf 17556546632894) (lf 13492950173746) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9575649051678728) (lf 33317486627) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 15986880051) (lf 17481623703580) (lf 15986880051) (lf 15986880051)) (node (lf 65119) (lf 21511579148) (lf 65119) (lf 65119)) (node (lf 214313) (lf 6909217270168624) (lf 214313) (lf 214313))) (node (node (lf 48049799) (lf 11564216242192) (lf 48049799) (lf 48049799)) (node (lf 102083) (lf 14178781255720) (lf 102083) (lf 102083)) (node (lf 12673603213496360) (lf 7329775102217224) (lf 12673603213496360) (lf 12673603213496360)) (lf 214359))) (node (node (node (lf 18094597) (lf 13770107686936) (lf 18094597) (lf 18094597)) (node (lf 24606232199) (lf 7892864646271000) (lf 24606232199) (lf 24606232199)) (node (lf 13040393745) (lf 15417615608878) (lf 13040393745) (lf 13040393745)) (node (lf 31254071) (lf 16789066016788) (lf 31254071) (lf 31254071))) (node (node (lf 44898955) (lf 28505319468) (lf 44898955) (lf 44898955)) (node (lf 14911036967) (lf 12529507520540) (lf 14911036967) (lf 14911036967)) (node (lf 31769177) (lf 17482429013050) (lf 31769177) (lf 31769177)) (node (lf 208131) (lf 16795511613520) (lf 208131) (lf 208131))) (node (node (lf 23798817421) (lf 17482447125582) (lf 23798817421) (lf 23798817421)) (node (lf 16255315481) (lf 21221627934) (lf 16255315481) (lf 16255315481)) (node (lf 51779) (lf 41985592) (lf 51779) (lf 51779)) (lf 207155)) (node (node (lf 14864921996436) (lf 19344153616) (lf 14864921996436) (lf 14864921996436)) (node (lf 27038279) (lf 13766462832680) (lf 27038279) (lf 27038279)) (node (lf 28628523) (lf 9776970865676) (lf 28628523) (lf 28628523)) (lf 209251))) (node (node (node (lf 6033927) (lf 51150876) (lf 6033927) (lf 6033927)) (node (lf 7661177353) (lf 14588952206360) (lf 7661177353) (lf 7661177353)) (node (lf 108115) (lf 14596199980078) (lf 108115) (lf 108115)) (node (lf 16271594041) (lf 14315704852516) (lf 16271594041) (lf 16271594041))) (node (node (lf 19364385924) (lf 34142485550) (lf 19364385924) (lf 19364385924)) (node (lf 8737021481) (lf 34124355612) (lf 8737021481) (lf 8737021481)) (node (lf 47691) (lf 15421642156096) (lf 47691) (lf 47691)) (node (lf 220433) (lf 8600951750447140) (lf 220433) (lf 220433))) (node (node (lf 39660179) (lf 10464699363344) (lf 39660179) (lf 39660179)) (node (lf 8740697647) (lf 12528167971870) (lf 8740697647) (lf 8740697647)) (node (lf 30724709) (lf 16795916888106) (lf 30724709) (lf 30724709)) (lf 220481)) (node (node (lf 19528687039500) (lf 17061789070352) (lf 19528687039500) (lf 19528687039500)) (node (lf 5912387943877872648) (lf 15227948) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17074802255) (lf 6203738284902412) (lf 17074802255) (lf 17074802255)) (lf 215971))) (node (node (node (lf 9804452357) (lf 26213905438) (lf 9804452357) (lf 9804452357)) (node (lf 12117354301576) (lf 17475181245464) (lf 12117354301576) (lf 12117354301576)) (node (lf 7755433910044820) (lf 14180660314166) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128755) (lf 12254925841450) (lf 128755) (lf 128755))) (node (node (lf 27821153931) (lf 26894700602) (lf 27821153931) (lf 27821153931)) (node (lf 48064147) (lf 17479207775260) (lf 48064147) (lf 48064147)) (node (lf 108187) (lf 8740320487450702) (lf 108187) (lf 108187)) (node (lf 210207) (lf 7330466860392490) (lf 210207) (lf 210207))) (node (node (lf 55915157) (lf 19344144400) (lf 55915157) (lf 55915157)) (node (lf 17062194735) (lf 8739489411272734) (lf 17062194735) (lf 17062194735)) (node (lf 60132005) (lf 11014210853896) (lf 60132005) (lf 60132005)) (lf 215373)) (node (node (lf 7824008685366414) (lf 7895887229528080) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16108059722890) (lf 26862449708) (lf 16108059722890) (lf 16108059722890)) (node (lf 62247601) (lf 16236615331852) (lf 62247601) (lf 62247601)) (lf 13421542128656))))) (node (node (node (node (node (lf 5639) (lf 21915271184) (lf 5639) (lf 5639)) (node (lf 21650550928) (lf 8953892301238288) (lf 21650550928) (lf 21650550928)) (node (lf 21269005) (lf 34124362796) (lf 21269005) (lf 21269005)) (node (lf 32005791920) (lf 7331837223405580) (lf 32005791920) (lf 32005791920))) (node (node (lf 4757210232804084740) (lf 14594742986782) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7931189803) (lf 17062862815256) (lf 7931189803) (lf 7931189803)) (node (lf 61017) (lf 7261748993757238) (lf 61017) (lf 61017)) (node (lf 128749) (lf 15965777612842) (lf 128749) (lf 128749))) (node (node (lf 14177456430730) (lf 30089971258) (lf 14177456430730) (lf 14177456430730)) (node (lf 125619) (lf 34124362780) (lf 125619) (lf 125619)) (node (lf 25475669) (lf 8952252160589908) (lf 25475669) (lf 25475669)) (node (lf 220447) (lf 16240641863722) (lf 220447) (lf 220447))) (node (node (lf 8139287) (lf 17061789054992) (lf 8139287) (lf 8139287)) (node (lf 66682550) (lf 7895889108576286) (lf 66682550) (lf 66682550)) (node (lf 29150759) (lf 11428943645704) (lf 29150759) (lf 29150759)) (lf 213327))) (node (node (node (lf 99979) (lf 21917358104) (lf 99979) (lf 99979)) (node (lf 10280713976038404) (lf 7469964983286808) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8389164252632262) (lf 15421642156076) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65399509) (lf 8175850111400974) (lf 65399509) (lf 65399509))) (node (node (lf 7047339141565572) (lf 17068646789160) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600485) (lf 11566088993820) (lf 14642600485) (lf 14642600485)) (node (lf 114327) (lf 27669332026) (lf 114327) (lf 114327)) (node (lf 31769153) (lf 26348652600) (lf 31769153) (lf 31769153))) (node (node (lf 21647138445) (lf 14183106911304) (lf 21647138445) (lf 21647138445)) (node (lf 25683650215) (lf 17070915889180) (lf 25683650215) (lf 25683650215)) (node (lf 114335) (lf 13487829714956) (lf 114335) (lf 114335)) (node (lf 212269) (lf 14317562916914) (lf 212269) (lf 212269))) (node (node (lf 7656975881) (lf 8948394743058448) (lf 7656975881) (lf 7656975881)) (node (lf 19171845) (lf 12529507523624) (lf 19171845) (lf 19171845)) (node (lf 61198025) (lf 13487288905736) (lf 61198025) (lf 61198025)) (lf 221531))) (node (node (node (lf 39129733) (lf 15415080173592) (lf 39129733) (lf 39129733)) (node (lf 15829951136902) (lf 20416321560) (lf 15829951136902) (lf 15829951136902)) (node (lf 30253883081) (lf 30089966638) (lf 30253883081) (lf 30253883081)) (node (lf 65400551) (lf 8315214016566292) (lf 65400551) (lf 65400551))) (node (node (lf 53302923) (lf 34134096940) (lf 53302923) (lf 53302923)) (node (lf 14910510607) (lf 17065010286620) (lf 14910510607) (lf 14910510607)) (node (lf 59093717) (lf 17484844941370) (lf 59093717) (lf 59093717)) (node (lf 200969) (lf 11704337454116) (lf 200969) (lf 200969))) (node (node (lf 28097979017) (lf 17483252431956) (lf 28097979017) (lf 28097979017)) (node (lf 10981929802813464) (lf 15414394378270) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 118501) (lf 15349987703844) (lf 118501) (lf 118501)) (lf 205113)) (node (node (lf 8141339) (lf 12526287350800) (lf 8141339) (lf 8141339)) (node (lf 60661447) (lf 7895065817026600) (lf 60661447) (lf 60661447)) (node (lf 62772939) (lf 11428944694284) (lf 62772939) (lf 62772939)) (lf 204141))) (node (node (node (lf 37556871) (lf 28505319452) (lf 37556871) (lf 37556871)) (node (lf 5335924988247821320) (lf 12527362665496) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 108227) (lf 17483234322478) (lf 108227) (lf 108227)) (node (lf 17144231350488) (lf 11704633152550) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6312697355) (lf 14182432414774) (lf 6312697355) (lf 6312697355)) (node (lf 8737018385) (lf 27669322780) (lf 8737018385) (lf 8737018385)) (node (lf 63059) (lf 17488066179136) (lf 63059) (lf 63059)) (node (lf 211225) (lf 12116922753062) (lf 211225) (lf 211225))) (node (node (lf 11416119827) (lf 7047339124469776) (lf 11416119827) (lf 11416119827)) (node (lf 17062723127) (lf 14589757518878) (lf 17062723127) (lf 17062723127)) (node (lf 28625445) (lf 29980392504) (lf 28625445) (lf 28625445)) (lf 206149)) (node (node (lf 10069198377858070) (lf 15412515340304) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8177645701663940) (lf 30089960492) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772943) (lf 11426238319628) (lf 62772943) (lf 62772943)) (lf 211867)))) (node (node (node (node (lf 4650039322884967428) (lf 14590444349456) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 18979) (lf 12527360030744) (lf 18979) (lf 18979)) (node (lf 11688643993831436) (lf 30089969708) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 30729779) (lf 11428945218574) (lf 30729779) (lf 30729779))) (node (node (lf 4758337233298133510) (lf 17064349200414) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 44909706) (lf 8739488605966360) (lf 44909706) (lf 44909706)) (node (lf 36375) (lf 8950598866604086) (lf 36375) (lf 36375)) (node (lf 33618516188) (lf 23664291888) (lf 33618516188) (lf 33618516188))) (node (node (lf 2285640201) (lf 34134096954) (lf 2285640201) (lf 2285640201)) (node (lf 125605) (lf 30089969692) (lf 125605) (lf 125605)) (node (lf 24422941) (lf 9639002118152) (lf 24422941) (lf 24422941)) (node (lf 204069) (lf 8598066337709098) (lf 204069) (lf 204069))) (node (node (lf 40185491) (lf 10877021469712) (lf 40185491) (lf 40185491)) (node (lf 17071665) (lf 8952244912832542) (lf 17071665) (lf 17071665)) (node (lf 62770855) (lf 21510516744) (lf 62770855) (lf 62770855)) (lf 221519))) (node (node (node (lf 68101) (lf 13424765463576) (lf 68101) (lf 68101)) (node (lf 85543) (lf 11565284741144) (lf 85543) (lf 85543)) (node (lf 8389164117101710) (lf 17484844941356) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64342741) (lf 12116141563924) (lf 64342741) (lf 64342741))) (node (node (lf 7048439728771716) (lf 16799779) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10562739784406028) (lf 14177439071260) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 8670640303869078) (lf 34124365882) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 199555) (lf 32791128120) (lf 199555) (lf 199555))) (node (node (lf 23794622089) (lf 17069305270339) (lf 23794622089) (lf 23794622089)) (node (lf 16929599868054) (lf 17488066179100) (lf 16929599868054) (lf 16929599868054)) (node (lf 30255981217) (lf 15349981936654) (lf 30255981217) (lf 30255981217)) (lf 216367)) (node (node (lf 9857674860046344) (lf 19344152592) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 15696547384002) (lf 12529510149160) (lf 15696547384002) (lf 15696547384002)) (node (lf 33481411241) (lf 7331836686534664) (lf 33481411241) (lf 33481411241)) (lf 215393))) (node (node (node (lf 43326085) (lf 17480959458328) (lf 43326085) (lf 43326085)) (node (lf 6587436553) (lf 14588952205336) (lf 6587436553) (lf 6587436553)) (node (lf 30253883025) (lf 27669332014) (lf 30253883025) (lf 30253883025)) (node (lf 66973415) (lf 14313536385044) (lf 66973415) (lf 66973415))) (node (node (lf 6047408653) (lf 42762286) (lf 6047408653) (lf 6047408653)) (node (lf 5444222897855681574) (lf 15226908) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 59093705) (lf 15420031537216) (lf 59093705) (lf 59093705)) (node (lf 197903) (lf 6697147352768548) (lf 197903) (lf 197903))) (node (node (lf 7330463521249416) (lf 17072546181216) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8471209515) (lf 21221628958) (lf 8471209515) (lf 8471209515)) (node (lf 118467) (lf 28364533802) (lf 118467) (lf 118467)) (lf 219451)) (node (node (lf 15482395) (lf 7893825645210640) (lf 15482395) (lf 15482395)) (node (lf 14112034313) (lf 7895890450753576) (lf 14112034313) (lf 14112034313)) (node (lf 121453) (lf 21511565324) (lf 121453) (lf 121453)) (lf 218023))) (node (node (node (lf 52252295) (lf 33317488156) (lf 52252295) (lf 52252295)) (node (lf 23800925833) (lf 8738251655375896) (lf 23800925833) (lf 23800925833)) (node (lf 11967695381) (lf 24444433462) (lf 11967695381) (lf 11967695381)) (node (lf 33484820696) (lf 13079022697510) (lf 33484820696) (lf 33484820696))) (node (node (lf 6316368399) (lf 15419383005238) (lf 6316368399) (lf 6316368399)) (node (lf 46485648) (lf 24442858524) (lf 46485648) (lf 46485648)) (node (lf 6237280849675981850) (lf 7895894745720904) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220441) (lf 13078997004326) (lf 220441) (lf 220441))) (node (node (lf 11416119813) (lf 8947295231422480) (lf 11416119813) (lf 11416119813)) (node (lf 8471211567) (lf 13765120655390) (lf 8471211567) (lf 8471211567)) (node (lf 61196997) (lf 11013942417416) (lf 61196997) (lf 61196997)) (lf 211273)) (node (node (lf 21650814607) (lf 7895062595801104) (lf 21650814607) (lf 21650814607)) (node (lf 8177645701663880) (lf 13768341875756) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773993) (lf 8315212942824460) (lf 62773993) (lf 62773993)) (lf 203137)))) (node (node (node (node (lf 83589) (lf 17064345530384) (lf 83589) (lf 83589)) (node (lf 84643) (lf 14176633763864) (lf 84643) (lf 84643)) (node (lf 14919441935) (lf 14595394670636) (lf 14919441935) (lf 14919441935)) (node (lf 25579782202468) (lf 11426506755086) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 20573393541) (lf 17480961031198) (lf 20573393541) (lf 20573393541)) (node (lf 31451858058) (lf 8739900922829848) (lf 31451858058) (lf 31451858058)) (node (lf 114393) (lf 8951011183467574) (lf 114393) (lf 114393)) (node (lf 17557085609182) (lf 16241460828208) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10876099081) (lf 28505319488) (lf 10876099081) (lf 10876099081)) (node (lf 93751) (lf 14595394670620) (lf 93751) (lf 93751)) (node (lf 113365) (lf 15349980363784) (lf 113365) (lf 113365)) (node (lf 200999) (lf 15966568214576) (lf 200999) (lf 200999))) (node (node (lf 41758355) (lf 8947707548285968) (lf 41758355) (lf 41758355)) (node (lf 35395) (lf 22563805224) (lf 35395) (lf 35395)) (node (lf 14119375401) (lf 16239307053064) (lf 14119375401) (lf 14119375401)) (lf 217429))) (node (node (node (lf 18092549) (lf 20418691096) (lf 18092549) (lf 18092549)) (node (lf 5299825684777029154) (lf 7048439709847576) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 21274129) (lf 13768341875758) (lf 21274129) (lf 21274129)) (node (lf 33354359) (lf 14315164835860) (lf 33354359) (lf 33354359))) (node (node (lf 11279883) (lf 26886311980) (lf 11279883) (lf 11279883)) (node (lf 14911036971) (lf 17475986537500) (lf 14911036971) (lf 14911036971)) (node (lf 31765077) (lf 17481623703610) (lf 31765077) (lf 31765077)) (node (lf 205711) (lf 16244145182788) (lf 205711) (lf 205711))) (node (node (lf 21647137417) (lf 15420862808142) (lf 21647137417) (lf 21647137417)) (node (lf 16257413687) (lf 8948396622106654) (lf 16257413687) (lf 16257413687)) (node (lf 15491736379552) (lf 22053699108) (lf 15491736379552) (lf 15491736379552)) (lf 199987)) (node (node (lf 21649238665) (lf 15412515330064) (lf 21649238665) (lf 21649238665)) (node (lf 15696546595972) (lf 22565385256) (lf 15696546595972) (lf 15696546595972)) (node (lf 33481396905) (lf 8388192490790920) (lf 33481396905) (lf 33481396905)) (lf 221537))) (node (node (node (lf 51726981) (lf 26220194844) (lf 51726981) (lf 51726981)) (node (lf 7663276581) (lf 12527360039960) (lf 7663276581) (lf 7663276581)) (node (lf 54891153) (lf 34124365870) (lf 54891153) (lf 54891153)) (node (lf 31780469) (lf 12254120535076) (lf 31780469) (lf 31780469))) (node (node (lf 4829408839209325572) (lf 33328787502) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 6589012521) (lf 28476200988) (lf 6589012521) (lf 6589012521)) (node (lf 56988313) (lf 15420836846656) (lf 56988313) (lf 56988313)) (node (lf 215313) (lf 16239836557348) (lf 215313) (lf 215313))) (node (node (lf 13380115) (lf 17488084270200) (lf 13380115) (lf 13380115)) (node (lf 11056284949042202) (lf 17063668112414) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 8530729332999330) (lf 15971283161130) (lf 8530729332999330) (lf 8530729332999330)) (lf 215361)) (node (node (lf 19520230533132) (lf 13763241604112) (lf 19520230533132) (lf 19520230533132)) (node (lf 14114132489) (lf 8952246255009832) (lf 14114132489) (lf 14114132489)) (node (lf 121573) (lf 16239308101644) (lf 121573) (lf 121573)) (lf 207221))) (node (node (node (lf 9804452359) (lf 21918930974) (lf 9804452359) (lf 9804452359)) (node (lf 31319216805) (lf 14176633779224) (lf 31319216805) (lf 31319216805)) (node (lf 6128983214411523092) (lf 17066889344054) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32302651) (lf 16240118650918) (lf 32302651) (lf 32302651))) (node (node (lf 10615537167) (lf 17480967322678) (lf 10615537167) (lf 10615537167)) (node (lf 10770410849977362) (lf 14592978742300) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 113307) (lf 8952250549977160) (lf 113307) (lf 113307)) (node (lf 217373) (lf 8177090283216934) (lf 217373) (lf 217373))) (node (node (lf 40184467) (lf 19339425808) (lf 40184467) (lf 40184467)) (node (lf 17062196783) (lf 17063668121630) (lf 17062196783) (lf 17062196783)) (node (lf 62245541) (lf 7327988395808776) (lf 62245541) (lf 62245541)) (lf 221513)) (node (node (lf 7824008820896918) (lf 7895474912664592) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 38411) (lf 17066889341996) (lf 38411) (lf 38411)) (node (lf 62771889) (lf 13075507343372) (lf 62771889) (lf 62771889)) (lf 13420736819216)))) (node (node (node (node (lf 83591) (lf 11222520970264) (lf 83591) (lf 83591)) (node (lf 84517) (lf 17475181230104) (lf 84517) (lf 84517)) (node (lf 6020685853485730830) (lf 14596199980076) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65399539) (lf 6697144399978510) (lf 65399539) (lf 65399539))) (node (node (lf 27017945737) (lf 22591340584) (lf 27017945737) (lf 27017945737)) (node (lf 6051088909) (lf 8951419473799192) (lf 6051088909) (lf 6051088909)) (node (lf 108231) (lf 8741141899952182) (lf 108231) (lf 108231)) (node (lf 8989227831901374) (lf 14317583900722) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 9575653213215756) (lf 33317488192) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8470687271) (lf 15420836846620) (lf 8470687271) (lf 8470687271)) (node (lf 48671) (lf 28361955340) (lf 48671) (lf 48671)) (node (lf 197931) (lf 8316592164207664) (lf 197931) (lf 197931))) (node (node (lf 6414433838244998) (lf 7048438636105744) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 104131) (lf 14591099689000) (lf 104131) (lf 104131)) (node (lf 6489412817325690920) (lf 7330049980126216) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 217431))) (node (node (node (lf 9710085) (lf 14178129583128) (lf 9710085) (lf 9710085)) (node (lf 12529537205382) (lf 8737289582694424) (lf 12529537205382) (lf 12529537205382)) (node (lf 25469513) (lf 17066889341998) (lf 25469513) (lf 25469513)) (node (lf 33353319) (lf 5992633124538388) (lf 33353319) (lf 33353319))) (node (node (lf 53287563) (lf 30107549740) (lf 53287563) (lf 53287563)) (node (lf 8468585999) (lf 22563803164) (lf 8468585999) (lf 8468585999)) (node (lf 25473561) (lf 15421642156090) (lf 25473561) (lf 25473561)) (node (lf 209815) (lf 16248977021032) (lf 209815) (lf 209815))) (node (node (lf 28093784717) (lf 15421659725908) (lf 28093784717) (lf 28093784717)) (node (lf 8739115545) (lf 21223200798) (lf 8739115545) (lf 8739115545)) (node (lf 54887) (lf 58540088) (lf 54887) (lf 54887)) (lf 208179)) (node (node (lf 14863981684872) (lf 14587878464528) (lf 14863981684872) (lf 14863981684872)) (node (lf 19172871) (lf 14591099699240) (lf 19172871) (lf 19172871)) (node (lf 29152811) (lf 6694807669316620) (lf 29152811) (lf 29152811)) (lf 199017))) (node (node (node (lf 10228231) (lf 26894700572) (lf 10228231) (lf 10228231)) (node (lf 14107824677) (lf 15413589072920) (lf 14107824677) (lf 14107824677)) (node (lf 43603) (lf 15420836846638) (lf 43603) (lf 43603)) (node (lf 31779433) (lf 15964972306468) (lf 31779433) (lf 31779433))) (node (node (lf 37821066) (lf 26220196918) (lf 37821066) (lf 37821066)) (node (lf 8737021457) (lf 24441805852) (lf 8737021457) (lf 8737021457)) (node (lf 63069) (lf 17070915889216) (lf 63069) (lf 63069)) (node (lf 210195) (lf 6204154091426854) (lf 210195) (lf 210195))) (node (node (lf 40708755) (lf 10464699887632) (lf 40708755) (lf 40708755)) (node (lf 8740697631) (lf 7893827524258846) (lf 8740697631) (lf 8740697631)) (node (lf 27576901) (lf 29976719408) (lf 27576901) (lf 27576901)) (lf 222127)) (node (node (lf 9998687764228108) (lf 17474107503632) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5912387943877871624) (lf 16800812) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 14925209135) (lf 11288799365132) (lf 14925209135) (lf 14925209135)) (lf 199555))) (node (node (node (lf 5509489161) (lf 26213908510) (lf 5509489161) (lf 5509489161)) (node (lf 15966585310372) (lf 13764315349016) (lf 15966585310372) (lf 15966585310372)) (node (lf 8600134121530516) (lf 14592978747446) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128747) (lf 22858985514) (lf 128747) (lf 128747))) (node (node (lf 21378702983) (lf 27700010042) (lf 21378702983) (lf 21378702983)) (node (lf 63794867) (lf 16806940) (lf 63794867) (lf 63794867)) (node (lf 128715) (lf 8951426721556558) (lf 128715) (lf 128715)) (node (lf 213279) (lf 8315629286219818) (lf 213279) (lf 213279))) (node (node (lf 55913093) (lf 13763241588752) (lf 55913093) (lf 55913093)) (node (lf 17062194719) (lf 8950595645378590) (lf 17062194719) (lf 17062194719)) (node (lf 8601235784829092) (lf 7328125834763272) (lf 8601235784829092) (lf 8601235784829092)) (lf 216397)) (node (node (lf 21650813585) (lf 8740312165951504) (lf 21650813585) (lf 21650813585)) (node (lf 21272133) (lf 27669328940) (lf 21272133) (lf 21272133)) (node (lf 62235313) (lf 16374054809612) (lf 62235313) (lf 62235313)) (lf 21915260944))))) (node (node (node (node (node (lf 9735) (lf 26210238480) (lf 9735) (lf 9735)) (node (lf 30107057304) (lf 11565283686424) (lf 30107057304) (lf 30107057304)) (node (lf 28609037) (lf 26862452780) (lf 28609037) (lf 28609037)) (node (lf 32004743344) (lf 8177086793555980) (lf 32004743344) (lf 32004743344))) (node (node (lf 4758336132710927364) (lf 15415081746462) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 6320051723) (lf 17475181248536) (lf 6320051723) (lf 6320051723)) (node (lf 45591) (lf 7472855227863094) (lf 45591) (lf 45591)) (node (lf 125677) (lf 16240655521834) (lf 125677) (lf 125677))) (node (node (lf 14177456430726) (lf 30115938362) (lf 14177456430726) (lf 14177456430726)) (node (lf 47008405) (lf 26862452764) (lf 47008405) (lf 47008405)) (node (lf 49757) (lf 8953901428043860) (lf 49757) (lf 49757)) (node (lf 198949) (lf 16790399774762) (lf 198949) (lf 198949))) (node (node (lf 14430743) (lf 17474107488272) (lf 14430743) (lf 14430743)) (node (lf 34141465758) (lf 8740314044999710) (lf 34141465758) (lf 34141465758)) (node (lf 31247911) (lf 11703821554696) (lf 31247911) (lf 31247911)) (lf 215375))) (node (node (node (lf 83603) (lf 26212325400) (lf 83603) (lf 83603)) (node (lf 44386949) (lf 7892177451498520) (lf 44386949) (lf 44386949)) (node (lf 7825252091006094) (lf 17070915889196) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 127733) (lf 11291507836948) (lf 127733) (lf 127733))) (node (node (lf 7048438653193348) (lf 17477338463272) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14642600461) (lf 21217950748) (lf 14642600461) (lf 14642600461)) (node (lf 126663) (lf 28476211258) (lf 126663) (lf 126663)) (node (lf 51572699232) (lf 27959271480) (lf 51572699232) (lf 51572699232))) (node (node (lf 23794622093) (lf 14595423774792) (lf 23794622093) (lf 23794622093)) (node (lf 25683644055) (lf 17483234322460) (lf 25683644055) (lf 25683644055)) (node (lf 115297) (lf 16236615345676) (lf 115297) (lf 115297)) (node (lf 216365) (lf 13494536666168) (lf 216365) (lf 216365))) (node (node (lf 7656974857) (lf 19339434000) (lf 7656974857) (lf 7656974857)) (node (lf 22317573) (lf 15415736556584) (lf 22317573) (lf 22317573)) (node (lf 65393381) (lf 14311925772296) (lf 65393381) (lf 65393381)) (lf 207763))) (node (node (node (lf 43324037) (lf 15419375140888) (lf 43324037) (lf 43324037)) (node (lf 86569) (lf 20417894424) (lf 86569) (lf 86569)) (node (lf 54894281) (lf 33317483566) (lf 54894281) (lf 54894281)) (node (lf 65400503) (lf 12114506833940) (lf 65400503) (lf 65400503))) (node (node (lf 7118946179815563) (lf 34142485548) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14914706983) (lf 17477328719900) (lf 14914706983) (lf 14914706983)) (node (lf 56994505) (lf 17488066179130) (lf 56994505) (lf 56994505)) (node (lf 206089) (lf 6696735035905060) (lf 206089) (lf 206089))) (node (node (lf 28097987217) (lf 17072526508067) (lf 28097987217) (lf 28097987217)) (node (lf 10985779033828392) (lf 17063668111390) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 120549) (lf 14522670142502) (lf 120549) (lf 120549)) (lf 208185)) (node (node (lf 7616019) (lf 7049400708787216) (lf 7616019) (lf 7616019)) (node (lf 8106588688450694) (lf 8739490753450024) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772907) (lf 11703822603276) (lf 62772907) (lf 62772907)) (lf 207213))) (node (node (node (lf 43848327) (lf 30107549724) (lf 43848327) (lf 43848327)) (node (lf 23800925861) (lf 7049401782529048) (lf 23800925861) (lf 23800925861)) (node (lf 124627) (lf 17072526508078) (lf 124627) (lf 124627)) (node (lf 33484826856) (lf 12116950016038) (lf 33484826856) (lf 33484826856))) (node (node (lf 10607664651) (lf 14592999467062) (lf 10607664651) (lf 10607664651)) (node (lf 5478632320136138768) (lf 30089960476) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 63051) (lf 7473269960645704) (lf 63051) (lf 63051)) (node (lf 213273) (lf 6697147621204006) (lf 213273) (lf 213273))) (node (node (lf 3898878469) (lf 7258445358575632) (lf 3898878469) (lf 3898878469)) (node (lf 8740691487) (lf 15414394385438) (lf 8740691487) (lf 8740691487)) (node (lf 30722629) (lf 16797532743742) (lf 30722629) (lf 30722629)) (lf 209221)) (node (node (lf 10069198377858062) (lf 17061789073424) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 7614145052117128) (lf 33317477420) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66969319) (lf 6204150601765900) (lf 66969319) (lf 66969319)) (lf 213375)))) (node (node (node (node (lf 69253) (lf 14594739316752) (lf 69253) (lf 69253)) (node (lf 20003) (lf 20416313368) (lf 20003) (lf 20003)) (node (lf 11688645606020108) (lf 33317486636) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 8813030826419378) (lf 11703823127566) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 4758337233298133508) (lf 17063668123166) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 61429410) (lf 8950594840072216) (lf 61429410) (lf 61429410)) (node (lf 60951) (lf 7473267544726582) (lf 60951) (lf 60951)) (node (lf 130687) (lf 13492681738288) (lf 130687) (lf 130687))) (node (node (lf 6581132813) (lf 34142485562) (lf 6581132813) (lf 6581132813)) (node (lf 125589) (lf 33317486620) (lf 125589) (lf 125589)) (node (lf 47645) (lf 14522662278152) (lf 47645) (lf 47645)) (node (lf 207141) (lf 6697286402335792) (lf 207141) (lf 207141))) (node (node (lf 41759383) (lf 7469963909544976) (lf 41759383) (lf 41759383)) (node (lf 17068593) (lf 8953894180286494) (lf 17068593) (lf 17068593)) (node (lf 64868007) (lf 13490527963144) (lf 64868007) (lf 64868007)) (lf 211285))) (node (node (node (lf 3412485) (lf 26212332568) (lf 3412485) (lf 3412485)) (node (lf 7394316839) (lf 6415121007530008) (lf 7394316839) (lf 7394316839)) (node (lf 107089) (lf 17488066179116) (lf 107089) (lf 107089)) (node (lf 125669) (lf 12253580518420) (lf 125669) (lf 125669))) (node (node (lf 71179) (lf 42762284) (lf 71179) (lf 71179)) (node (lf 6589011495) (lf 14589757504540) (lf 6589011495) (lf 6589011495)) (node (lf 111193) (lf 14595394670650) (lf 111193) (lf 111193)) (node (lf 201607) (lf 13494560786494) (lf 201607) (lf 201607))) (node (node (lf 28089589385) (lf 17069324955720) (lf 28089589385) (lf 28089589385)) (node (lf 16930540702870) (lf 11566090047518) (lf 16930540702870) (lf 16930540702870)) (node (lf 15491736383696) (lf 14522665423892) (lf 15491736383696) (lf 15491736383696)) (lf 198961)) (node (node (lf 9857679021583380) (lf 13763241596944) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 14595424355460) (lf 7049403930012712) (lf 14595424355460) (lf 14595424355460)) (node (lf 65393353) (lf 8176261622958088) (lf 65393353) (lf 65393353)) (lf 217441))) (node (node (node (lf 51714693) (lf 21918923804) (lf 51714693) (lf 51714693)) (node (lf 7661178377) (lf 15413589071896) (lf 7661178377) (lf 7661178377)) (node (lf 54894225) (lf 28476211246) (lf 54894225) (lf 54894225)) (node (lf 66973367) (lf 11429486808100) (lf 66973367) (lf 66973367))) (node (node (lf 7610893) (lf 51150894) (lf 7610893) (lf 7610893)) (node (lf 5444222897855681550) (lf 16799772) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 65389273) (lf 17069305270336) (lf 65389273) (lf 65389273)) (node (lf 206095) (lf 8315628480913444) (lf 206095) (lf 206095))) (node (node (lf 7330465535302792) (lf 17484854656096) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 11052161375425562) (lf 21223201822) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 120515) (lf 14525355555882) (lf 120515) (lf 120515)) (lf 209815)) (node (node (lf 41760403) (lf 8738250581634064) (lf 41760403) (lf 41760403)) (node (lf 14114132549) (lf 8740315387177000) (lf 14114132549) (lf 14114132549)) (node (lf 28625453) (lf 13490529011724) (lf 28625453) (lf 28625453)) (lf 199029))) (node (node (node (lf 6977933276680327) (lf 33337176092) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31319216807) (lf 8949357889481752) (lf 31319216807) (lf 31319216807)) (node (lf 15725791765) (lf 14180660311094) (lf 15725791765) (lf 15725791765)) (node (lf 33484296408) (lf 13491339560998) (lf 33484296408) (lf 33484296408))) (node (node (lf 10611335695) (lf 17066900647990) (lf 10611335695) (lf 10611335695)) (node (lf 91699) (lf 24444431388) (lf 91699) (lf 91699)) (node (lf 114397) (lf 8740319682144328) (lf 114397) (lf 114397)) (node (lf 211229) (lf 14315952304166) (lf 211229) (lf 211229))) (node (node (lf 9716662359303172) (lf 10877012555792) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8471211551) (lf 14177439088670) (lf 8471211551) (lf 8471211551)) (node (lf 61196965) (lf 6202088480577544) (lf 61196965) (lf 61196965)) (lf 213321)) (node (node (lf 25677872795) (lf 8739487532224528) (lf 25677872795) (lf 25677872795)) (node (lf 8177645701662856) (lf 14180660309036) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773969) (lf 12113433092108) (lf 62773969) (lf 62773969)) (lf 205185)))) (node (node (node (node (lf 99973) (lf 17068640497680) (lf 99973) (lf 99973)) (node (lf 85667) (lf 14588952197144) (lf 85667) (lf 85667)) (node (lf 6020685853485732934) (lf 15420031537196) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 13096848487663700) (lf 6696457205206030) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 22720877189) (lf 22591330344) (lf 22720877189) (lf 22720877189)) (node (lf 6588487205) (lf 8951007156935704) (lf 6588487205) (lf 6588487205)) (node (lf 111303) (lf 7895892329801782) (lf 111303) (lf 111303)) (node (lf 17557085600958) (lf 16791216646192) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10884489741) (lf 30107549760) (lf 10884489741) (lf 10884489741)) (node (lf 8470687283) (lf 15420031537180) (lf 8470687283) (lf 8470687283)) (node (lf 49759) (lf 14527762571272) (lf 49759) (lf 49759)) (node (lf 202023) (lf 16241447170096) (lf 202023) (lf 202023))) (node (node (lf 41758343) (lf 11564210999312) (lf 41758343) (lf 41758343)) (node (lf 36419) (lf 22565378088) (lf 36419) (lf 36419)) (node (lf 16267907625) (lf 16789062871048) (lf 16267907625) (lf 16267907625)) (lf 221525))) (node (node (node (lf 5511685) (lf 26212335640) (lf 5511685) (lf 5511685)) (node (lf 5299825134215644166) (lf 7259545943953432) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 13040393801) (lf 14180660309038) (lf 13040393801) (lf 13040393801)) (node (lf 31780407) (lf 15964432289812) (lf 31780407) (lf 31780407))) (node (node (lf 37558923) (lf 26894700588) (lf 37558923) (lf 37558923)) (node (lf 8468586023) (lf 22560133148) (lf 8468586023) (lf 8468586023)) (node (lf 23374361) (lf 14596199980090) (lf 23374361) (lf 23374361)) (node (lf 206083) (lf 16793901000772) (lf 206083) (lf 206083))) (node (node (lf 23794621065) (lf 17070121873486) (lf 23794621065) (lf 23794621065)) (node (lf 7664849433) (lf 21218482206) (lf 7664849433) (lf 7664849433)) (node (lf 15491735330976) (lf 29973626916) (lf 15491735330976) (lf 15491735330976)) (lf 202035)) (node (node (lf 11015690987656) (lf 17061789063184) (lf 11015690987656) (lf 11015690987656)) (node (lf 101959) (lf 15415736562728) (lf 101959) (lf 101959)) (node (lf 8741766846058664) (lf 8599298724896776) (lf 8741766846058664) (lf 8741766846058664)) (lf 197987))) (node (node (node (lf 69127) (lf 51147804) (lf 69127) (lf 69127)) (node (lf 6587435529) (lf 20416322584) (lf 6587435529) (lf 6587435529)) (node (lf 59089553) (lf 14595394670638) (lf 59089553) (lf 59089553)) (node (lf 16271600185) (lf 22053679140) (lf 16271600185) (lf 16271600185))) (node (node (lf 19364385924) (lf 33337176110) (lf 19364385924) (lf 19364385924)) (node (lf 8737021485) (lf 30089959452) (lf 8737021485) (lf 8737021485)) (node (lf 65385113) (lf 17070110579776) (lf 65385113) (lf 65385113)) (node (lf 216337) (lf 16789594468388) (lf 216337) (lf 216337))) (node (node (lf 13381139) (lf 10464695169040) (lf 13381139) (lf 13381139)) (node (lf 97855) (lf 17475986545694) (lf 97855) (lf 97855)) (node (lf 117349) (lf 16246161070122) (lf 117349) (lf 117349)) (lf 217409)) (node (node (lf 9998687764228108) (lf 14587878470672) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5912387943877872708) (lf 8953895522463784) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 122479) (lf 16789063919628) (lf 122479) (lf 122479)) (lf 209269))) (node (node (node (lf 3359904261) (lf 26213898270) (lf 3359904261) (lf 3359904261)) (node (lf 31317117577) (lf 15413589079064) (lf 31317117577) (lf 31317117577)) (node (lf 32939281045) (lf 17479207777334) (lf 32939281045) (lf 32939281045)) (node (lf 32298555) (lf 16789874468902) (lf 32298555) (lf 32298555))) (node (node (lf 4866635141830415366) (lf 42762298) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 10774259140674578) (lf 15417615608860) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108235) (lf 8953899817431112) (lf 108235) (lf 108235)) (node (lf 218397) (lf 12117459623978) (lf 218397) (lf 218397))) (node (node (lf 55913107) (lf 12526286288912) (lf 55913107) (lf 55913107)) (node (lf 17062196767) (lf 17475986554910) (lf 17062196767) (lf 17062196767)) (node (lf 64342725) (lf 8172413332232200) (lf 64342725) (lf 64342725)) (lf 211277)) (node (node (lf 7824008820896910) (lf 8739899849088016) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 61710027) (lf 17479207775276) (lf 61710027) (lf 61710027)) (node (lf 62759601) (lf 14312462643212) (lf 62759601) (lf 62759601)) (lf 21915252752)))) (node (node (node (node (lf 99975) (lf 13421544225816) (lf 99975) (lf 99975)) (node (lf 10276865685341188) (lf 10878089968664) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 6020685853350202382) (lf 15420836846636) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64349909) (lf 6697281838933006) (lf 64349909) (lf 64349909))) (node (node (lf 27022140041) (lf 26216529960) (lf 27022140041) (lf 27022140041)) (node (lf 14641550885) (lf 8741137873420312) (lf 14641550885) (lf 14641550885)) (node (lf 126675) (lf 8952248134058038) (lf 126675) (lf 126675)) (node (lf 33354337) (lf 15966851354674) (lf 33354337) (lf 33354337))) (node (node (lf 9575653213215752) (lf 33337176128) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5588619561984091158) (lf 17070110579740) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 115423) (lf 14522663326732) (lf 115423) (lf 115423)) (node (lf 203051) (lf 8598067143015472) (lf 203051) (lf 203051))) (node (node (lf 78361) (lf 7470651104317456) (lf 78361) (lf 78361)) (node (lf 100933) (lf 15415736555560) (lf 100933) (lf 100933)) (node (lf 12674634408824872) (lf 12112896221192) (lf 12674634408824872) (lf 12674634408824872)) (lf 221527))) (node (node (node (lf 18098693) (lf 14182424550424) (lf 18098693) (lf 18098693)) (node (lf 15829951401634) (lf 8948395816800280) (lf 15829951401634) (lf 15829951401634)) (node (lf 21271057) (lf 17479207775278) (lf 21271057) (lf 21271057)) (node (lf 33353271) (lf 11289873106964) (lf 33353271) (lf 33353271))) (node (node (lf 44899979) (lf 30115938348) (lf 44899979) (lf 44899979)) (node (lf 14911036943) (lf 22565376028) (lf 14911036943) (lf 14911036943)) (node (lf 31765065) (lf 17070915889210) (lf 31765065) (lf 31765065)) (node (lf 220075) (lf 16798732839016) (lf 220075) (lf 220075))) (node (node (lf 28097979021) (lf 15421668114516) (lf 28097979021) (lf 28097979021)) (node (lf 16257413673) (lf 13765120645150) (lf 16257413673) (lf 16257413673)) (node (lf 58983) (lf 29980442686) (lf 58983) (lf 58983)) (lf 210231)) (node (node (lf 14864921996424) (lf 15412515331088) (lf 14864921996424) (lf 14864921996424)) (node (lf 20745735) (lf 17065010298920) (lf 20745735) (lf 20745735)) (node (lf 28087851) (lf 11015017211916) (lf 28087851) (lf 28087851)) (lf 201065))) (node (node (node (lf 18616839) (lf 27691621404) (lf 18616839) (lf 18616839)) (node (lf 7663276553) (lf 17062862806040) (lf 7663276553) (lf 7663276553)) (node (lf 58963) (lf 17070110579758) (lf 58963) (lf 58963)) (node (lf 31779385) (lf 16239850215460) (lf 31779385) (lf 31779385))) (node (node (lf 37033092) (lf 24470388790) (lf 37033092) (lf 37033092)) (node (lf 8737020457) (lf 15227932) (lf 8737020457) (lf 8737020457)) (node (lf 47643) (lf 17483234322496) (lf 47643) (lf 47643)) (node (lf 198933) (lf 11704605889574) (lf 198933) (lf 198933))) (node (node (lf 76309) (lf 6414020422152208) (lf 76309) (lf 76309)) (node (lf 17062723131) (lf 8738252460682270) (lf 17062723131) (lf 17062723131)) (node (lf 27576869) (lf 15349990849584) (lf 27576869) (lf 27576869)) (lf 198981)) (node (node (lf 19528687036428) (lf 13763241607184) (lf 19528687036428) (lf 19528687036428)) (node (lf 31327621829) (lf 26862443564) (lf 31327621829) (lf 31327621829)) (node (lf 17074789935) (lf 6696319497816076) (lf 17074789935) (lf 17074789935)) (lf 201607))) (node (node (node (lf 9804456457) (lf 13765814292510) (lf 9804456457) (lf 9804456457)) (node (lf 15965644998792) (lf 14176633782296) (lf 15965644998792) (lf 15965644998792)) (node (lf 8599858840176788) (lf 15417615614006) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975475) (lf 13079559568426) (lf 66975475) (lf 66975475))) (node (node (lf 27824824975) (lf 28496930874) (lf 27824824975) (lf 27824824975)) (node (lf 16654588003474) (lf 26862449692) (lf 16654588003474) (lf 16654588003474)) (node (lf 104091) (lf 8741145121177678) (lf 104091) (lf 104091)) (node (lf 215327) (lf 13079533875242) (lf 215327) (lf 215327))) (node (node (lf 14588969297028) (lf 14175560022032) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062190623) (lf 7473264323501086) (lf 17062190623) (lf 17062190623)) (node (lf 29151847) (lf 11015016163336) (lf 29151847) (lf 29151847)) (lf 218445)) (node (node (lf 30241275545) (lf 8951418400057360) (lf 30241275545) (lf 30241275545)) (node (lf 28612165) (lf 28476208172) (lf 28612165) (lf 28612165)) (node (lf 61186737) (lf 16786373242892) (lf 61186737) (lf 61186737)) (lf 26210228240))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70c27606ec1ba00881c1357cb821474d5b2558379355cb161379ee9333c92e24c9eb52e8c3e21c14b7328888f9163c41a124858e11a4a7b05e81bd15dcf4e3b2456b1ca88de1d4455f2dc8ba114ac16208781a9144c0da12140af0299ea5005c01629e852a02b857615a862a6d585126d1416735e8fad005c01629f8a72059855e1359b626d3852a6ce84221238602185861a6d19b026db82aa330857615a862a17b8e663568f7a3e78d562cf4527333893233740171809b46005856a18a851314a9b3a10886161869b026db82aa3068ebe35740171809b46059855e1359b6214a9b3a1088526185861a6c09b6e3068ab63578d5a38e8f6e14480162a14d5f059855e6d384d66d88cc22ad848e3de8f9e2ce8d5730b87927be456b157852a6ce80ae6d0842a15a85666da9afa2c68d0b0348489157c0ae14a855e15d4c07355801915ddb4e14980ae6d0871e5ee452b059848e10a9b4e185861a1809b026db9b460aa8c1a1098c066cd857618c85ee39a8d5e38a846a1198b0a0308529301c0ae059842a135851e2e08b8e301452702b9b427c280ae6d086166c08526016806e6ba8d0a6d985367b59b39149c0ae6d09ef21499aea342c09a68b9a3206f8d1634281797b7cfa23ef8f7d149c6166c085263439b6d149cc2202b9b4214c9b3a2e09a2e0af85261809b461a69ede6d65f133308b3d7b7c7321da9ede7bf5f0f26388f93afcd5a39985ed1a6c2aa3068ace23781a63af452702b9b4214c9b3a10a8525059c0ae6d0842a0599f0e11580220269aea14c854e1a69b397c3c16602b9b427c2caea7bcdb6615385366ba9b3a0269ed705d81bd3e9cfba3994ec70d88d833608dd93afcc320b88e5f35c8fa938bc0da2564dc732f8c292decec6173cf963e944c31cc8769059c61a6db80ae6d0842a68b86166c09b4e059809a1158e162b79b5a6d888de1308cc25ce8dc65d0416710a9aea3859b5a059880e6d98aea2e08456149c02214941676ba8e166d6861a6db8ace1859b0201b88de1809b466d382aa30680ae6d0842a6ce8e2e7b58aea115801e0598d5a36f8e5e3e782de0b88c2e06786861a085cd059c1661859b021809b460aa861a6db8c1a1099b4e10a8e3a399851217b8b7a18c9b6a6cd8b1a1204d6b0aa8c1a1098ebe3b18d5a35a8e663708fa617b8c2e19d82dd7bac0d2120457702b9b4210a857615c852938bdb3a02b9b42157856638b80d26be4e2f6ce80ae6d0842a157856a1208b1a6da4e273ee8e25359cd6638b4f772a18d7a3dd5b576ce9b4215785621929b550cdc336197469b7ba9b6502bc6166c09b4e10a9ef21338e166d69f1e1a69b5602b8456007848211e8b1618a864a6d89b462ae82aa1869b6e2378cc23069f1617b469b7bc9f1e7c39f0902bc6166c08af26db9ef21338e162b787d27be9b4e6d88cc22ab8a8a7c69b3a7c79b5a01f872a10a847e12080ae0349afa05a9f221a69b561929b460aa8c1a0068c2e7c48d557c8def27c79f097c6c4ce10a9f197c7c4ce10a84226ce9f1b7c684562a3851d7c6c01e00884822a585217c3c4ce10a869a6ce851e1468a8e00884551a6c69a7c35f0b7bc84ce10a9f0a00880321158a8a1205f0f1809b457c2df0a0269f0d7c5cc2e3999f133ee8f9d7c3db2209d81b17c2def21338e1610a9f0a18a9ed62ba845600784797c2daea1859ef21338e166d6861a1809b026db88de2b3807e6d39b460aa8c1a7c18e663568dbe3e782e20b78c2e06986861a0972d7bcdef21869b6d7c1c2aa17a4e7335a8e717c0ce663ee8e857bcdb3610a9ef26d884ea2b78e16115809a2fd9ed57bcdb4e3308ab61288b027bc8b317bfc73202a8af61d85efb23588de6d69ef71cc80aa2bd87657bcdb4e3308ab61859b023df8d5e3e88c3623588de6d69eef1cc80aa2bd87697bacb821494dc726488fd35ccd723715ed76ba9ed66d65ee732f8c2d7b8cfbe39a47df10984a218c87de00385ed365cf4e3655edf2639edb28a88f97b5c80e6d94e1710a80aa2bd84552e5cfb2385418b2e5818a149452b6be9b6a05f85297b4ca222628a617b3c422030858211b5ecb3689ec73f28df57b0cae6346420f2488dfe3ed8f35082c20a00c820d7afc67e19a86825175ebb02e8b0211b5eb728f8a5a34a89fa2125eb33e68ee5157db366d0855e6ce5eaf28f899e2995e7f2909e7d799de660fd9eab0e880551f7cb0211c47d31f7892e1f45ea71cc88ee2bb87692e1cb8a2e18a057a8c9aa0de5e9f26a837d7a6cf562d0cfc23c84b3f2d08a722cf5e9728688e60eb9e933c99e8f3ed8de57a2ca120eb8a527a1cde23f08f557a0c7e62054f1733e8aa935fcfd620b8d7e3c55e7b2668a3e2229e7a2788a5d79fc7862155e7b1e18a3e222884d14acb8e14a5e7728e89860c286820f4836279ccdf63f28dc979bc9ae0df43833818f663f5436f0e089360db5e6b0618525799c32a0e783f5798ca3a0e29e59797c1421f55e5b1b19e570c483c9794ca0e220881505ec17205e8a05) (ReplayFast.packedGroup 6 0x60560a71bf97b935bc01a3d38d6d5cacc625ca60a30c2835d827c1920a6609b1b397b1825c19e4dc6093067935123eca2a23e82be0ec608f28e86fa795608b06e819e2209ba1821c30a1a19745820cc6631b895a0c997d581ee07a5ee607f07a97b97a7c3267a7607b28e86f27955fa71e19fa581dca1e06782420efa0736da8da581bd68e59e8a3e05689a22998a5e1019312172885e7f4889659f9682040a0320678eea0908db73ae8db581adfae36a60673c18831818cfca3c15feb1769e227fa86d21b097ed817c15a0559b3e816c0fa04094910d9d35e04192b50d5c366243835555bca262cb9fd260346f71bd956d815ca26801ca3e0ffa005814cc8630e8cca7e89ef9813c30e812c45e80b86468028ea1811c9d626e83b1810dfae3aa603f17285b64d35733231973180ec8762848a2e1f9a0363688dae3f28f9a3c18f5e20c8906294490b243890a1916037067886a08e60332cb897e040877221c87b580bc5b61b087217fad7b21b297d17f1cd426165fab3529f6f351985d7c3c9362558cd17b6cc8a2d18cc923ccd3e60847571d588f179fca463218d2d5d1c35e0d882be0b48106605980e5cec8c628a8c627c357371179dc95cccc4a7b6572f25b9ff15cac8c628a9fc5597c31e29283fa0f9837e0dd81f25974e7f5ee8c7e1bd845e0c3897a1918e7e3f28dca0d782be5c8c2d26058f173138f15597c2ea04a556f1178645516c88e79f4fd316d97c9168c5a23f48e5b3e68e594cbcd3e6064f1379c83c9056d56e5cb815a28f932e7db965e5ca9fea1ae8a265d18c9e33c8d2a5c88bae0e28a3a0569fd22f597325cd877207a83ce37d8e023f28f9a3778f127ea883e26289a226d973a516a02b0b483b17dbd72e0568a3e4cb9fea5d18c9e1c09f6d809ca1e7a3c19e3749e8e0eb42ef0be82ee015602306783ad807c4821965fe33279f717d5c8c631888f93c9c8ba28682d27e28de63ed8f267f8574328fa0055cfc842082415b5cb815a5d08d4a5cf49df27a89de7d5601b04e9e9d805ca3e7f7412b04a8122015601326a83753a5cfc23a5600f22e8742238600b3f28e7d801c9a229960031dc9fff3f28f322485ff73248c9a2aa5fd328f88a22668a5d7f3ceba3ad5fcb3f49f6b3e68f115c9c0fe0d8532f7f2956e5c9972e7f39ff6597972605697425cb866a352973e26689a21009732055945a4cb85da7da80fe6cf5fcf5c9815a5d0972e55b9fce5979e623808f9a3c48d4a5cf9fab28f8a3a2899fa97f3d72605697425cb866a7f28a4a7f3973e0ff84024cb945a55b8a2629788a206e9732055819e03f9ae17f2d56e5c99fd25979fca7fd972d7fecdf63f28f522198a517fdc95e0c4815a5d0866a7988df63f28dca352973e268898a516973a7fcc2d20d75fef28f9b657f2d72e05697427fa97462918d4a7f25feb0568d425d05fd355b815a5d097267f4895e7f3973e26689a22629732516973a0c386767f9c8ba28682d20d78dce3f08f227f8c7422395fdf22b8a697f6cbaa7f5cc5e3465fd32929fca7f3c15a5d08d4a5cb5fcb6d9973d7f1c2f623e485722788557f0cc8e3345fbf2d39b022aa5fbb2468359200c8022395fb703f83596c0cba633e8d1944cc39e015512f25c88862944f172319b012dcc8c62dc4e0b3ae8e09056d72e3138526056974644b9132351973e2898a3e2678b4e2d18a5e3348bf23208f163465fb33d69faf3ed8dd17eaca5e21788ae22588a24cb97365cc87e6077877220c5fa72f588497d6ca2e0e68a523d48fca0c286e67d65f5f7d78df5340cd0233f8aa97e8c8ce33f8c1d7e7c1fe2135f9b23188f97e5c3127cd5ea73ac9ea60f35f9323188f17e3cf663d8415b3138c860568cd17e2c3960ec415b25789ae264899e26981597e1c3b27e0db6a3735b430e2830a6d083c97dfde720d75e9b0c29f35056d73e5ce97325168a2e28288ba55b82d221e87422399e9a3eb4157055801e0565efb2d39ef97dac5ba5c84c473ae8f6930ecc862918c3a3118cf27da5f7b0b49f1722e9f157ddcc867dcca467dbccf234b5f6b34a9f672f18bce2aa5f6326b83757d7cfca3d45f5b37d83c97d5c3320fa5ef326b9ef17d4ca4a0ff9b657d3c3a207c83e57c8c96e22e9f217d2cf623d98eb17d1cc8e7d0c9a62d78cd9200c8022764fc73f28fc57cfca3e7c65f3b1e187d97cdca3a1ae839a0f25f331ee9f2f3c89f2b3f08edd7c9cfb63c95f2323a835e7c7cf223f08dcd7c6c99e6d95f1723a9f0b3c98fb637983b17becc862918b462aa8d022f18d297bcc3260dd5ed72918cf23218d2a2f38bc63349ed330e8c462aa5ea73d98e056dacfc23785b672898a656d8cdf63f28ea16d5c66a7515b470e29e626d0c3b26cecdf63f28ddd6cdca3e7b45b0328a899223e5afb3219a333159a2f2648cd13ebc97a294444702084452c8cb222c789593b2cc9e34b4ebf2ad8cba2cc451310b8b221444e6b02581bd399cfa63834e3b09381ad163c63a2c2858d342cb163424d7b3318b31)) (q (ReplayFast.packedGroup 6 0x8264e3733c8a4634a8be62fba03e78a42676b08cf2291815a2008ee660098560e5867e25f82665a28a3a1ae851234a8c6632797e67e5831237f8fb63cd972a84a984a60f88ba1dc8921144ca3a2f597ca60f85b6132c1ea7a9426705698562cb867e33c8eca5f9851232697ca16d845e80b8eaa3ed8e3613281024daa10a099886260f426733c8eca056985619f8a460fe9dea3f48265144ccf23b297e60c7917a291815a34a8bce2f597ca11f983e16d845e7759dd20fe851221c9369099d7e60c7917e45e815a5f2847e11782660f9839e0e8a11d099c2667725deb5f9917a056a10e5f25dd77fb983e33c8eca5f9917a291815a34a8bce5f2847e1179dd22188511774cbe62fb9dd5144c5122fa9de96b0c15a2008ee66b0983235098356b0c15a2008fde0e58f8a28f8a26297a05621788ae225a06e28e86ba8368d424dc98461729a27077a07d3f7d80635098093e2dfc66154f23600a05659d4ee77ea8edf33c8d533548d4a60c4d533528d520e58f223278a2e5fa86b23b7968e7958df63f28f5284a8ee53b7ca1228b8ede3ac8f663d8912e3b9a10a4db4f232918a2e34b8d2a1ab8bd63b98f523d88fca3d98df63ac8ede3b28d4a3c1d68e5f3984207a83cd3b9c9722848a2e3528a5221b98413b7cd4a39fd7ce5fa8e6f198a02d381cd4660d4d7f3ec8e6d354cd4a6014b2b3799fae0d548033b98802606899e2898a3e297885e35f948e32997f20e5915e459815a7f488ae225980e4d6815660481ba260810628c8a1e06787e66868d523f78f963e28b2a2768ce233998223218c3a34a8be63324b2b1f9877228c8f463d08fc23f28ede3c28eee1ed882e2078b2a157480335f8ee6056948e2848a2e5fc839639f98222918cf23218d2a2eb8bd66048e0626489a6605980e21b87723eb88023d489ce3f28f0620b4e0732191664578e0539fd48e0e58ce639f97d682e89922699816603887a200c2d222e897a2848a2e3eb9e8a3d48f563f28fc23d08f222004e7f523866e39f532f3218fd726ba0b5144dac277485122564d7f3b989ae45791660568fd635f981a28f8a267c68a5e815840659ea0ca4d64fd726b9ed5381cc3a3344d7f3b997f205698224cb935a35f967a68989ae381a0ba5f54e0725c86ee3398a1228b83960c48c7e8238df637e8dfe3818fca3f08fb63d98f523d18f363f58a528468d26217886e1f889c62eb98122488a421db88494cbd32e689d80e688cb5e55b57473238cd955bcc4e149532f2848a2e25c912e04088863d68fb63b889ae45791663139eda33485263208b267efa0aa1ee4f33822935935fc31e0fe8d7e04e9e6d35fd1664578f126048a2e26b980e21e877282e97f2608a0fa33997d631f87e65ee8bbe35f8d253c4c3fa0c78a4a07f83e60e783a204a9e6d3b9c15a607932e7fe981a2898a3e52386862619fd260381063c4982233c956e59e8eca7f797d64d6815631b830e6899a225d19b1a3728dd63f28f9a3cc8ee6248a0c280c876e297981224c8bd67ad4f13056981e4cb9ffa6068a2652389865fc839628d8ce67a39fde59ea0860c286ee3c45e8f523815a7f4980e04186864d681567a3a0c22258eda60481ba3f28a1e1f9819e3d09a1a2765e8f28f8a5e262981628682d27a383557f7ca3e1009fdd7fed48e1a189865fc839634f982233c9ffa59ea0863728fca84a8df681e98117feccf22848a2e3b297d60c397463748fb63d68a5222088664d6a10a604532f4cb967a607815a7fea066606607f040a0e17fed7f20e58a1234f982225d8cf259e8a3a84a98127fea07b33c8a4628ea07a5f58c9e34b86ae81f83cd84aca462f5a11734a8d3232787054cbd32e81598197e7ca4a1e188927e7532f607932e60897f2845a12984bcfc2378a0fd84ad35a25d8a1228b83960678882294a1273d5a1233f08de20ed61170c783fa8068cf284298120fe981e056897628b831e292915e459980e2cb887a1dc87e68458fca3c1883220b81c62eb83e634a839e0e88932847c12a0df611b2848a2e0e589da22e972a60561173b687ae1d09816844c9965ca4ecb29287023b2610f11f9ddf1179ddd842ca4a2f581fe34a894e21561078188ed9840c8ba239532f607a0564cb60ff06783b583ec6ea5ee60f728f8a66297a0f322b840983bc67e19e94a17c8c2d27c860eb60da0960408241839db6a3a960e380c823e3b88fb636a60df0678241836d36e610a0d717281de0f39eca80d60d317281de7a9dea61c8556f523838a0f089868218dce3758fc23e68de23b9948e261956e289a0d2262981680aca1a80a60d35238a3e2998a5e102885e229889a6039812041a0cf1dc87b5832c85e28e9fd2225980e604810207787721f9819e08d8832831e0623686023287a021819c9a22898a3e2998a5e101935a2178a3a7f48896830980e6048eda07787721f98fca81960c37f48896603a0326045f172869f1582fc9ae33460bb323a0b73138cd182ccc8633460af45d917230e60ab28a8742) (ReplayFast.packedGroup 6 0x354836633c893224a8d2a2f59e7e1ab8a12376839612b8eca1328fde0418e7e5f1983a5a1886e7d644af099812225789ae2648802267815a2698d52284836633c893224a8d2a3768bd631184ae45c8ee645a44af056895e26489a626b8cf224c892a34a8bd62848c462f18bce0e588fa378847e14989a626b899223e893224a8d2a2498bea7be8c1e181860212b97e25f185b65cd44af0b48e7e71f84ae7234e073ed8ee1239c8ba0b49f8a7a488e5311ca2e5249486520949680b886e3ad8c462944de33089ed245c9f7a4124d5360b9802612949e184c10619e8e7d0d9c36619e8d4652943670d98d463c14123099861204848fb41391763b9916d184cc8682d45a31c8a0420d843732ea9a25048c1226888265048c266200815a04885a20dc861223e983661694a60418df66bb815606ea0966b848fb200826605686be23e8df6289880205682661688a4a2979aee217a0ba35485ca81687223ab8f9a36ba0dd354d2b64d793522608106287830e39f83624d98dce5cc8fc20af8de27e248fb168982e527810639f984a5cc82be0d58dce3f08de22879f89184c802099812205685a20dc980a52297f6600810628f8a262978df66bb885e055935606e85ca0679ade0908bee36b9af23e68d223ab87210dcc3720d945a3198867a82e94850dcca1235198365298f0604197320af8d51048c266200815a23e8e0604886620dc8a3e2898a5e81588ae06ea0ba1c397ee4d4a09255b86be1728bfe6f8437382e97e5048c15a200826623e8e06048985a28f8a26297a05621788ae5a486ba0dc4123056880209988fa38186be048815a1c4a0ba1688a3e2898a5e22ba03e7fa45a35a297ca5f98c7e0c4a049048c802056826623e8e0681586be339812282e815a5f285b61c29fe9048c3fa45f917a3c4983e616831e05697ca16d8bbe1688c8e79b8cda3349ef20488b46184a01d168d7ca6168a36292870a5f983f231f845e07185a23494e0760298023c88a3628f8a267c68a5e0e286d610188964d5a0d65fe48fb23e86623518e0523ec3660e58a2e23e8d465a4a0ba5f497ee7969b6280b4e0782e97ed374df4a1c848fb23e86be1ad97d123ece062848a2e25c8d46463918a5f485b61c88eb23d98f6244b8a524dc886e3c498450d9cd466024267200815a099892a24c88fa33c8d2e1ab836626689aa263a0ee374a0ee2848d4a528980661397ce0b485b67e2851383987210d9c15a200826623e8cf224c892a34a8bd634b86ae2578ede3f4a0ee144898a37683960d984ca3f7810639f8f8a6134fdf60a982659f8a1a0b48a326d04f8b39f96865f1983a07a9e75132d482525943e16d8a321324367056a0ee6bb8365376cbd652297f65ff97fa04182d21dc8356218874237687b23ae8ee9144e0ee3e298560e59ac21448eca5a24fd333c893224a8d2a2f58bae25789a2265982e615984a60f8b2e28c877221887e61d0882e84187ad23ec8fa2668e3537cceba37c4f8b6018d4a60048fb23e9faa3f78f8a262a0ee3c18d4252898323b9984d3c1d4a660d98523b9c10639fca1a0b48d530d59f827e248fb2688e35099c802056826683b8d523a08ee633c88fa374d80261583963c18eca6b048fb3b98cf283b8a2e2848d4a528980625e839623ea12a5a386ba3f448fb0e58cf23b297ea39f830e3a98eaa3f08fb63788dd27fc984e2318c6223e4d530568802099a0ee354972a3b78df660b98025a2949e26081060c2836279c9f355cadfaa3e28df7289a0f5354c15a200826683b8df633c8eca354972a0d99aee6b098556bbca267f74367056815680f85da81783666cf5ac352797ca5f986b631ba04d5cac15a52297f660097b60418a267f785b605585da6cf4df705688020999faa292a0ee3e28a262979fde05581ba37d936e52880fa0679ae137dc1ba35094a660d937282581062cb85ca6bb8bfe6b743734dc85ca4dc87223ab8f9a36ba0e9099c80205682663b9837237d8e8260083963c1867e6154f073a098025a286ba33c8a46144a11537dccf228b8a1235298065a3a12a0e586ba6108fd219897ea0c9972a61389623c18df63f28dde3d49f8a29482be21d837a04e936d689cba62aa4fd33c197ce37d85b6774437320082663b98cf2056a0563b28fd260098565f997ca0e5867e80b8ea63f08de25ca984a2869f8a0ed82be0dc819e4da4fd320082663b98cf23b2815a2848d4a60197ea5f38396198a02e3a98fc23789f8a0ed82be0dc819e4db43730c783fa04e83713b9ce363a0ca267f44e3738d9f6e6154e373529fc5099c8020568ee66b08a46099982e60c97f62899b66297a05619f8396101889659f935e6098a3a1aea0d1099dac2291880205682662899b66297a056101889681b8a3a0e28e36601936e61086ba8354e370e28a3a217867e2cb897e38d8c663278fd23a09a267969dd737d9dd33f28ea21c85a275f79a264d44e8317293564d893521dc9f960c48df637f8fca3ed8eda3a087b612686453f4c6c6))) (q (q (ReplayFast.packedGroup 6 0x7908c27523830a0e28a3a26188ba28682d207c972e19d97d6309980e3f084ae37e8e0a2d0a10223a879632b8ed13f0c6ae8299fe26084c27289876f2668a5d07cc38a3729ec63f040f7567948e0a3981e200915e459981a1038a126b08c266058a2a07c86765f58c6203d82fa0cdc33623c40f7523834e20085d60388216123876e725890260385d203d8e622e5843e7bf9c8107cc8021758c26605948e567981a10380e20a3981e261915e4599e4a0d097f20e58f4e064829a72681fa07c5e4b2008c266058a2a523959e6069ac23d69fae3d4a062284840e038828e60789860d782be1db8c627e689326038d3e6088cf28428d2a6048bae789c7726bc4f6f2b687610cdc3321c08c9e0cd8f6e07cc1f20bb5da32639f99309d48e567981a6b08f5a7eb8f562d08f522848a2e038828e6078986085880222e82d284088ea1cf806a30985d6768834a32b9ffe1e5980e2d987d1768d48e0b48802123972e0c383067269e261748e622e58d7e10f85ee768860e7925e577c78359790ddea605433711d833577aca222628a5d1dbc5d63d58ef23d4a0622638b663eb87da1f498121db873e1f9883220581c68275dd328397ed723ccbe23a5c7f27e8d196d9cbd66d0ccf234a5b3330f8d296bcc7e620b5ae333c8f916b0ca125fb4fcb04f8b6a3f287d9689c992149980b7e49f9a2d68fb50a3c28e3efc9922008c4a44b85262d68f1628a8fbd5ffdf927e682fa1d8512f2da85253efdf923edc0a61d8428f567948e605896e28682d244b8fbe0a1828e3ed8a526068402229967a603830a5eec7420d69f1e8404fbf44b959e52398160b48a1a25b88023ef813e60387428408f2a3cb9eb23609fba1ec517745d87b544bd59e5239816286896e0388fbe0a38fb629488ae6064fb752398160b48a1a25b88023d58b4284088ea3ed8742308980e3f4c9a62da87d63f2c94e3354fbf567948e0b48a1a25b88023efa1023c78b427b18f56294981a100967a0e2830a3f0c3ca5ee86e65fc4fbf1cf87426038fbb2da87d13edc80211385062da8fb32b68759113c45211384c13e8cc8e3354f9b1e187c9200c8025674f8b19b8f893e5ca323f44f93842a1293e1ca3a6d04f732869f793dbca4a7994f6722e9e953d3ca2e7a246f731f86f5290c88e7e9485729088553d2ca2e44b44472b58445157cab21574d5f10c8d5d3d1c4267c144a71299eb93aec3fe55443cf28e83cd119c41e11945ef10985ed17cc42617c45eb10985e911bc41e11b446b1078469145c42214547531ca8751110c41a110483328c883123ac8ba23a48e322e88e10f5ca3a0f543c728e83c50f4ca3a0f44d2728d8d2520fca3220f483b28c883920bca3220b483728c8835112c41a112443f106843d394ceba3944db33d98db137bcf6637b4d633ec8d613cdcfbe3e84ec33ef8ec1384cfbe3844efb3e68ef9393cf9a3934daf3e68dad36ecfb636e4ed73f08ed53bccfc23bc4e4b3f08e493a7cfca3cd42b33f282b13a4cfca3a44e573f28e5535dce9e35d4f433a78f853b3ce9e3b347833d38781367cf4e3674d8f3d38d8d3a2cf963a24dc33e58dc12a1cfba2a14c073ee8c053cfcfba3e44d9b3ee8d992a1cf6e2a14f3b3dc8a85276cf4a2764f373d089d93b5cf4627649233ce89213b4cf3e2484dbb3cd89211e0ced21e04d773b587810accdba0ac401b35d8019358cd6200657fb2c0847310784715fdc3120f2ca3a0f257ef25e8a5328b8a515d1ca3a796475728a87555cdc9ae5d157332919b65342c42e342572b10b9ee91d6c7321d647671cc8765307c8ce307548b10c9e69115c42a115448710b8485122c42e122451b10c851929aca3e29a4a6728f8a65298ca3e2984a5f28f8a5d120c42e120447f10b847d11ec42e11e4903231890123dc8c623d48ff23188fd1fdc73a1fd475f1cc875d1d8c7321d8484f290884d29bca3e29b478f1cd878d147c432147452310c8521214ca42214484b2908849216ca422164d3b2918d3934aca4634a4d332918d31005c0166cc45ff10d85fd463c32679b43f329283f10f9ca4a0f943eb29283e90fbca4a0fb4d2f2918d2d34dca4634d518b3249fa1355c42e355418b10c818945dcb26149517333485267b68c827ef4fdf25e870259e9f5a5ee43f729283f53f4c3c627488313ebc78622487d93e2c30e3d8c97a28b83627ec8fad3c8c9a63c4cb5e3324f070218145277c7022774eff0c386451d5c8c6316875530fcc5a30f9f653b9ccf23b24ee32e99ff53b7ce9637e4cdf2929f4d1dac9a64598b5e2288cde336894e1f287da2bb80921da4eb73218cd939fcf663bf4de33088525376c7727a087b27ca8ef1354c3260de4c477cb87ad23ec1f207e8055132df860d544af28e830a0f2436728682d27e2426733e8cf62aa4123200815a099812224a893226b899226789a6354836633c8d2a2f584ae19e904e524949a520949631385b621b85262d38bea2f987421d69e4112bc15a2008122257826626b8992269899e) (ReplayFast.packedGroup 6 0x299c8666bc40af2d787da1f4894e02b8f21200c73e3f447971b7839a5fd40f727483c503ad48e03a935a1e5959e03d912e2898e826038a6629a80fe262885e22598166048a1a0678742376455f2898a5903dd81a44c80f6523959e03a935a6069ac23d68e06359981e200981628a8a1225e82be157898e318980e24080fe1cf87b21ee891a3318f61359c8023ef981523cdfb26b04803606959e1e580ea4598802607959e5239ac23d69fae45897d6523959e28488f233c8c9e34b8fde5fc4803567948e0b48a1203a87962008b623598f5a6b091672178f31458c30e19d972d457c7020fa513303a88824d6512f1e5948e25e89866069f3e6074fcb1d08a167cca1013f0c6ee12b4fbb027876106dc16e06d4faf3d68e061ee434322383413a3cb621494caf79588e9296c99a299479703a935a52387962178e8e60380fe260959e1058a562968896604819e2878cae3764f971cf82be23d4f3b24683613a3c79603a88a21054e63327870234e4de32078b6b3be8de92d6c5262da8b5a1d84d67523896e7c98de223a4cb70328149325cd2e34a86ae2eb83d220d8c477da8e012e5c1c608d479703a935a52387963a09dea605959e06e82d20678b95309c9d22054c1f7c7835517ecc9617e8c1d305c9227ac87b52e5d81603a935a523980e03f887e1d09aea6e09c0a022875d2e1caaa211c7ee2f28849204df2e238479b37f8f0e3e5479703a84151a3dff634a45d324687b10d2cb8621187f50d0c78621343370c386760d842cf1dc8831097c0921d740eb03a885e09782ce458429f175813e2d982a20a787d2027816e06f42cf09780ea217948e100967a567830a2878a263a08296603981e297898226298160b48c265ee42972678a5d097c0ea217880260685d621e8866603981204f8b663eb87d2263825e0a8809e1308ae6304425f03a981a21e980e217880204f8b661f4886660485d61039f9e07f87f20a6809e06f41673be8f2904bca1604b40eb03a88ae059412f1d08c4684041272629fed03ac0ea03dc81252340eb049816652380ea038981a7748f5a3818f3a56740eb03d948e03a83460d09b1903ad81a049948e059959e7748f5a3818f3a0d380e9049d48e606897a05980f6200915e45982967748f5a7eb82ce038812604b825e0d683020c2967a33791320f942cf60682960b398163ef981d0bbc2ee3128a2a68942ef312912d0b3d81e5678a12523897a7748f562d0880223aa102308873e3f487426034297607948e0af9722567428f03887b1059c16628980f629a81670b38166605948e606897a0a380f62009c6a0bb981e19d97d65679ac23d48f5a7b19fae0cd967a0c2829603883590cdc2fa45791660cd42ef0b380f671a8166605948e606897a200915e459959e6b08f5a7eb834a6c8835a04983020c2967a33782ed0d2d48e60680f60a38166605959e6b08f5a3818f5225e8a2e200834a28a89923158fca6039a827e4873e1749ffe1eb8c6618dcb2633545d36038c56264879a6029d710b3d48e606897a28b828e03d88020d383466c8813e603863619d959e6b082ce3d4868e398821612385d61749d211a3da821238b96359843e72d84ee1349d727388cb65fe877a7ff46370af81666058f166074167606948e25e8fc2059828e2828a523d58b427234167606981e0598fc2282948e25e80f62009b22294813e3d58f5a6038b423819fae23a835a308891a45d41676078fc26068a0a22e948e25e8a2e0a380f620080e20d28a5271a8f523d58b4223aa1021cf8ace3ee980e1e59ffe305816618d860674e4167200848e30a868e0598e8d0a5c38a3d383c606481c60a551632898a69456c99e29b4fc352382d25674f8f1f988310b0c9d220c428f75380f703d88ae523828e60782c203d959e6068a126b08f563d697f26da8e060e583b23cec9860af82d26058a2a318855e240898e1cf980e1ec877222798110b0c0f622b82c132bc73e1d098163189f910b0d48e0b0834e204d59e6068a126b08f565fc9b6a7e242c303d88ae0b045f733c8d31157c2be7d542c303d959e523828e607981a2849ac23d59b6a03a834232b41971d0a10103adac23d69fae3818f563bc8f528188a122619162456972e0d798160af82ce0b08a2a31888aa227890260398121cf80ea1dc9e821f981961eb881220b8d6e3e3855d07ccd6e3ce40f7567948e0a3981e26180f617d8402289967a0e2830a07c86765f58fc212b8dfe7eb835a0af82d2605898a7d541f317d959e03d828e607840259e948e0c2898607c836117dd59e523981a2849ac23d59b6a17d8caf7e297f117dd48e0a3981e6068cae19d97d65679ac23d68e0610380f6261880245791660af82d26058a2a3189f9a240892e263873e60387b21ee877233098127bf9b6e07f884e189812604b87f217d805532bd48e5679ac23d69fae3818a1203d828e60789862008f620d5891a0af82d26058c6228a89026d3873e04f87b260340f7567828e60780f6100967a)) (q (ReplayFast.packedGroup 6 0x69e61b33108aa986bdaca12a9a8986ad61a5878d3e58861a7104826a0de61a35b887425b6616b2918a4a85aa1a2857a15785596ed868e16a2918a4a5ad9906867c6ee636614f8539a7d866d8a262a8d3e6294b1b2c6847d864c0d211e614b852a191865d89a0779375864ca46292a19262486d65a661932918a4a1ae86be5ab618f022814d862c0ce12061872c58481860c0b2044617f08680b2042617b8599a7d85dc97266561732b48c1a30a616b292a16a85bc6d61b286be5ac616b2918a4a85a98ee1ae96c185aca4629286b21b196d5859ca3e2928411858c2560de615f1be86e25b1615b2918a4a1c461571b79959854cb1a120614f28f8a4a0a08411852ca4629286d21b386b65b5614702e847181bc7aa2cd44432af8afe81b8441850c37a103613f3d48fc32588fc184ecb3638ccf4238c572b2c6972984dc7c27bf61331dc886e20c612b2648a2a3129f91848cbd21e288491f1c7c62b680921d9423721a823534ec0d234e5f5f241891a2949f5e0f2611f3d7882d846c6721179de1845ca2a130610f00a804606f60fb00a804606b602f21ea02d83bdf7283acc9233c9f6634c403700780360bf60e34d5819e56660db0e98a05824e09256560d736d8f697c1c9627c160d306981a24bc60cb8488df9830d60606693b582dc54e78560ab33c9ec36a08d31316ca2a3169ec27e460a7373a09f6da83a92e3c18a2e3948b5228a05826c53e71c60971b6845e7365a832e3851d23ec17a23e81ad0eeca1e06983b90efcb1a6a043ab0ea89be0ef608f28a8baa3168d19822c83626d8a51271c9c636e60873e08b356ccc0a22404d3b1228c9a2c68d39190cc3e6cc8c09109c41e10986417e8dfa23d56083271883181fc77236e5eab261835d23ec09602788f50cac32a23e5b3333c8ee26cc48fb23e832f0ca83f20fb832e7aa607b05b820523cc8f25cb4c0f2238bd6303606f2cd8f42388602f1d08772282a02d7f1c54a76343eb04f9fc50cac39e0ca83e9819cd8e3e0605f1f988357d5c30e7d5605b03f8355813c19e6df57f70b4896e0e297f5812c96a25f951180fcbae34a600328ca00180bde820598ef6807ce0632e87ad305ca321dc8c157fedeb22485f23286830e7c85ff30e284ad7fac98603f83357dfca0234b57f70c49f7e5fd5fc72d988aa1f45fb325d9fb17efc30a7df84ad7eec3120c394517ecc96a26195317eac96225b89665455fa754d897a6815fa33bc881d7decc6a31b93a17dbc30e0d75f5b00885217d5c30a5af5f4f1d081657cdc89629a5f331e1888e1f65e9f0509e9d604cc4e267917132cccb236e4c53149894e31487da60487c97cbdf860d65f2b2d185257c6cdee3a65f077d78fc17bac3963d3c8820678f4d7b5c9a62d787c97aec99e82e4f773a78ddd039cf7603980197adca163b55ea73b88c09140cb661405e978028dc93c1c0ce3c1581f2fd8525605df6634a581302484c1603c73a281567b3d08019567c10208f535b2f598253f0ca0a2944f972f588493ccca0a3d24ecf82e95951e6c39a1dac6e60f340f707780f620d423707782350ebc39a3f0429f3b38e2103ac29e03a89a27fb80ea0a789a210183fe4d6967a567838a287819e1da980e21f879a2889dea22598121f9877207788323c29b6a3bc83ae3e59e811e6c29e03a84064d6876a603887e567819e28783fe59e838a268981604888ba25987423d982be2899c96297981e22598121dc8dda03887991dac29e03a84064d6959e06783fe59e838a2689fd204888a20508b6628887d21f698161da873e3cc981e0af896a3d95e8f34a8d2e2eb86ae79988397a2c38a8235e7f0e283c91e3c78e2565e7307782cd059ca167a081662385e6b3a78eed799cf1a38283cd602cdde7b1a062359cd660f1479b03a829e0ff967a101935a0778a3a2688a3e0de980a0c08799796dec60f35e572bb87590a7c29e84480e9792cf522945e430c8814d774cbaa1d8581b1e18849356c38a0ec429f606829e35682be6039816755ca0a258887a1d08f613b8cbaa3b85c9b1f98e9d6dbc09e1d758232558375356c29e603981a6058a0a25880ea21e87422948f523d58f5a8188b4238188e25678122725981e32e8d3e1ee98220388cf26db8d2a24c8d59725cb6255b5c8f2bb8765720c1de0f35b6f2eb8bd678998116d3cb623365a830348489689ccc2755580b03a8f320de8302250a08236e57f33de8b315f5df5e29457bb04d836d45dccf244ccc8634a512f04d837d3ccc92e25483790a7d81a6058a0a258959e0488b6644c91760af912e607829e21788aa294935a06e8f560679ba62d088ea3309b990a7d59e0a78f3145dc0ea050836d44cd59e0488b6603a81426069816282896244c91760af97224d6819e2208a523d59b6a0ef57232d988aa17587d214180a6523caf6130517703a91670509ea144cc9aa254831e1f688aa104512f2d9956d3f7c8822944fd3255837d3d7df6a3d74fbf0c7837d3d8e1022d08f562944d672468831) (ReplayFast.packedGroup 6 0x80562b33188b718abd73224c9f718aac77221887b18a9c0960bf43c73c68e0a0f162a322f88c21d2c74a07c621f25389322d9a21d113c87a665413f04f8b660fa85d611340cb03280558a7c5de11686598a6e0e60ed629706787423d949b701984490bcc9b60ed413304c82f20db62932a18f9d8a3ca1e06983b58a2c71219562871b39861720c39a720628306683b5886c7428869e25279ccce2f5889627889e6212a27f2538d29789c86278962731f98b6a205623b1a09fbd847c77221ba11d796de5a3a8619f1cfa239304c8aa304580b07787e660283b51bec6fa867621b886a27189ec74289c627736d8f2d89cc96a28588e162ecbd662e5e4f1d09e4d89be1126824c4707787e6311626b19f866a5d84ae72b98759899ccf2898c70634b625f0c99165896cb9a20761b3317a1b1895c89677a5e670e686ba0779e6679c4c470f48c46892625321a9e81893c5ba08e624b21a883179cc87e1f99e712dcc98a2dc488b266878622287cd891c896611624321f824188fc87e205623b0af882d88ddf262384ccf2f588967cd8cce297491328e891188cd9a20d099b13b5cc9e34a49131f981de21aa1ea0f189123b58df988bc7e642a622b5d385ae05662271b586ce63462231b386c661d621f04f87d9886df6a3ca5af31f9a0623a789126bc62172f58851884c6ce1ae9889328ca9a2a88ca2875620b05ba209883c4e65c8620b0328201881d47204092d1880c75e1d69efe0248ada14160872f78d2908fe06a08f48231889efe87840d711e847e0358b21206c81a26d88213dbcf6e1bb86de64f4f6f66286fa63947bf1ef8f6d24dc48a13e447724d8932196a0b611d5abb54e874254757232bc9ab9303cc9e34d4ae32b88ae62404a4304f9721214c89e214468f2f5868d11dc47601547831e0a0851a3ca4230389fa1fb8b521a361ff1b9a02d87ec87a6784b970388b9507dc78607d61f707683cd87cc50a1aa616f1b186ba63b44b385b84b25b561ef0078022080603f319a03d87ac7e607783c6879cc4620c61d71cd88ca25660e38388866589444f1138505838c86221e9639608c93260860b710d842e1965eb714ca0b5432c13a879a1d512cc6ba12c50c71f687ce2b684c142ac8ba7ad50a743190ca015481342a90a6015411f20487ad046c11a000811d44bc32644b4a631af86b257d49ff2268a6224b893621389fe0f94197285819512cc6b21af96c1110c4b211060d3834a0e1857ca1e83f4fcb2598fc904bc96604b5fa71b2a15d35ddfb27e943372618335356ca1235642b323082b11cbc72e35d47831cb87812bbca4687a46a32bb86a1252c4da252604b261a04905fc17e146515f267a0b13d8c3324574a432918a41111c41a11148ef2588a0a3d8482f26288ed0a5ca260a5475726387550d2c86e1dc882d060ca0606083490dfc3fa0c7837e337812984cc7e684c61eb232873626b8c8625651931ad86b246461e72a68a928718b6d878c98a2889f91877c96625f9281876c4e611561c722aa1c5875c7321cd89aa1f561d378b9e0a1529ded78bc52e14f9e2d797c9aa1cc87362d99e5d873ca462328736856cc9e8565c831bb9c81872c85e7b5886621e92497e8ca0e21987e67e88fc1871c7321cd813a26a87cd870c89e3e561bf86f8d4a35192a986fd23e34f92453e5c73a1cd8f957b5c7321cd9ed586bca0a8498fc147ad1ea869c9ae82e617b13a9abd859c3963dc616326b88ca1cd8c8e856c3262565f077c183c9852c332197614314483657aac74248a5ad349887424a247f31a09ea907dc1f61fc884d3e6c88e3e648ef28888f51a8c8ee1d9469f1a889d61a74f7325b8f716b2c9a25cc5a8b6a297c207693616a2c1ea077934d69fc09e2b984c169ed24648c8d3e48f5a5b66f99b634f99b968ad95a6548d3e6554f072c584ce2b784560078481251c51a147802225144a710784a5252c26e3c149472a3845524ac9468529a7a0cf892a185861e0bda15a6b29a8a85e894a6b4821669f826a0929a2a69680668505ad32ab8ad62b49ad202784c169ee14a28f8a4a1039a7905dc176146494b86b8949853d546351953d6afcade6aec09a115494b6a29abe12da14e68a492b28f894a292892a8698375695e1621044947695894669ee15a69f494728f8a4a69e89460988411251da56251a15a6965a7b6959a7a8569abd69ee15a8595a572519a7a6ae8a3e2928412098871669561bb098820986dcb1611f616b30685f1399ce661124cd31878cd1251c94686d61438508449251e15a251602f0e684ad691c1a625fa02d690cade13b808e11549472519a461c59a41251c9466ae9abe859c71e6b25abb1c687166ae614302c9acf8708e1d251e16628f894a292892a085828286e80726b3a142251894a181a1696b3e1ba28f8a4a6b29a2a12d80b286f9ace2b4844a1038e1e0cfa1c3363810986fca3e2528a4a24a861e85061bb2518a3e2528a4a24a840e0de86161819a8a85ac65685a61b78569a7e69ec716)))) (q (q (q (ReplayFast.packedGroup 6 0x1aea2854d3d34e72954831509d854d3dcf214e9b9126dcad226d515b620969e1b7986518dc3260c78705157d7ca18d9482268855e32bca26297455f32b855e03a95920ff966e101885e1c78716225934e5f09a8a2d48da280d4caf32b97d215795920ff966e0e284064d389a22898cf2297885e22888965ef97c26a287727a3a1ea32783125ec4caf15780ea56483fe59b84064d38d425f3829622581ba0829a8a0679b7518dd7ca564915a5f3899e32b80ea1578636100966e45697ce267838a19986c65d197f637f97c67eb9dea2888c562299f9a5ef82be2609f6d18dd15a5f3899e18d830e32be0ba5ec463745697ce0a5934e45697ce267885e5d097be26080fe22597c2287819e18d8dda5f1873e84a46371dc8a3226088ba0b48a1a32b835a3088dca3759ffe7ac8c6618da0cd5d0c55e295ca567f4565f3158b71456d7b656480ea3a097be35097d22898cce5f0877228c89860e5915a5ec8c6e0c393fe5f19dea22b934e8579f827fa53ff22e836637c8ed1456c0ea35097d233c8a26261833e3278eca7dc966e83d86ae262a23a0b497c5157d3fa520812615797c65ef896e28587424ff97ce0e7915a4d3889603f965e5f053ff4fea30e52053fb28997414fdcb926a08d294f9d7c25ef97ca3d7de2625c8a0e3d753d709d824e0f94cff2fa8cfd2f2cbca60653c70ff8a6d4ebcbe633f53970f8a1b94dec6927c08e454d9c0622ad87a623787528b98b394c7d76e5dc8d4a5da4c171dc89863058ed23318d825c9530340693c5407c39687c4be33b88be26d0501b4c092d24fd901e4068d4635293fe4fe8c866d09b6630e8bae4f98f2221993d625c9e263d7cf5e29453034b493f628493014b4d3664ff92d24c78a2633393794d9ca264b4931e35093fa8d89ead4b4d3ae60493fa81592d24c083964e59365604e0564b498127cf40db03684818dac2962898cf2321a08630e8d193adc99e3ad4cff7be8cfe44c435f0c386760d75ff77fd9b41604d8124d9636707a859d8d8ca260f0840a2688a5e225937b4f993020e293ae1ae93668a38dde7b183ce07a9379604d3c60cf930210293ae0e5939660493f9881db6a8a353973a093d62608a261a08d424ff8ee6333937a4e593e61ad85ae142830e31b8a321dc87223a88e927ff89ca1aa5813289901e40698114cfcc4e45c4ae32b889027e6898e3ee4b7b2b38b7930dcc364cf810603e93d530de20654447672b6876529bc9a229b4b7b237856a2de8c358d7c8de15a8b7a30b635b09f81b98d5db7e30c9b958d4c032008814d391cc1a17b4d9f07b8d9e391634f2af84498ccc6328cc634b12484498d1ca020fd63431b58f857dbc6667db476f229876d8b6c4065d05727260972589cca0e22097ed307cc1e06561e78189ec60e2a2d9254ca1e2dca1e20af873e89c83a9226c89a2545f5f07a86ce0f39f5e8795e430c883fa07e83e5397c376790836d30cc2aa2378c1a0b78e5e30c418333c818234a40bf02f81158cfc7ee216633b10a842e13d60d783582398cdc50613e80ce122622b88a85b616f97c98ccce263e9a14629f85ed8cbc39a0c486de0f5632b02c805e086811181bcab22c0a06d8c9c40215763232f591758c7c0c215c846d1e3cb221e3631b31f86452e4cb9214763177a197ed359e0627b18d658c4ca322839c99831c7e621a81e220d9fcb831a03527fca2a33c8d19254c1fe27f840227889ea21389520f949d70f483ce246891e27489d620f9fca349630f261a0164d38a267fb8e8226297be7cd97c61d097c228580fe597cdda06795910e7c8ae456437f597839e0df630b0b49fbd85bc2d23e1608b0e686ba0f351bf46f959f0c98c8e82d4e5b39686ee1ae99b1396d94a1b5997534de0627b18e59241c5ca567483b380a08a7da890620e40f70779ec68188b521ab8d362eb80f512ce16e12c49ff10089fd887c8aa887419725981958c1c0761a648fb23188f902bc9a602b5fe725b9fe532bc96e32b4ddb2188dd98c0c9923129fc15e1c1de07698bd0f1c1de0f1883526fc1ea26f533f4cf80fe5e162938a48c291bdc66e1bd624f03ea24d3e2c1063e2624f19b83612d4e0627b181de0b0c3d20f3891a0b04893076a24d07dc89207d4b4b2d48b498bfc6e66364b4b2d28aa9603c8ca60362fb17182398bde1124f147f30c287f18bcc68253162ef17185ca05662eb03883791f2cb661f262e73b08f7d8b8c44a1554e5b07780f703d891a20e476b0e68769167c3ce1678e5a38049bf34a8d2e2eb86ae82283ce26f89d22948f5e20d62df21d8a0e2948f527b1a0628b64fdf2838fdd8b6c7e6359c1de35962d78188f525fb608b3809ec67da8f52822476b07687691e2c78a21543830e083d58b4ccf28238c3e462d18a7d94fd324c8fd123ac2d223a60eb33ca08e83a62cf7e689022639efd83ae0ea34b62cb2eb8ed58b1c87a62562c319a868253546a302986a18afc55274a62871b1a2858aecaf61d962b70c486c60f4616f1b5a16d805ca26) (ReplayFast.packedGroup 6 0x2b18b3535acb021e98ac684e84a52dec07e2de4d673df8f3630a47df3308ac61318c2a7b78b3d1a6c7de7408ac61a6879201d8d66728456b01f8569359cd6a185807e71547df1a6879201d9ca2385848e73e8d666c39a421349d0a7328ab22c08b363de861a1808e263e99d1273d8c1a1f74d6773e80767288d661869d11359c07672880aa385848e1a687922e69a2673284ce1359d2a7428d663308b3e1858f827158d8e018834e6075a2701d9ca2385848e1a6879202e9a2671580620d381163619c1e71cc2aa8cc5a2701d86167284d6b185861a7159d1215a861a74488de35a469b01d9ca21858076728869a6c39c566899efe7404d6b73e8d6a707c60273d5a270188076728861a7448ac273e86020d38c3273d469b01d9ca22e6808e6909d0a2ac869a74a9cf2359861a7449a2612384d27329cfa2c08cc22cc8f7a389a31e7079b2b09181b5689c61a7449d2a3599a427428e1674086021859cf67159cfa306807e330a35e1e79d064f5c27279b469b01d9ca2023a0421398af674082ba2039b8d0aec26e8d481ad01dc54a14f9cf21549b8e01d9b0e0a9c26e06e407714f85526e3854a73c8b9a10e80761a681ba09f880674140772e6853e6ca9a260a980760d39cf90adc2aa85a42a7152853e1549b8e6ca9a26027806673c8aca10e844a3838e1a1738aae0a9861e74442a73e9833e1819cf671c88d60bf80420a982ba0ad81ae39193d618a862e1c19cfd71ccc1a7b95a2714f85526e3854a73c8aca027806668984496cac4b673e5a273878d8e6898aea0425a2702c9c1e38ec16e38e581f045811a02c821606d9c1d2bac21606e469b1a69cb12abdcae14f9cf91a6dd6a14f9d0101de09a715406f01b9d7a14e85527438d0e01b9d7a14e8d161549d0e2fd806e75e853a8b9406f6078d1601b869a69084e6810861a38586161808aae01d85428a1407775a9d8271c9d426898076876469b6ca85426c3406f6078d162baa04201b84ea3439b1a6c98cc685c406f1859afe01b8e166c7861a1809b2e1a69b15876c8de30682aa30b8faa0698d720b86043023a1d975ecd16728854272f9d7a2fd9cb975ecb26150a04272f581f345981e75e854214ea2ce72f630f4f693be35193e18b3cbf672ea043343a2ce7315d7b038a0427159d7a73e60436079ca21549d0e343a0418b9dd12742a2cf32ea171810dd126079ca273e84b632f89b638685ce8106173149a1f5810e1721819cf575ec36e8c3581f8b3a2e675e8d16185a042343981d810c61a81060672cea06604560431509c727bb9d6a8109d818b3c61675e9eee7409c568b38d0e8109d118b3deee8b362e7345a2e62fd9d7a7bb80e2343a36275b9d661859c660db9d4a0d38cc28db636375e86168d84e3338c8b398d8e36271d9c6232fa1f58dbc1a24b56363038a0420db9d5a8c3c34e8c1c1a206992ad8b9dd7a7bb861a185a2ce1509d8275aa04271c62cf743a2872039d0175ecc6275e61f7068a1f5768c6168b35d7b1858a2a8b35a277609a2675e5b336cc9d5a3319d7d6ccccbe32e9d51345de6e06e84c287a9da218580aa0239b3214c9c567409b0e0898d0e74488de345930187dc1a64c25b3306e9e6e6cc8d0e6eb5b3306e84c287a9da202a9e6e308a1f5345cd166cc61eb87a9b8e14b9b8587ac54614c9ca1768de6e13081ba186861687a9da287ddbae1809b961859b7e6e69b9e01f88de2b38d1630c89020d38cbe1c79ada66e9a4214961eb180861618684c214c9d1273d9c568c19d02768defe5ce948d130c1ba79b9cf23459b9214e9ca63438aea1859c5a87aa1f61309da27bf61f774b9c5a747890281061eb74b9b3202a9d1e810c8de068930179bdd2a06e8d6574add2a153854273c5d2b743853274a4d676e49baa14d9b8d111c13679b42f3077838a06685c608e8da23698d666da82f10b0e0421c8429f3c28dfa0b040ef2b587520a78445039c0ee0395f9b7e681956ccc0aa6cc61e73d88a023b24e633d88a0239857f71b186665fd61bb28682d21ae8f85775c6ba19a9dd61e5618f33d85f9856c5ae1c860cf0b4a101457cc4e4575fa30699fa180fca2e299a03e36e5fcb1ba901d7e6cf1e8189e2523aca1a23a58672678a2277a8c567e69f920be98657c0cc628784237067a1e636882357b2c2be8ac5eaf21c82cd761ca1e067a2513ddca3628688ba0e583663398f75619c7be149581b1019f3d604c9ae0df4a6f1018a6d602c1da1bf83cd224d7b27b288915f2c38a067886a60257c78798ddd5efc76a22097d55edc1360de57b31b3a1f52e2c7226d89e991fdcb8a1fd4db336c8eb1332cada33247db1ba8bbe3398d25004c9a61f6400b004800a18c85ee29f847111bc46e38c8b315dcc7e67f28831271c87a3f0483f3809f6a37f8a3a1dc81ea271883d0c6c31a0ba9f61522c67a0b481063074b830628b825225743725812105cc17206c56b31b186ba63a5697033a18d564d5925d096b21ad96955d0c6b21b0969959bca468565593)) (q (ReplayFast.packedGroup 6 0x5f088664f9401724ca0f5001c0761a685420059b8601a9cb20278aae14d9ca68d69cb6026821609b824e6c19c16001850a02380b602f80aa06f40bf72e816a02c8d122899cc66cc852606d8f7a36681ee21998cd02ada6e699817a02a8d0614985d65d440b7027873269b9a662b6a11606f8fba011817a33e8cf62d2408f027873269b9a66131849e72e9c9e2b68b1610ba1160998a79001c0b22dd808e731810e02f9cc202d80060189c4e181a16a72a41b733087aa1318b3d02fc16a162882a367851502dc0be02d8bea0449cba3648cc23d08b3d043c16a2dd8e7a39c8f4239085161629cc202f80b62fa9f1272e40b71ea80b502fc4c602dcbea72e408f05a80b2108860a1879caa71382aa0d3806202d8e3e145858a1609cc2727808e39d8d8e35c810a04382de1318792235876672e408f02c85ea17c862a2a08b1a023848e361810902dcd7e3588a8217c40ab3418cbe731409b01d869a005854238e401701a869a15085360059d1e6e7809a8d69d61026c61614d9d1e1509b9e85e9d66026861a75b9d4a3308ac271980aa11586022a29d3630682aa02d9b1e1799cde2c084a209f40b713181b502ac5426e7861a14d9d1e85e9d6612384e61339b1e737860202d40171a6853601d80aa3858616186848e18080167469d2e7169d162b08c1a0aa80be748828a74984ee1359b12733834e0189c7202e8d8636f81160b78792235a2b90a2c2aa3068ac21238cc206d9b121349cce2c0827f18c8b3217b9ee23df41b733081b502fc0aa385848e1ef9efe523a1361309d261e488d66c482163308c2e0d3811a3638fa9005caf61808e16123861a185854281084ea13380be005a35a6b69b9a6e99bae6df9b9609f9b89005dd727539d3a75d801671a9ce209fc632330834e0aa937902fce1613384ea2bda042180848e18580be71b9d3e6c99d52739834e0189c7202e8d86042887e04540bf38584ce2bda042180848e18686162ac80be16187fe73b9cd206dc7aa2cf8c1a35940bf2ac848e2c080b66c69afe6cb9b16330828a5fc40b72c087aa02ea06e3de8f823898fa636384a611c850a02d863271882b675640b774c9c5e0d38062045406b01d806a1a6853606d9ca5023c42205a80b2301406b02d808e02f86161869d7e754806a71b834e09f860274f427f2b18c3102fc0b601a8ac61a6854214d861602f9b9a6df834e18686028d59bad02fc61601a8ac66af861a13a86027469c5a74b9d160d38c3102dc08e1a6854214d80b602f9b126b6a17a6c940bf6909d260a99ba502dc0766c180761a6853672985420a99b85023c69a150853601d80b61e9879e023861609f408f02d87a61e4869a150853601d80be7139afe7189b7e71684e6023a20e09b81560538e5e1809c7660880ce0c889ae7178cc2714865a12886325d9428b3e98e2612385862c0863211a850a3d140bf01d869a15080be02d87a61e7853609fdca609f9b8502fc0b61e987921a6854214d861a02f9d2e6cb9bae139808e0ae40bf180807e02d879e1e987922b1869a15080be09f9ada6e884e60a281560cfa35509fc1ba09b827e6c840bf02d879e1e9869a15085362e69b926c493d674840b71a6853601d80b6729861a1859d2e71680be74640b702d869a14382b1179c26e033894a121814e0c9a011143c54214386161869b7e6eb80be6e6450f2c9873e5c8861618081ba09b827e0db87d21438806753450f1439c766cb834e1319469143ccc22de9afe7178c1a1f740bf3308b7902dc69a150807602d806a02f850e6e182a66c1450f02f85862c0848e2b1854214d84e61869b1a1e09b2e7b38cc238c40bf1238ac615085367299b1218684d21439d2e7339d1a3308b0238c9ecd02dc69a14d807602d8a7e2c085e67299cce134861a74680be6c445e702d8b0229f807616182b21339cd618687de73b42b301d869a06dc5426e188068d69cb502fc7de74b40b7123869a150853601d82b202d9ca614387821869d1a74b8cc24d9861671640b70ac81b61a6854202d84ce6e285e670640b701d82b206d8586123869a1508b7614d84226e19c16727824e0348aae81e88266e19c1605b9a6269a8ac61ca880639a9cb62cd9c4e2108f7a3df8f820d39cc23cf8a863b08d8e04680be2f08752045823a31c88da02d9ffe36842b312382b21a6854201d9ece2708f823638c7616180b2044821635a84ce38ec1ba6e14d6b06e9b8931dc48e1a6853601d9ca673384c213482168609b11270c48e3cd47ff1339cd6330861a73b45871619b0a1339b05161c4da1399c9d0accac684e41b712382b235a869a150853601d878206d850f7299b92708808e6ca42b3123869a1508b7614d842201d850e16085860ac878220181b61309b9209c9d2106dc4e66e19c16021826e06d47836c19b126b69af6179c09a38e42b32b1872a02e8f363de8f7e3e08e262a18c063b08d8e85188be201875204581120c385e631d87fe25b82c608e8da236ba0620ac883627087822484f37) (ReplayFast.packedGroup 6 0x837a06a7fa428b01a8a263338e823ff8ffa4d793624d492b625f8a321dc8c6e0c393564ff92d231884a508fc06a34780b6293823e0a286ce157423f34780b6215871a2a0894a229806a2898cce29393125a0968621c8636268823d18dd3121bd943d0a2c38a22988561c68a82252806a2898cce33c8a3e28289a2297885e0e98636327806a293828918dca262688a5e33c9b427dca0868998bc62f38636346a0b686c4a0b0e2806a2898cce33c840a83d8a0a29a89321dc885e6a29e8d229c8a601a44fb10b842a13e428b1579a8a0a2866a1084a83252806a3a0935e229806a3a0967e2898cce609982a270ca1a5f2494b01a8e82289a2da0a9a0f624c9f721ab894a59f949260a8682145494b01a8a4e289a2da83d89321579f721ab9b422eb82a63338a0a2a189c11c6c06a2898a4e1c6894a8b6876e33382a683d89c22828a8224c9b422eb855e2a1c1ea5a1943e0b49f99229c98a22949c301a8a261dba2da33382a683d89326d08bae2828a82270838a0e596752a0d67e52482de60a4a0b52596820b79839270de263c28f1a6da8e0a0f3968680a943d252c71e1c6806a289894a4c48e82333838a4d793621dc89c20f38e027da8a0a26289a240685164ad4a0b01a8a5e2178f8d270c06a2898cce6a29311252c06a29385ba15748db287819e0e2a0ca5d1485701a8a2656c8cce61088da5a3885629788ae0ae936d236c06a2898cce6108e8260c8a4e6bba0563b9936e52897ea15788720c3866606d48a72898a5e5cc8c62134a1128ac82fa7e4840a2299dd1215c06a24c898a2689f7261394a21ab82dd02dc06a45780b5210c94e3208b851e3ce2e1e3482b1178662772411f2598742218877204747831999f211bdc2d203f819689da0dd179c38a3dc45870c796910f2c38a3569b3a0f2437f3228b4633643237e0835902fc30e1bd406b01a80ea38d80be5d095ad02fc0ea01a8d4638d80b75d095b5026ca2a2648c4a45c406b03a80b6352809a02f8bae2f5806a61097ce0c8936e21d81e23f08f52818a05d01acc4e7dd86ae3219f4202f80b6026852682f85862d885e601a815a16d867a09f43232f58d4a6108bae23595b2048813e21987e660ca11e3f040bf02d8d4a33c809a45d9b423b58d3246091863b880be0df885e30285d60c8437f352896222e8a2e3f08f525fa8932461918233c8f921c198421e0830e0df94a11e0cc667ff877260ca21e0c843d70c488667c140bf02d809a35291764db91866d091823b880be21788863028c0260c8b6617640bf45d8d4a4db8a0a3f08f566da980656c839683f409b02d809a0f58c6202f43d702680b60f580ea352918246195b2129ccf227f8ee234aa08e7d98be2048a18e20a43d702680b602fd84e35280e9026c0b632191762eb80be68ba0be82c949a269982a6d98586026983902dc0b66158c861e080b66158cf20f58eca5f980ea600932e52795ae06fc66620940b733c83d63b297e603a980245f917a31b855e129812206f85a616e936a6b8983e28c882a612896a02d8932887837e60b949e1dc830e4ff40b745e917e33c83d63b280ea129812206f85a620a984a25a855e16e936a6b8983e34a8bae04f982e02d9e2688687421dca01e3c3482b33c84d23b88d2a2f3a2d22f686028cd41bf0f580ea33c8eca5f9866a45f917a06f984a31884d22f88ee278c8d2a32e8bda78a41bf0f580ea1298cf23b297e619a980228681be52788270c387ff0d99f825cb41bf0f580ea129812245f917a0c787fe4da83fa5ee8cde175813604c82ea06f805607e82911ffc3d660080ea129839633c8eca5f9866a1ac87df1c8a12e3a947d33c68e0a82243d75a298020f58c867dd932e31386ae52795ae68ba0b280b984a2698dfa0b4982e1eacb4206543d75a28cf245f917a0f58d2a6d98bc62f395ae60fa1b2287a262048a18e5f29f664da8baa82384522d585d604fa2022be43d7600968a32797e61b7985645f917a3b895ae134984a0f5949e19d8515134cc6227f43d756ba1126128a1a5a28c9e5f9831260086de25589320e6855e13483d637e9b6a03a866a7e287060af9d466959c411e0da32612433b00f80520cea1d51d4c2c25c9469b1c89b6279845f31d08dd9179c122504409b2838099161c0b621e9359145c38a25ba309143c30e89344ef007a095134c1c607681ea4da983e11ecbd6885885627ea27d0cbc47e2c68c9a6d0401f11fa19211e8a9a007832d0e9c04a01483a660344c304182d23f244a735295ad108de5a1c8432304895b10b7ca1a85b423f08f855d0aeca1e5f242b77e09f6d0acc38a7ef42a7049a0f277a428b56596724d4838a824889108fca26297885e4c48e8233385ba59f823e5a0427f1c89f4a3f0424f16e823f07881ef1dc977106dc0fe5c985ba078823d05ec5ba05ac1e25dc410f2199ac102fcc4a82b40b7218886660b40ab2838a51026e2d6789408f16e8bbe83140772678df501ad156454855e35197d245d8c8630e8bae2f58f22))) (q (q (ReplayFast.packedGroup 5 0x895894b6ba825e70248fb01a80b618d8a267f498321cf87427c0984d158c0b601aa05602d863601a812661394a225b8a267f79f36296936e610983203f8a161d085610e7c4020e7463701a9aee81588fa18d986601a8296225885e267894a0488ecd252c06a267823e3a38b623088cda32397da5f7a0925f889827d348fb01a8296225885e289899e08f894a524904e4129496504819e02691725268c221d08966059463701a80ea6bb823e199830e18d8ffe3fe92e64d79fe6026930118dc06a03a86666bba0560a58c4e01a823e1498e8e2ff815a055a2ee03e9b3d02dc63602d806a267823e59f90ee43a82962899172026885e22b889630896864c49682285874225987e61dc88e20598f1e3caa0627aca24a086a2a902dc0b601a899e23e8ffe3fe8a264cf48fb23e8069252d2b623ec8ae0a540b701a823e02d48a70e297c6808423f2679fd22288b5e7d08a2231440b701a80b65688a1e08f88965f2982508fc29601a40b701a8a4e21f80b6229838a067823e03a48a701a95a6215c8960a540b779c8f1a38280ea07780b601a8a4e1b589d62ef855d18dc28a01a985e5a386366138a2277a9fd222b889660c936e6109e720778f1a38295b203a838a1b583cd20fc9827ed46370a2985e01a86364db80ea1b58a263a0983256c8a1a15e94a22688a5e21788960678742610a2522d48eed18dc28a617806a22b8a6e56c94a203a857b28682d28d045171b38515159c7023034563376819e56c44a70c29fe50f4c3d2159857a78443d3712856270d428b05a80e906ddde27118582781416b01a8a2634780b6215816a3a08cce56895a60a292e606da05655381de79c8f1a382a08a56641b72898cce5698e8256892e621c8a4e504868203f83d23b99596157830e06d43d350492e6102954e8ab81de1ab9e750a2cd1e02d885605a806a3a095a225f8a2633395a62939aee8b682a683d954e50495aa24c830a6d09f722eb86ae15781ea0f4883e32aa21908fc892157416b34780b6215806a2898a4e3a08cce08f9aee8158ee6157828a16e84a652594921dc887205a44a734780b6215806a08f9aee8158ee60a28a4e1578a263338e821a084a618d80fe229983a0b48c1d229c06a293855e1c6c872093463716e98265f6982a07891623758dae80d44a734780b6215868201a823e6bba0563b9828a293855e2898cce3a08cf228f812677a898a23e885e129916e45a982683a81e206783e26dd44a716e80fe09397de) (ReplayFast.packedGroup 3 0x25f806a22b9dea6148a1a0b4a0ce3cb8d8203a87f26bb969104bc0b60a2812e2a080b6158828a01a9372161ca268b6412f18d80b625f828a01a812e0af88a626888fa56d8a1e0679d863768eee038a0620de9e7216148a702d828a2a0412f02d828a229812e2828a8315894a5282c06a04980b60a283fe03a8d425a4412f21c86361dc80b625f828a23e95b6614812e0678cba05948a721c828a23e88a656d48fb15880b518dc06a1cf9f0202d828a1d09852158cd4203a40b702d863601a85620ff94a2100936e2899fd260c80fe26095b20678a1e21f81ba23e8dda6108896)) (q (ReplayFast.packedGroup 2 0x35095b601a80b60a280ea04b8d42611a25661486361a08a4e1fc93722269692145855d1fcc2d203f8c1d18dc12e02d828a01a8a262a080b60a2806a2688a5e03a8d42891412f1dc80b625f806a293863604b87f221c80fe1ec8eda818855e0788f8d1fcc28a23e937256d812e18d80b6) (ReplayFast.packedGroup 1 0x157c38a224451723aa0ce2b3a29108dcc8e08d428b3239b4d08dc99e6d3412f21a823502dc0b6158806a04b828a3a0983504bc0b60a280ea))))) (ReplayFast.packedGroup 0 0x111c31e1114563310a18d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,22859012653),(2,5522754073161387531),(4,8776879538801800),(5,17003967495320),(6,7316170302288301060),(7,3429150839850746015),(13,28494080647),(26,114732),(27,11703823653389),(29,33479277720),(35,4473852830431761),(38,33476150434),(42,47270113360),(43,17139119762056),(45,44),(47,10915890115400217),(50,3500503231390880388),(53,7825802244214951),(54,30922330279),(57,141381939357200257403511378953),(58,32812),(59,1515747497146862084),(61,7448935515048132113),(67,24202295654937),(70,9293627408785417),(71,4088546358238793),(72,44062749),(73,59091616),(74,3500503712831706249),(75,5433007022600),(76,22724817541),(79,28506935953),(85,13766483845257),(86,44062760),(89,2092772303757412364),(90,66880044),(92,20841568900),(93,87693),(94,1443936265253435921),(95,87695),(96,4602342260758623375),(98,104107),(101,45656347156),(109,4185333223974268975),(110,73869),(111,2995146326817305),(112,46482061),(123,1443936469125440014),(124,276136600307031751799606276),(125,27835835019),(130,27690344591),(131,5174290599591316502),(141,33479290537),(143,65389257),(147,1443936471411866129),(151,28506688137),(153,17279518606498),(159,1750392833345876016),(162,33476931241),(163,5913549028156804164),(165,65389264),(167,14642206966562318),(169,30254906520),(172,1587452352362983956),(173,10033602097852948),(174,10611341841),(176,19318913396784),(179,11757088458445326),(183,5849485163033),(187,65383081),(188,1443935918967503377),(198,33462235795),(200,10033596720490504),(202,3501489495608205956),(203,34273317031),(205,19257708261896),(206,4439367833563511960),(208,27836125838),(210,11759152459977801),(213,19248976242696),(215,9859951067148820),(217,19527755381273),(219,21515020424),(220,16661983364258),(223,65392344),(224,13479879285156878),(231,33479278225),(233,17209723291294),(234,38125447180),(235,19670831480345),(238,19522378806292),(239,32125832847),(241,1016014860589587770385),(242,3417148868537364),(243,19662099985422),(244,4186037186293948975),(245,1750392764221898266),(249,11016497343630),(250,27029230225),(251,13078217176206),(252,13078217174158),(253,13078081645710),(264,1173121188927124494),(265,10915271776421398),(271,20072003291652),(272,3912690523461669),(273,8772543758283409),(274,20079519484420),(275,7472843819360832),(277,30645766788),(281,10347922430381574),(282,10351222040580135),(283,1108699751950153960966),(284,10351222039006726),(285,2004972976303206110340),(286,34279858830),(287,30917873831),(288,30914203270),(289,15829951401606),(290,30917873286),(297,2995695673686553),(299,19662099985433),(300,17479216169535),(304,1876493623980472857),(306,1659296984070367240),(308,66967765),(315,460252834603916545819958825),(318,31184736931),(320,13836281531528),(323,9857678891561489),(324,19593791303728),(325,215649430980113407581558491593241),(326,87690),(327,119979),(328,61429386),(329,65399016),(330,4829585862192536068),(343,1443442098928099852),(344,124599),(345,34288004767),(346,11407790176242197),(349,207685),(350,4474265143097881),(353,59060881),(355,10351841726713381),(359,1015689508846934176782),(360,812829860432145820680),(371,204661),(372,5911824443227778568),(377,7982875949593),(378,21035958691346),(379,21043474884114),(380,1660426739394025480),(381,66968766),(382,33618519735),(383,32528492178),(388,1533796807164049945),(400,4602306456296448162),(419,8986266843046050),(422,1173121189871107613),(423,21586252686378),(424,32935873173),(445,1534043646044942865),(446,12524007226911),(454,2784590653307409),(459,14327059314675206),(466,141381939357327592465747153926),(468,674479279879324183569),(469,60140233),(470,30657319109),(471,28506688132),(472,30654171780),(473,16040144767620),(474,19661701529105),(475,30256763537),(480,4087237056412185),(482,16386294096526),(483,2272956331818542517910),(485,38401764895),(486,19661701529102),(490,55991112212),(495,31327619716),(497,31328406153),(498,7614145052117161),(500,23029764341262),(502,13449173369910831),(503,849723348579565974545),(509,32132142730),(511,2994733600485910),(512,8777703224578117),(516,3283766948358286364),(518,22829382797324),(520,15490523155093),(521,2994733607303705),(522,3176379217596145193),(523,30254925972),(524,11757088458443790),(525,11759150178276366),(526,10105486972067342),(527,9856644067895313),(528,2301077301710274004130),(529,31595798214),(530,16383207118022),(531,14321487285390),(532,16383071560334),(533,65389263),(534,16383071587470),(546,15489718126728),(548,1443442098927313420),(566,4474156104209),(568,11970670340647492),(569,1660426737913969177),(570,11970669802961433),(571,6677218756628),(572,1750392832129249814),(573,15147331848340),(575,16796599290004),(576,16797136160916),(577,4902736169602916878),(578,10913279717174822),(580,2200999013395213329),(584,7642263195390348310),(586,114241),(589,4187445390391724166),(593,44912805),(594,1959108913209084483592),(596,4403444368040278540),(621,20081801185801),(623,1206513731101948720733727),(624,5851766864401),(625,47270111817),(629,5156593958729039374),(630,7786519121491432474),(631,17553176739999),(633,66962127),(639,34289604821),(656,14595551210129),(660,24202299093072),(661,30253879969),(662,30256763552),(663,30256771280),(664,8949346196026908),(665,22967094648390),(666,30256767136),(667,30253593233),(670,8811378329066116),(696,8601302889474189),(697,31865278661),(698,72209),(699,17556937978518),(712,8142874722520726),(714,19592573626376),(720,213845),(722,8530729728574626),(724,14536653850295825),(726,17143950561924),(730,170781),(732,32808217236),(736,8812409392309419),(738,1173121396163755545),(739,8812546831262891),(740,128683),(741,9579994502144524),(744,25683378831),(754,16177048687817),(760,17555327115938),(769,7009925527627107332),(772,16248987803793),(773,150076495907169898982802989576),(777,11687544480609804),(781,3826100923738925065),(782,17556951106722),(783,8988883288425634),(785,2784384088026129),(790,33614573781),(805,1206513730503195102030862),(808,4584398230452530326),(811,59093200),(812,3885222683124822471190),(813,7047339143139972),(818,8777846450663621),(820,33484812437),(823,11016496292491),(831,8989157356036770),(832,8989294401258658),(834,31320526479),(837,12117486936109),(841,13449173917031486),(842,34291182830),(843,34291182782),(844,34291178686),(845,14538715573272081),(846,8989220301000335),(852,14868009003144),(853,31319215759),(855,121515),(856,7154040715702963204),(859,7298155903778819076),(861,8741145934869076),(862,12673603213488680),(864,221977),(867,207625),(869,207629),(875,217873),(876,164625),(877,221969),(878,7588219999861902358),(880,204565),(881,25579378755641),(884,24266715721776),(886,1660426326270547976),(888,10034980117845004),(891,219933),(892,221981),(893,30255692952),(897,215881),(898,221983),(900,201509),(901,51728549),(905,199463),(913,21043877537298),(914,213805),(915,217901),(916,221997),(917,211759),(918,17482416422431),(920,17555458441375),(921,21110311635460),(923,21998971149865),(927,219981),(928,115401),(930,204601),(931,65398953),(932,211771),(933,213819),(935,7444245549811274778),(941,34290913505),(942,7927568107846684),(943,24754742676520),(945,15240887951174664),(946,34291150495),(948,7786378383466204182),(949,34291178679),(951,161567),(952,17556680574114),(953,66940575),(956,213837),(958,217933),(959,5588619561984085017),(961,31319215781),(964,17144231342281),(965,65383060),(968,33484826825),(969,3102075712715289),(972,24202297250321),(974,9857681042977288),(976,208745),(978,24202299085329),(979,3418935305709585),(983,7572182572617),(984,17548070436506),(985,1588262417285523468),(987,8952248126176799),(988,7982875423769),(989,4474266358397465),(993,3241227008094740),(994,1750639125022396953),(995,22963063393294),(996,34291162769),(997,34280152771),(998,15971963998916),(1000,17143959761079),(1001,199475),(1003,6362747906614921224),(1004,31328407749),(1005,30654171797),(1007,14864923570824),(1008,47270111824),(1009,211839),(1012,33193800328),(1013,65399961),(1015,47270113297),(1030,14587878474256),(1031,5660817893910927901),(1065,3824198903642761244),(1066,14680279575991322),(1073,3898583485611839620),(1074,8739563109429905),(1099,7612422760247953),(1100,34291184366),(1110,12528167976494),(1111,66974433),(1112,9859950664497689),(1113,13835337804948),(1116,8777705787065506),(1117,66974446),(1122,4602273061315110050),(1123,17135753573000),(1124,13424742661691),(1135,17133067337782),(1146,8953967872900150),(1216,28491950096),(1223,17072539071528),(1227,66974361),(1231,17140734330018),(1235,3176526772429676589),(1241,1108916030425909963273),(1253,14181894275727),(1259,8989157359977634),(1265,30253596313),(1277,66972843),(1278,59064473),(1279,558107830212641235939862),(1302,31998186126),(1312,1626381703966952278029),(1314,2995696884267545),(1371,127720),(1380,24469078591),(1383,33468270233),(1431,33479305876),(1435,8986886527348377),(1438,6505522369361611780),(1445,7048441743351945),(1452,8738247345995295),(1481,9856648229432337),(1482,32122162831),(1483,9857472864203286),(1484,34284613792),(1485,33481125529),(1486,55939732),(1487,16452047937679),(1489,19662508932634),(1505,8739896604500495),(1516,10067203499766801),(1517,7611458537466001),(1518,11635106588817),(1519,1750639672897060369),(1522,6332803201553),(1525,19735533105232),(1531,24202299088921),(1533,2995145783654937),(1534,10351428197436934),(1535,8600684415003336),(1538,10071464107324433),(1540,8774262013637265),(1541,4602484650471949474),(1542,33479275153),(1561,65389269),(1582,8988468927568942),(1672,127689),(1674,17488091840570),(1680,61164169),(1681,2183160955517819421),(1686,8953903061182528),(1694,17488091907648),(1695,31865277069),(1696,122539),(1710,4583130072620763672),(1711,31316855437),(1712,24202295917081),(1714,34284585113),(1715,5279627789579062276),(1716,8951425934359621),(1720,66952849),(1723,59063953),(1724,3811454284592108838426),(1726,66974421),(1728,64083676),(1740,32810025081),(1741,30254932128),(1742,147229),(1744,66972910),(1745,3241436388276756),(1749,6696042070572087),(1752,164639),(1753,66972879),(1754,213789),(1755,28506688141),(1820,7009610039469812233),(1823,32811104459),(1824,10071468409634321),(1827,16864778488452),(1829,127657),(1830,7444245549811277338),(1877,13041439252),(1889,22825487317521),(1896,32806906533),(1908,31862131332),(1909,4261783722024991),(1911,3752841000827772457),(1914,59091664),(1929,44857597513),(1931,8315613968881189),(1936,10947106513543),(1938,28325467697232),(1939,6909205057666104),(1940,11687887272681996),(1941,32939020485),(1943,27028968089),(1944,19662508932637),(1945,2784590656454161),(1946,6003093669052716058),(1948,22962927582737),(1950,30253355662),(1951,19662099986966),(1952,11687544483514380),(1953,181021),(1954,19670830431773),(1955,1206513730503194565161998),(1956,174877),(1957,159513),(1958,19662509981209),(1959,13837221052569),(1960,13833189533832),(1961,4602378543027544226),(1962,14594720696896),(1963,11757019067589134),(1964,217929),(1965,4258094769580038669),(1966,65389239),(1967,6415121025106489),(1968,34291154091),(1969,211743),(1970,59091477),(1972,8777776389260450),(1973,33474843331),(1974,33484295896),(1978,3418939333027857),(1979,55675557),(1980,17135753573012),(1981,28506688165),(1982,8989158574228642),(1983,52529829),(1984,59091652),(1985,1750392832935080982),(1986,23445697213460),(1987,65398935),(1989,4087445892379668),(1990,161565),(1991,174873),(1993,215893),(1994,65399015),(1995,850136516596331980808),(1996,15971963998856),(1998,8177645703238280),(1999,65389216),(2000,65400009),(2001,65376951),(2004,30255693465),(2005,8738252460667415),(2006,61429381),(2007,458919543002286356446746),(2008,17132664728724),(2009,8988677133927586),(2010,217935),(2011,9857680237408788),(2012,66972862),(2013,66974398),(2014,8949356814462480),(2015,34290105499),(2016,146201),(2017,19322528609300),(2018,19528694905364),(2019,220001),(2020,16797136956100),(2021,19662509993503),(2023,14252096437905),(2024,3806589404076573),(2025,21239725623),(2026,15420046226005),(2027,215833),(2028,15421656855129),(2030,8736602387934743),(2031,1587452352362197524),(2032,33484288183),(2033,1755508912484799240746),(2034,5660997938939976221),(2035,222017),(2036,59095241),(2037,33616415452),(2038,65653468),(2040,66944183),(2041,2995695673160214),(2042,9859949053882897),(2043,59093152),(2044,19662099986969),(2045,8988401584932002),(2046,5930895336989559830),(2047,7444104811786046486),(2048,7444104398663094806),(2049,30256742041),(2050,211767),(2051,11970670340647497),(2053,59064465),(2054,13834129845393),(2056,19520230533137),(2057,19314072102929),(2059,19662107328025),(2060,11548799724179985),(2061,9575584496886286),(2062,3418319381340686),(2063,1019495166987684194375470102),(2064,30648126089),(2065,38150093332),(2066,14595412521561),(2067,5639688814864401),(2068,8989155074335906),(2069,59063961),(2070,9856648229431313),(2071,22967090191886),(2072,211791),(2073,290638987776135951605304324),(2076,146193),(2077,2818052199555592),(2079,3885168639929296392726),(2080,11757294752402446),(2081,17557085608657),(2083,65653461),(2087,55976405004),(2088,9857679023157780),(2089,37722793996),(2090,66944171),(2093,33065617046),(2094,65384631),(2095,33484826777),(2096,8735636004035085),(2097,3875716223220241),(2099,6128138514196347417),(2100,37778445),(2101,12425587352411148),(2102,2309849960702902084746),(2103,9575653216363016),(2104,7895482429121052),(2105,164637),(2106,17552105897122),(2107,17554119163042),(2109,15491466869912),(2110,42803341),(2112,11969020535539732),(2113,171849),(2114,17557075345041),(2115,83597),(2116,109209),(2118,4185189388996337193),(2120,31058927306),(2121,24270330934284),(2122,65383108),(2124,22965345096206),(2127,55323175504),(2128,785159744528819698201),(2129,10351222039006729),(2130,16930540702879),(2131,4584398359281828376),(2132,32122162822),(2133,8947705116130871),(2134,11263474170617389),(2135,38125450257),(2136,17140997254809),(2137,7982883289625),(2141,7472843820673088),(2143,4757210232670917124),(2145,31316856454),(2146,30914203273),(2149,7257884856958479),(2150,17488091840558),(2151,30254860821),(2152,7472852002701342),(2153,65367705),(2154,17488091840540),(2155,3418735993173004),(2156,16867739141282),(2157,31320527015),(2158,2995146320525849),(2159,34156414561),(2160,34279884433),(2161,27028959889),(2162,17138849727057),(2163,17552508808857),(2164,8315629272586789),(2165,16934844335766),(2167,17070935552585),(2168,32808217284),(2169,34273575071),(2170,5992634760847917),(2171,21244223109),(2172,5660817893910927898),(2173,17061789063693),(2174,4583130069123508305),(2175,19661701529113),(2176,14595424346281),(2177,55980603930),(2178,10877042236041),(2180,15406064762399),(2183,33204556433),(2184,7893819194637855),(2185,8952236575325727),(2186,15415736566321),(2187,14680279575993882),(2188,4582774239667982400),(2189,14820604479842884),(2190,1117615574777223197204),(2191,5984022362437198348),(2192,9575172176877576),(2196,11687544346386956),(2197,59091663),(2198,11697510418519052),(2199,13837221048980),(2201,34290101406),(2202,4041640382981767737),(2203,8952244241743956),(2204,47270081041),(2206,23380892887625),(2208,9998689912501265),(2210,8953760110427286),(2211,38129646106),(2213,1588262760882907153),(2214,22071307678732),(2215,16929592469031),(2216,256774878974526060287759366),(2217,14588969297037),(2218,11546531981461512),(2220,59091604),(2221,19662508932622),(2223,4257601499295926797),(2224,4041639283470139961),(2225,13756935733294),(2226,34291150447),(2230,30256738961),(2231,3418942017909777),(2232,1419404972627453991196676),(2234,14863981684745),(2235,22565642769),(2236,3283976877079294518),(2237,10533429346320),(2238,4902735617156455436),(2239,6407962236575263),(2240,65383095),(2241,10464699625485),(2243,8952250554683408),(2244,14539542489505306),(2245,19598094147609),(2246,5588936221332884502),(2248,66974415),(2249,30251761297),(2250,9293627406424585),(2251,19661703626254),(2254,23666706056),(2255,16386830994574),(2257,17274131786894),(2258,10280716258265604),(2259,20080190573060),(2263,1108916346948230064644),(2265,1015996246272198065690),(2266,17556945863842)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27618,get4 s27618 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27618 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a43c748a82d27aa88ed0d6cac27669d8e14c9bbd0bdc06a04782f655b90b60f79232403887600b804a00f81b20678b622d7913e488814e22c81026ba433b5f59e7d0bdc11e0f7806a0ce92321cca12a48a88ba42d83960d6a0628c482f6789435b48c886e84f92290cee1c6488411f01a83de047833a606900d0cec33a30b90f90ceca3e85891c228c87320f0839a077a32e382a12a28990b60e9922a33888ba28687e6276411f01a83de04790fa2c6922a41b90b60b4805200b82fe012839e40381b221a819e0dd9b826df8a56488411f01a83de0a5885e41b811e22b900d047c73284a922a285830a1f9839a04783c60bdcce23398bae44c9245047c30a244406b01a811e267833a0bda0ba41642f70ce811e28f82f62bb83de1cc802e014804a00fa16284a981a20491d227090010cec3de01a82f62bb811e0ce8a3e0e697460d68ce228983a50d6d81a15e87e60e68a3237e8e0242a8c727da8c3279c8a1e0d693010cec62a2678a3e0e68a321cc833a84a8c86421909a1e58ce688b8df90d6c73220b8a220afa2da6d18ff1047c2f62bb835a01a83de423811e33692a1047cc4233987e60e68a3228590aa37e974672091da4098c8e5cda1c682f8b264948c2204742f70d6806a0f78cce0438c2e4a88ce60bd83fa43490260e58a321f98a1e8578dde3a788ba31042f70438c2e4a88ce60c78a3243483961f98a1e0bd9f6249f82be22e8e9e37783ba02d4cf70858a321f98a1e857819e06c8dde68d8e9d333d08e0e7857a2c690363fa90764218396857874237a8efa76144470fe844530bc3fe7cf4aef0d6806a0f7911240f873215e981a4408ff64288a1e06783960ed8dea3be9d861d0a12a442435b0d68c2e2bb89ae23287363518cce44a4aef0d68c2e1ae839a351a1ca2bb8cda3144aef7c183020c48aee47a4cdb1cd88ca26b8ccf59b8cab321a26530bc06a0d6903e0f78732872a12a351908642689623218cf226f90550d6cd460d68c52439a1ca0e58fc23d5890f6da88ff8a380b50d6c06a0f78732043903684aa1ca3b991760e590864168bae4158fc23d48f563daa0626da9fce8578e6e7898fea41183ea41d410f0c78aed01ac3de0438caa292806a0c0890e0c38c2e0d691da2dd88fe269927e3c99251265c742239435b04383de32a806a0c38c2e0c08d460d683666da8f568728fc10d6ca4a3148c8687589923b991d101ac35a30c835a0f7810e32a8c420e583de0438caa8729ac226580690d6c3de0438caa25b8cce18a8b762698c2e0e58f720d982d228687fe3088de66da88e619e9fae3d585260d68b6245191421e88fc130bd0d23518c2e4394ccf0f7810e32a8cce4348d464398c8645da1ca2eb8fc23d4a0623138f2278990b9333c3963dc87fe308866619e8e8e44d4cab2c6899e2dd839e15e8b7a31d8ca349381be4714c77328830e1998c75328d1d20dd900131dc3961ff93028579f825c94b7b00b8052012803e20490a63fc90ba0c3866625b972603f87423759eb28aa457b2289ed5043c57a0438b7a28f8a260e98cf2314a1ba4394b7b2de8c4286e90d12dede9a7b18f522de8c328729ac12dec39a1ae8b7902ac86602a410f0f7857a1cc912a33ca12a291910a42883a60d98a266da91123d5810d15ec33e351857a01d911115ec33e01d8d46434857a3104c7328c873284a87e642a924d315c8aa7b54c531cca12a4a24c431cca12a49f4c331cc802e014804a00fa12a4294c2f00b8052012803e2048c1f1c09f75303c1066d44b2b19987fd2c6c732315a1e123fc992323a1d5129c99231588fd0f7d0c24898c0e41f87320f7926a3528a1249ca12a87292665fb82d23d59b6a7e291f90f7d226303907e1ce88ca28f8b1a2898e824928c1e49c8682350927633c8a060e183de22b901603f8b2a80843df28f873a28988ca33c8a06303907e32b8a6a77a89324999f7212983de4414c1f3a0924a2898c0e41f873200b804a00f899e7cfa12a83d840249981b2405814a067874203f9ae5303d2261cc802e0128c0e49a8a3e307927630b91061b58c3210190c24058d4249c8e82858a12a49281b2499819e1d0870e7004c3330393fa49a4c2f3079276303926a28f89a20c7a1d630b91ca3239272350922530bcc1e303926a0ff89a20c78a3e18a9f3e3284c1f303926a2688c1e0ff9731307cc0e49a8a3e2f0ca262f04c0f4898c0e49c8d464cb9275303cd4a4894bc333c83a52e1c7327c04b7b0c2a1ca7c14b773238b3f29283328754b1b1cc82be0b4882e4994af728a88f52b0cac2151853a77c4ac36f8852e6f54ab36ee9bd214f9bf52abe0d62944a8766286b66344a8328a9b027e487322aa4a0b28489762198a52265e2063d5497f09e81b923ec8fa32e8cbe78a9da61519bf123ec8fa25f8cc676b85466ff497f76d854670448fb7918cc678c424b09281b9229e072837489b1dc87421f9a2aa84188311fccefa20546371dc9ffa8aa43770e589821d0819e0b48f650bdc9960bd8375) (ReplayFast.packedGroup 6 0x1a083961cca1d62cf830244487fe1aea23a49f82be2bd417b3a08d424a8416b3a090d1053c8ca1cd89aa59b8d423528e824a841470fe831e806406b03980f601a83de053929a4378396051928205a902e21d8173067a1ad05ac73287183ea425914a86e867a44887fe0c383c6478414f3a080e5051c98e047caa22a98a9a2a4814d039c0f601a83de0478146039817a437816a28f8a2633c81720e98eca40d8b862de417b05e90de05acd4243940e7039817a22b8a6e77aa1de05a81b6350909906dcd423c9928905eca3e6bb8bc105aca1e87790962659281039c0e6218877228f8a2633c81720e98ee62e18c763fa817a41540e706d80e605a8a1e0e5873285797ca37a8efa3509d8644a9ad220b898a0af82b27d490990acc68203f84c9039c02e01281b20e5877228c87321c9803e3f9902e4aa87e62188a1e067a15e5f28ce6377912233da0623a79af20ff883222f88c26939a4a2ed8bb205290960738ac60399a1906dcb9a0e580b61f98862287a28e0698de105acd4240c414704780f601a83de49781463509261051d0ba05190120e587e621a8a1e857819e5f28dea4408efa2078b9a815907642e8ee61348ca1051c8ae29b9dea41d924e86e9aee440412f1ada1f1047c0f601a83de2a7804a2a6803e047812e0518d4a35092524a88ee64348522469848a1dc8d4a05a902621c817905ac3963528d424a885d606d8f0a6daa28e05a41b721887e61dc9e261d28831051ca9e0128a9a00f929a49783c625c886e43791ae148848a0e58a122948f523d5a0626da83b6067a132789902e162859215f85d676e412f03d806a0f781460f780f6352925244487721f9886204b81ea469414f3188a8104bd1120f787d220c411f04780f601a83de04b81474a69122497839a21b87e62839f5e46b412f047806a2a48a9a2db80f635292524518b2e19f8a9e0128a9a00f8522469848208481b5047c06a2a48a9a2db80f60f78a9e012803e0478d4a350925245192a23b98b2e14891a612091da1179dc61428169047d29a452925e0f1897221b91e246b91921988a0e16d8dd229440f701a83de1cc802e2a68a9200f923e03d913e0ac900e04b8146488814e2db8b2e040a0326d78eea3818d823d682f648c811e3d242f71cc9eaa049882e0ff82be41b86860d5414704b82b203d806a403913e48f83de0128a9a00f814648c83c64708486467820619c81e21179c29051c73200b873600f899a22893c605187cd04bd0fa0e682b2403806a48f83de04b923225da2dd04bc0f644f82b240383de42d812e0408e8248842b303d913e01a923e00b8a9a2a4803e0ac9232161906e1a18e824888b6e0548b2e30342b301aa1be01a80f60f7923e0ac90fa0bd92221dc897633c80aa3d49ec68188796299a2ca47042f70ac913e48f90ca22a906e0bd86862199d4d0acd13e48f8a9a00f82b248890ca22a906e1a18ee64708486467886677742b32a48a9a1e48b6e44f923e2cb803e3b991c2121a11a46740f701a923e0f7873203d900e0ac906e161923225d83ea488886e86f8a0e7928cf21cc83ea4888772175a062299a1322eb8ed62a7804a2a6803e4678522122874b164857e1629db9129c1ea1e642b303d900e1cc83ea488806a0f782b2129874a46747cb22b84026cd474b47086da48f86760c38c6e1dc90b61f988626bb92326b08f52802a0621918a661648831129daee48c83c73b9a1bd0acc0f6403806a0f790fa1cc83ea488877248f898628c83c647082b248ca1be21b8c9e33c89be46742b30c2898622b9dea42d922a22e82d2467a1fe1b98dfe32c82b10f1d0fa0c2839a1dc89860cf8a321cc8c6e19d86de1e59fbe0f18dfe0af82f636e923222e882e48a43c719d8c6e0c287722618a321e58dfe69d8db90bdca4e10341732918a2633ca0560e940f701a83de03d924669e90b60e58ce605c92221dc90b60858fe228c87321c9802e01281b21f9886a0678a1e0bd882e0afa022377a0626bc8e9e20c8bb62ec88be2309a4a07381d61d187490bdca1e1f98a3248a9eaa22e9e6a76141731cc87360bd40f703d817248c42f726688a21f241733a09222291873a33c88ca2898a0608583de00b804a00f90b60e98172067a05641b814a467820603f81e26b540f701a923e0f7887625d811e03d9e5e4888a523d4a06246781e284c40f704783de21d87321cd906e5fb80f63d480e203fa0624888b661f589321f98cf234a919e2eb81e220d411f28490b503dd06e0f7887601a923e5fb8f523d69fae0cd91c232782160f7804a00f80f643e82061c08eca0cca34501ac11e01a923212983c60bd806a0f7887645d8bae41ba2723d4a06281781e246748b30e58a126b0819a84944a70f783c622c887601a811e0bd84a63398a321cc87e6283906e5fb8f5684a922a42a839642d48b301a811e48c44a742692a221d90e60e59ac23d59b6a80887320af82d212992890f1c2f6047806a1cc923241b900e42da1ca315a12a0f19221204cf52)) (q (ReplayFast.packedGroup 6 0x4640030008492231805a3878d8e0028ad62b28ad22af9aa26ab9ab66aa9a7e1f19a3e687807202e8116044810a1e4834e1a89a5d002c00a18c9a96233862a17a400b0029a3e016807a6a880823878d8e3838fa63898002124845a10e822a0219a1e02ea1461198b0a6ac82520329a51094da1e6a8825223a85a613d825e09b973d097da1e6a8893a2499aa61f387a208c9339094c21609481121e89aa5021c25e6a482e211a846629f800e03085ee6949a9610d80850b8c572694868609bc3e269c425f09b84f2176422b6aa8b025fea1460309a1e6948086091a0f9032c57223a400b032841a12480020168e1e3838e263e98e1a370807a6a8808269c80e21ca857668588ce22d88d20229a5e002860a17f9ab618a88de086819e20282e60b883460d4800e11c97fa2c48b0e2489eb21ed8569002c45a24f89421969a9600282aa35b80c22e89a51086c8c6237880a4c082866a9408b23188d20228369032c05a38685ce0009a1e02e81161259a5e18786066ad9a963068dc501ece1e363807a68f822a23180ca0869a1e1f0825d086c072000849223188d202e8116125810a697833e0bf4117086811508ac00212480920299a1e69780ba0d384961d281170899a5269c88766a440cb01e9a3e01c84926a980ca02480a66879a5e02e822a12540cb6a99a3e3888f423878d8e23180ca6aa8b022cd87921d740cb23187c61d99a1e1e480ba207407b3888f423878d8e12488c6027807a6aa87c61d99a1e1e4806602e81160f3833e13f9a5d01ec8c60278b022cd8b321e48cc27239ab5016c07a0164003000807b2b28ad26ab8d0e6ad40030008e2a384805b8d2805a019807a6879a5e2089a71000da9e18e849223180ca3e98e0e00097fa11c9aaa29ca34a02080666a887c6687400312488c600080ba8d2a34e6878ad66aa87c66a840cb0329a9e1639ab218e849229f8b026aa865e6a585ee003846615b88eb2fa9a91197c93e250845a19788ce17ac8d217f40cb6a7863a24f8942116865e12488ce234846a11c800e03285fe6a540cb6a7863a24f8942116865e27c85ea1ba86b634b9905021c08623288d205b80c9208c8c6234836b0da82fd14cce223d08d7913fc8c6234a2a5125c496019834e6b3a349080c202151854e14c9d91080c2026f0852e6f6420314d854a6ec404b20884fd00fc03e012820121dc3e2098939621d889610448c3259a00d22fc9aa0509f3921dc3e2098882d20dcd42678482f01a8411209c7063b58711207c22a04443c713683c5204e1ea4d347ef1d69e5633247d31fb91ae1f491a6352919d1fbd19e00ba32246d87d235191a51f4c7d2215802d1f4c02e27991b646b8d42467479b56491591d2c05e85f435f261835d03bc08203b472725ba0cd1becc9e4fd4687091a20919cc96e23a46231fb8bc915acace15a458b3e5802d15fe1c200b457b28c9af1132ca4e83844871b586f90fbdb3a85743df2a584890ceca120ce43cf0d381150f1c0ce8544387152854e6e143032a39f59081c17e0fb83a214641b747391d23518d4a64d993230e91763218bae2f58f2264788663d7990d06cc94e00440f707a86ce0f3406b2898a6a32b89a2102405324c9b4100bc0520f0802e01a91f203d920e28f8d422f0921d014c06a47c81b201a80f6483802e01481b642b905e292873a2328a262e18cf23b2920228191ba28682d20e19f8645841b7350921d06cc05203d806a48389a20ff973201a921e00b8d4247c414b31b830e7ff41277e4862223d40f700b806a35291f1014c06a43d402f00b806a43d805201a91f1014c0f60f19eba01a805246e410f0e283cd014c06a465803e2a6848a012802e08486c60f78aa201481ea17f870670f9c2e18c9c4100bc1b603d83de0c08126052902600b908e04392a2434808e469402f06d830205280f60cf8416434833e409802e014804a31088d60b482fe06ca04d052c1260c080f601a802e014899e2dd84860ff8b1a0bf84ca417899e2dd806a0f7802e012803e15e81b22de9202052820646582d20789b71132cb1a400901a3fa8ff2199830e15e9fe640444877cf80f5052c19e42b41270c080f60f1873200b804a00f857a06c900e48890b606781260ff906e2c6814a03f9eaa6b94127403819e1cc81267aa9b9d0f1c1b601a920d0c0c1b603d806a0e7920d06dc0f606d830201a83de48783c631591f50f1c8663d78bae45d43030f780f606d806a31591f60ac8bbe46542f704e9ea10acc972789a06220441b703d81b601a83de0ac917647c91962eb90ae16ea0c50acc06a4878d4647c41b701a900505ac2be8ba414f0b49f6d047c8ae77a40f701a9215039c45e16a9db901ac06a03980f6352816a053811e3a08396476908e19a86b2797a1c64519026172817b1c88ea66daa15d047c17a06d811e3a0927d06dc6821ff830e3a091d905ec9aa266898e352816a476a2c2423882649f414f0538d4a05a8e8205e8c9e291908e06d898e49fa1ba3b9911106dc986) (ReplayFast.packedGroup 6 0x6bc22606b42730019d0d09bc00673e9d0e32f8d0e744426b09a838672f85466ea426b729a2be6e4425f07f8851046c2020464187146817e06183e5095d98e14298d5094ca2a240422f1bb82dd046c11a08b8552520422f6ed853e6f341af08b9d99010e1d2762853676a4027010802606b424b8a382337a180a908bde3a14f9df108ac54e76a42270899db214b9e15089c5367f1422378b9ded086dc8a721854a71e40530149fed070c30a25e833906ace625ca83f1063c3ee7a2416f212884e2eb81c60e08d25058c2d2809972d057cc3a02c415b2d988bd046c2027679dfa14e9be5045c19e37b8e7e309a15d044e29a1c8410b144a28103bd6b25af86b25b440d3564879a03486da1bc96c5034e2fe5ad40cf03380d276385426ef40d3154853e6f540cf7019db214e9e1502ed57619f95f1020c0827af80b9032cab2150855276240c37838cba78140bb19e866253640b32698c863c440a38788fb62dc40977a48195024c9823819fae3ce87b1022c63a18c9e1d021d47a0a59475020c0825199ebe51e4083020975a19d977d020c6667af976501fcd767ec896225b953d01ec5d6104403f1cd802e15f803e2f5885901cc0c22c0857211b406768183fe5c340631db8409017ce923a8405b26b9fc1003c75e0c08759002c0320f740030009a860029a420009a86002861a6ad805e0039aa20169a3e1859a5e0869a71017c00a0169a3e69c808a697800e6a89aaa0009a86231893e249861a6ad9a9a33588de33081a2613405b2ba80026a1800a1869ab66aa800e6a88aba23186161809a9a6979a9633088de01f8c1a4c0a35e09c879e6a9400f23180027bb9a85002da9a0029aaa68780026a18616697834e24989420de88c624f861a6ad8cd6330805e54d400b68780026a18616697834e24989420de800a6a484be231800e68f805a13594721869ab6017c8de7bb9aa1016da8e02e805e0029a9208984be0d3810a361800a6a484be0009a861809c726a5400f0009a86687800a6a484be24f89422499abe18584d61809a5e0de9a8e1969a96018834e71c80ba18c8d863a1948604285c61a2400b0009a86186800a0009a862319ab6003805a12384ce13a9a8e6a69aaa2ad8cc27bb9aaa2c09a1e02e80026a19aa21e98b3a3de8e2611c86321839a95016c0026a180a26ad9a1e24e893e2498e161159aa26a68ade6aa8cd61f58cc213180c9003da9a0029a1e69780620009a862318942249834e0de800e12384ce13a9a8e6aa80ba2c08ab633093666a89ef61e4a065003c00a687834e0009a862318e166a888de51c849e1319a8e3c19aa9002c0026a186166979a9a0009a8613988c624f89268109a423858a8a2bc9aaa6a89ab633588de330979e128a18a6a340036a69a7200281c200280026a3893e250892668f80720039a1e12d805a6aaa34e3868e1e3a28d8e0199a5e0de834e1d29a5269c88766a7807a1829ab63358cc21a586921b094bd01eda9e27c893e2509a96195862e34e94de52a86d253240676aa9a1e24f892618786066ad8cd633080666949a726a5893e25088766a7865618b98ea61e86b6640406723188d28ca874a1e9833e6a880a60bf405b0039a1e12d9a3e01c800a0009a8e2318b161378d5669480b2058805a1d2833e0d39a5e00d8481016c41a3618d8a384844a26d8a766ad8c06182861e6a582aa697400f00280026a380ce136807a0029a3e231800e6aa87c62fd8085003c0026a3800a0f19ab201c8abe8d38afe14c400b69c800e002826a06e400b0039a9212a843a2319a1e016800a6aa850601987921e99b6e6a8406701984aa10f8e1e36380026a384420209ab25ca9a51016c066231854a6ab9a7e25f9aa26a98ad61e8844a3878d8e020824a694400b687806612a80026a3842e23288d210f8e1e363805a0209a52034816e0158096697897e0d38009020c0b20888111016da1e23187920169a5e0258766020405b687806612a843e3878d8e0d3805a020daa21e8897e6a9400f6a484aa0009a8e2319a3e01c854610f8e0e3878fa636380820249a1e003879203b8fb26a840ef1e89aa62038bf26ab400f089a32a0468112694834e0039a5e18786066ad9a96391862a34240936a49a3e15184e2056408368f80726a484aa151843e3868e8a6aa80826aa9a9212a843a23188d224e893e249833e0249a1e141834e697861e0bf9ab633580a63309aa21f580cb1e9978d024c33e68f80026a3842e27d89ee23288c623480ce03280ee6a88092015818e0958cb64c087c208b9aa503bda3e12a854623180ee1e79aa60a1930206795a9032c08a697833e01c84aa151843e3878d960009a8e0b4852a694825603280926a888de6ad860a0459ab21d08441045c93e25083be19583e287b40cb01c84aa151843e3878d9614a9a520009a8e033842e23288d20158cb6057879206a844208b9ab26a987c22f780876a8880e6ab4083331871e1a5407b12ea1866aa405b231809e1d987be1e4800b6a98232))) (q (q (ReplayFast.packedGroup 6 0x5b4403700d85a601082620ce953e53c94da0e586b20faa1ae09f819e02085d64b543eb219888254a9ae24b5426332787020cc8d2e2808f6209883f50cec2d200d8042235807e14b833a020866617598ea7ba939d0cec04200d852e16988d601f8a1a14f86ae0ce98ea0e588e609f880a044433b0b488d601f830e7db87fe7eb988e3aa843e02d40370108a1a00d83ea54f94520e2833a32794be6d9952a13987e67d7433b01083ea00d945254f88d601f94da7ee86c60ce84e74249096219887a54a868e54643eb00d8042235807e0fa823332784e67dc86ae0b796d26d9836608c9701139d98686e97150fac03601083ea03b82de5af866614c43eb14a993900dc042235807e286803654f909642494f20fa9b423b88c0a2178a520878f550fac04253c839654f88d601f8bd614d952900dc042235807e28682d200d86ae1c0852e139808219998ea0e588e61cf9d563d399160fa939d139c04214b853263a987a0d99b6a3a984e514cc0420c385321ff88f26d98bd648492162179ea500dcee60b48042235853e02086661c7871647791e2724a0ee00d86162a28b5624d453f010852e235807e17d8bd614c853b63a99260e5853709280b514cc0420c387fe23c886665c452f66181be64e452b5fd9715141cc9e7df83f513fca1a5cb9f1e1c94263098841513dc6b61ac987910dcc9e1c0a14910ce23637940434cb804110ac43210a81228438119010d15e010421b10d94d5010c8d60108caa00f8c4e0bf808500fc73a00f40871498b462d39efa34085f9010cc1e31380b27ea91766a08bae8c8802e23585263a382fe2d38cfe4eb8bda048918a1808606010821a02184f653482b253344f713d86620e5824a51b40870218662535421b0b4866619e821a5d5850a5d244f71998662518443719894750bfc43600a804e10a82fe18944eb1988721138cd1602d44c759996a65b386b61c196ba198845e6b180d677644b70af8d5112ac0b66a0850a73c44431f981ea7a3891a32542ab0aa80f5052c4e21109536052970e63183de37e9b6a0e2a28e613444305284e2110944a52d838a350953a35295322798cf22898e82548a0f654481ea24c84f5110c14a13886821108d4a630970a0f786ce7b184e9110c4e2052844212a89e61a084b633c8e820058ed62eb84c613acea2139e15a02d44c77b1a0620f796fe78996f112dc6b61b396c912ac9e65a898b62898e8283d98ae24c9f726d086ae2eb9ff23809f6a78944431108d42660971287f82c337e821f6da84d9052c4e2052953665f98c60e586b6087807e6818a120f38ee606d86660b0930216e87dd0b0d97e0e59ae267d824a613421f0e598c66bb8e824c099de16e80fe131414b13884aa05294b60878d4a54c421f27995226bb8e824c0871a544414b13884aa052821e3b982c235299790b0c1b61388d4a0b08ea66da830261242c335286c21a0a15a612421f12a89e63b99aee3a09302087996e63884e6657421f6bb930216e86820e586b605e414b13884aa621814a35298c1052c9e662d8a323b99aee3a098724c098ae0c38c6e03f82c27fa814a21c8c16373821e26c9b6a12f44ab12d844213a8d4a12a44eb6bb8e824c085ba20d80fe287819e21fa0de3699b6a12f8d4266044e366e84e254096e20e28986627994e87f9ec63d484ea66f84fe66da27202a93026b899a513fccf25b889e63a08016669999632781ea13dc7722189e8d13ad5025b8a1fe37e8e961b98ce640780e9138c4e213a99b654099ba65384f64c0888222c80e913dd94e2619ae266980aa3d59b6a13cc30203a44eb138989e66e950227999a63b98e826bb98fa6659302139c1e2052ca322619fea21c8772372a0628208149138da5a62795026538e826bb99964c080fe03a85b211d44df8a39b3a79844db0c080b5135c30e19986ca16844c721fa0de81ca15d11dc30221f88a50b0c6827fa86b20b04017289801689940df0fe912e24b97ba04d832633781320ba832a11d805619281fa03744bf0e583b512ee0e60ea40630188a5912dcd4254e44ab3509a0906dc1b664b44a33b18ee9127d95e0ac996d125c0b606e81861429b8d124c38a0e596c9120c50e7a580bd05bc39a33986ee05b44730eaa072090446f2e49131017c05e87c446b292959e85898110c5c9ca33b81f20c5877e7ff44676ce8769115c0b606182731428271112c3968a0444335098c910ec43a189443f199a159106c6da40741b706d98f90f9cd465c443cf0f98d460f343e766e8d3e66f43df0c286ce79f43cf66f8d4a68343c706683a90efc3fe277a0050e1c64e194878d049defe04943832f487890dec0ca02d436b7b491710d4c3523528d4663543536348d42633434f3518d4a4a940cb0329e0a2ac853a76a43474629ff501ccab632e8071088c73a08843030e5a28d0b9ce8e55242e328588c1088c736088802d0aacdfa0a1ca3288b426f3139f29099c9fa8488265088c89e21340430108221089c50a09b42230889d95) (ReplayFast.packedGroup 6 0x351939a15c93420e5866210945a3725812226ba0ba55ba1b609185da4d293a24e180c620a42470c783fa3ef9a421c281860fc82460968811166c3961129f1a87c457315c93b1163c5ca178411717285ba5d340c703185ba17197d1031d37216b9385006c036031839e0069eba1638296225802e217899e2898e822868c4e72580b68bb859a04594e6533946a0e586be1988109045ca1a1d081163ac85a2531945e173c10211d45a31b284ea4109171166c5ce537458f0a588964b692be4b092ce15b839633982867258ea602d84ea4ac401b031839e7ae8036006858d0efc59a06f83be4ea459b25b8a1a4e389964e2401b0b482962178e8272580b600681a6168a2ee1bd847203e975d163deba0b48e82163859a37983c5166c2d216645eb0e58111178c87e040a0dd025c0960ea45cf51f92da28688d65479aba21f81163ac8e6e53045a34e3948a4cc459b7eb9f260538196646458f4e883be4f840c700d858e351858e03194ee33986be53b8396527a28e3778e9287c94b9163c0c653d95420e58c4e1638c8e3c8951e21ea1ae06994a5163c39628694de1ac852f3a394a651f858e109c1a610940c70318d4603183b20cc8513323896e0b48a1a2358c4e82e8e8e1588f2224b812209ba0b61498b4e13f83960d988e66da9ad23d58aaa294885e2119d5609299d513fdd5665a43b302d896e28684fe0e581be239873e1d0824a64683b264a44ff0b485a263b40c703181f307c8c8e0b48a1a3138e8e3c881221668de67c981a606599625e283961af867a109c5be04443b32d789a63e641f33138e8e04881f263997621af836619e85be14441f305381be1b29fae173976d031d98a0e581be3dc993e3088c8e14b401b25b82d228d8a1a22e87820c3814e1998c7e1b283be13f8dca3738d823b4872a2b3874e8028fc66da863e8c684260eca04630680c62c483920e38d2600681f22ec872d173ceaa13a45a30c3814e19984fe23c8dce202a09d166c1a60ea45971b486be622452f3c88e8e14b458f199866251f448b00c8489036c0da196456b15a954115dc38a28683b23799fae25b8f861c5a0a115cd206483981115bc6ca1af938915ad71a86e9989036c95a2c880d90f1c3c602d45534e89e624ca45431c2832914bd98a55099ea18497a9136df0a065420f0c4820d053c96e05343bf0c386667f940f31dc88628188f8d010cb66304403700d80f20c98c9e82d8042268a1ce0ef85626b2840620b846733c8d2a28998162f79fd5010c0f2327804228684da33c8eca14b838a150815a0e298ce119a15d136c0f232780422868cf213694024ed83963b29b664c9938214f93ed136c0f233c80360c98c9e0108a1a06a9b4234b8bae1ab85420e5852e6d980b61548962074850a16b84da3778e563a4859a8a7869d154d8ce67f850a153c5ae8d9452f010971614b80b5150d9865b4988e0e29b6665c853f1f988667d741ab0c98c9e82d870210d83fa0fc81aa07f802e03745372f5945903cc03601080f26b283fe10185365af939e0ae89e6649453701080f200d9aca0ff89a232b885e14d88da28696d22798e820e5819e85797025bd8dea1f987421fc453700d9aca10183fe01088ba4c98a3a79883122798e828998dfe4fb93de319896681f45330e29e626cea28114ac9668a540f301080f202d852a14b838a14c8962092815a6499ae24e7453301080f202d852a08c852d13ac5be13a452f5b48396258824a05697026b8932514ac0f201080b600d8a1a64e97160e29e626d18dfa7b182be6da8ea28a0940233c98ce1c18e6e34b97a6139c93225597b508cc38a13741cb8818df905cc396056c88205c40f300d831e0108a1a02d80f22588232072808214a839687da1ae044888221784e621e824a4f7815a4fb452b0108232258803628698ea4eda0c22208a5209fa1ae3d586622749b6a3bc931e0ea9e520af87424599965072c96202d80360c780420fe818600181ca0e5857e6b881d216b852a092926d074c24a62f41cb6b89fa265c40f302d8d1e4a592924a6928e64e98ce1b085ae6618396142852a500844a0428dde3958e921a785e218c859616681c607281e20748bae67f8d4e5168fda6798d6203c847514ac0b6142831e0fe81861158be273c44e74e786624d1433b09898cd0b7c3fa5ee426316b80b508cc4f663a86c2623408302085ba17197cd020d38216b936d00dc04208c90924258082327803633c8a261589fda605423325b808200d804228682322899fe201886ae0b796d226596f508ccee6020c03602080160108036279952a52f9aee3a092d61c69519020c08200d804208c98ea6bb8e824e7837664542330b4896e0c386667db87fe7eb988e3aa86c21c885ba4eda32603bc2d225b830e1999f6e1ff8dce1ea996500dc04200d80ee54f94520e282323279b666d094be54a8bae03d81ea0fa883908cc04203b803651494da7988dfa6da838a23f40ef00d8042235807e08c80830109f5603b82de5af8b2a)) (q (ReplayFast.packedGroup 6 0x6480ae844997a844956e2d88b5e5e699da612a2ee17340af310841602b81be8c091d602641bf3138c4265e927a06d833215898c21498b460dc845502bc1921b281be3c580ae0af86660bb80b68bb819a12e872106fc6ca65e95320e58666725984a8bb8a1e04241933109302408809905ec036006817a84481926bea12a1cc8329064dafa09b998905ed30205e9a0a6608a1e06784be6da8f563d29a22678417b4cb930205e8a12067819212f9b6a3d58f4a89c95124219082057419348081bd05edf761c081b61ab997a06495320e5866605e419316e98c1029c1e280e40370e7803600682760298d4602be11284a87324228099029c01a00d8d4609d8f1684a80a60af8c4a28a8d1e8c086020bb805a1c29b0202da22a385851e1c88ea63aa9b6a7eb83aa0d58192038835a0338bfa02b9dd109dcd4665e86be339836a630417306984ba85640370e7801a05c8c5209d82aa23189923128f1684a80a600d832b3c582be3128992284a0ba0ca83967e28de67eb83661ac852e109c97a7db43673128a2a26491e645c432b3128a2a264921a45c42ab314928666082aa60495390aac2aa64d8c8e2848c4e3c880b6678830221ea3150aac39628486b21999c9602d84265e84277682998a844826f2878f160af9f8a6da8ea63799fae377a00a84a80a63128992550a0ba64f9f6e1ac866624287220d5849a2d697a9091c87a3e241730069afa05c41bf8c891762eb91fe057849d05ce3227dd870206d91762eb86ae33c932e3139c9602c80b605c849e0e583026da81be3a994b639b947106fc1a6287866625e811209285ae62d417367698c249e857e44ca10a2eb8bce2f199f27b49e263a38f1a5e69fce39b405b199867a5d8403711183fa016803503bd98a634850a6164037292870a09180d60ca9cda47991b2117914d006c0ee05c801a06f858601a885e225826e00d827606782aa22482ba62f42ab00680ee05c81be161806a225803609b82760d996a909dd3264e093b64fb8ce60aa403705c81be00d801a161940a06782750d9c08e5c0427705c80ee00d801a06f858601a885e5c7940a15798d506fc01a03b836609d81be52f94f2339836b02d81f307c901d0c1ca1a13641bf03b802606f40ef05c84c613ba056006836a05c8a1a3a080ee4b594f252f8ce616680b503bc01a03b8512145801a659925a4958305145c2d211f451325b801a28693de26593b513bc1728158367006803605c954625b8e820d944c76bb81710d9c01a00d8a1a663954626599ed06fc4c6006911e44594525b481be0c1cf761af8ce60e583663778e921aa8b7e3dc86a63068de67c98fc6286896e2398ace28d8c2a1458f9e31e8fa63498e462c183064ff44c70068036663954686e971d12cc96621888990dfc6ca1af98e90dac6d21af988d09fc1363ef423328c9c9905cc172351823109dc6d21b596a909bc38a0e596d108cc172006803666186be33983960d4985687c81f33a68dee0c0417300d801a684998e0e581f200d801a663839605c9a1225882320c998d6617825616b83020698dea86b8e4e21e855a67b88060bd82be3d9423300d801a684998e2588a1a23595460d988e66da8ea661798d61ada15a19e97ae04f874267b41f3056940905cc01a00d81f25029a1205c998d07cc036006994266381f25c782c279841f30068036650998e06f95464a983fa07c82be5ee97ae635870a13b41f30068036650998e06f95460fe86b24a992aa2869f8a6da8ea661784ea5eb8132150401b07c801a26b837e313956e7258369006c1f2869826e0068036235870e12c827e725956e0488b5e2d3875a08c84c616f8d4663999120c081a61d08dea7579c0278d8dae09d85e24e644c7351976109fc01a07c826e725892a26b8d46131426f00d801a07c89ae313956e725826e82e8b5e12c827e0dac29628988962fc8bfe6c0802e10a836909fdc96048a0ba09f838a8a38dde6da9ec63d59e6264f89c6646427f725812282e971a5be96c259a866216f887a09f44ff79883b36d884e907cc01a00d807610381f20ec84fe3519c963239f42545908a42388d6313826e158852604883722d381a61d0875a6e79d6a05d800513fc5120ec86d607c8076103870e3519d4672582190ecc1f2144838a01d856a3138e8e1498b5e547887a86b81a604841f301d81f2144a1ba0b4807615a83b23239f4213f451301d851215b807607ccd4607c451301d945615c856a3139f0e14445735b5945606f96c115bcd4651340270b48575006c036009801911fc19e025424718398ee1ad987d022c1ba6f7402726b837e09182168158fd655ba0ba725a2ee0488c822d7819a1c2847e176802602286d21b286be618408b06e9be1009c216176870a8bb8a1a15b85a218385727739be2022802617f460f1b086b262446031b286be63945a363b991a0e5888686b4573286811209f8396221996915bd7aa64f998a1ac866217a424728685a226ba0ba725812255ba056091856e) (ReplayFast.packedGroup 6 0x844898a288801a7f482a61f29fee8958a5e21780a6097868231881268ac9f926c097fe1478baa2b68c5a25f80b6080811a280a306176804a25492cd012c2be0ea8dea36b833226288c628f847208e80e2071804a0e183f5097c98a2888a5e7fb9fd231881266c097fe1478baa25f8379029c98a2888a5e217a2560a987ca006825e19a868253480a64af40a38238c62028425f2629fee2888a5e7f4801a3189f925ff8ada25f80b60699bfe32e9bf1095ca0e5ef424f0fe827d010c5d6010421f2868725084c88e18841ef352801900dcca600d41d32f38bc62f5802e2aa41c32f5825e27e8f9106fcc8a21041931658a85007c42e00740af09396ad023e05a65a406753d86ba51540637da8075016cd42006403b01896f9006c01a00d803a023814a2689fee023801a00d803a01699320528a4e01984062369301023c03a016803677a885e3a0a25602ba112318a2b287882be0be9dd202d83c613485c60669b6a3a981920238722199895254a4193254992502bc03a77a88ae3a0805a00d939e4f793b6287a1128ac92d60af89820ad9f89026c0fe21c8241023c6b20df998d016c03a29380360068a26016814a6318e822688a5e7fba2da677885e22580664c099f65e185ba07b405b016808e844803a00da2b20af80ae5c78a1e551809a63540af318a1e28ac82fa28984d20189dd1016c036023803a3b998d68449546262a2b20af803a28980363a09aee29799ee502885e16e8059023c03a84482a6844803a6bb9eca00ea2563a0803602393ee4e093de2878bbe7898f0a6da9f8a4ed408f00e898a2898a5e217a2563a0803602398be029c19e3188951023c03616e808e54a99d2016c0fe81d403b00d805a00d801a284803a02b997e4c08396067888285783ce37a9b6a36b8f563d299de63185ba029823a67d81c614d403b284803a00d801a02b98c665f8396064970e0fe831e33781be6b899f6219984e146850a16b9cf209c8bfa74141bf00680360f34193351853e6839ae267d4183327a0b602040af844803901dc7e602b405b00e801a8449a0500ec03600ea14e01d8d4600d805a5c599860b09e9901dc05a00e801a00d814a684971e663830a1ae81c20f282be5ce887a67b405b00e8036016a14d017c396017a159016c01a00d814a00e8a2a3189b0202d805a284897a351a1be0d3998e0d4851e09586b616b8182199867a65097ae0cc856201d8416502819a12540771758075060c5ae1ad8396069811101dc39628a9b0277c9cf20f8824a07c9a0233883828238aa9016c03600e80b668499861af8ce607c835100ec01a00d814a00e807600f805a4248081016c01a00d814a01d803a00f8c9e0168a1233c8d2e1ab80824468f860af81bd020cc9e6d08cf28238c3e17e9f6501dcee600ec05a00680360528182103803e00e8cf2823870683b81d2424403b01d818200f840e00d801a052808233ca08e1c19ae283b926e00e804644681ea0849c25060c036006814a016818210581d2424909606441d3006803605284d235780b634581d2086cbe22fe8589074d21240a888222c41931348be235784e1060c036006814a01d805a020857e064818242481d20068036052909253c8cf21348ee235780b6821850a0fa9df5060dae20068036052897a14e897a15f8a12199830e1c88eaa3ac9fae7e384260d88a520af80e221781be06081d32f884d106fc02a1348c625ce9dd2094418328a857e29188c619089fe2b88ee20a682a20f68181064c26201d40831ab86c247891de83a4077016808200d988e01d84f661e938252f839628486661f740830168036623808201dc39652f897a6b881d202d405b00d953e06497160e298ce0f78dfa6da805a00d81925c5953e10381be63383de7b18ea21b38c9e01d872219e97a666185d612a9b4106fc03654f993a06497167989ec63a886c606f843e61541bf00d98cd064cee600d998664e98ce1b0953e19980761c8821e3a9407700d8339016e15e50040370068036016986601d981a2679302064828a08f81be0e2a15e0ae8dea36b8296225979216399cd06fc076064823e267828a60693020678a1e59896f217285e23699b6a12f96c9064c07606481be064807660693025a8808e21596fd06fd81a4c0838a06382ba215991d064c07660693020648caa5c4419323682ba64d89e6647409b1b38f85016c036064899282e809a0168a1284a87323c582be32a9b463518365026c05a6be809a3519125026e12a1cc8099016e11206f840e0bb8caa0168f6e1c39d4506fe12a1cc910e026419300680363139c960488192323a0ba8698f220bf895e1248a1e8a38dde6da9ec63d581be0868a52351a1f9086d70a54c9e9a65e41bf313a32200b8085064dc96048819232a83e60e2a28e3779ec679881b5064d70a64b979a1b184fd05ec6c61a640af21882cd016c05a0864037006803602b986681593020678a267f482963139c968bb81ba30d81566b78bfe14940af00d801a05e8d46)))) (q (q (q (ReplayFast.packedGroup 6 0x32c38a00598e661d81b65f997b22869b3a11240a700280165c6801600296ce444910e085841200696a616e80a633c8ed612a8bce2f18bea86c9b31029d6ce5a986b65ae87066d5408f07681de62e400b0068d42002408b00b81fe088400b07b8009017c3a20fd40571ac86c2622400b02d8026037800a0fea1e60fe80560c783fa005801a89aa22a7468016006a26a88a8186001832e28781a6017987662286b217a405f005801a89a805e0e586b6044405f48198e65db821a1179ce9002c0de02d802604c8ee6005811600681a6002937e4e693b2049866a0e5805e26e8111002c1a60c7808e0028089023c016006866a6398396844992e287896a12f8de632f9f267c5a27a0af808d002c1a6005811684481ba029848e03b9bca10b84ce08680ca146800a14740a7005987662298c21ac839628680a503bc14e0e586b603b414f1079b9a005920a48198e665e821a1b084622869bf68569bea0298b9e05c8ea60f8838e0e482da3929b763018582383a2e104cc0260c781321c08436159972a1414133005801a89a85da022c01604581a602241274df86c24e6411716b85c64df40ef01789ba02940df02d801663485ae4a8929e009801a662819203b8396045867e19a97aa64f80de89b940625a8a1a066859a1128cea3778de60498de9045c016064998a01998d1015d7ba0ba824e249813604c831e3378a4a15f85d68ce805679081fa27a8a0229e8291023d166644403b045937e16e85b64d040270068d4207b8016550801600e944e33c838a527802652e8c9e3b585ae1b39b6653b8bae549850a8d9403b0068d42005803a07b80b600594d6006a2c200594ee52e86b2019e15a3a9804b6da830100ec1ee3b99541009c01652794d652e944e16b8099005c01a350804a00d803a289808e8b6814a00980b6289808e1db804a00d801a00ea2da0528a1a0e283c283d8932005856205e814e0198cbe0698202044416b27e8109005c01a00e8a26023a2da0f0801605a94f6775820316b94c105ece822898cf215f89e66d08bce2f1810a414907a018907105ac016537414f053804a00d801a00e8a26023a2da0528a1a25a838a6ae84328a3414f012803600e8a26023a2da0098149023c01a350808d03dc2860a740c72258069023c03a0f08a2628f808e03d8cf20e9814e3278ed600e83c20318069053c03a0f0806a217804a4c08e8227980b60e2814e1379391053ca1a0e2a28e06987e63778dea7b18efa79888161d0938d03dc04a0239302286801a25a88ba00e838a0f093ba3a0a1ba01a93e24b6889626893f21dc83061d082be03d8d520388dda06980b503dca3a0f0801a7de855208393a1023c08e03d803a0f0806a2898a3e33c83a63b58c9e031ccf2289a0862f38bc603140f7023803a0e283c2012801a3a0806a217889685782ba3778de667e99766758e5a7b18e0625aa1ba1d0852a79f952e0af891a268828e354408f00e838a0f0804a023806a21780b617182f20268e82005a26622589a225598de647990a11d816a14a409b006866a05e408f00e83c201a885e02d82f2023889664a408f171803a012801a14c9dd6286998100ec05a0238a26012803622b9aee8058e8232b840624c814a026839600e8cf215f9b428998bce2f18562042903a03d90fd042e1b20dc8d1900ec09a0e5804a00d808e80584060529aee289945600e80f70b48305026c04a00d808e805840605288ae32b89326bb801a0268cf234b86ae02d94425a682d21a08171026c08e6bb96d5023c08e33c8a2628f809a81583a62688cae03d8c9e0c9856282d846503dc09a815a26632689a233c8a2628f83a632b870634c8bc62f780c72f98bee346a1b213e8429026c0f6026839601280360318149026c0f6026804a00d814a286801a25a8e820ef89e63a08cf228992ba4b292ce02d8742218a30616b850a7a081663c08c223948d1a2e6855903dc09a01280360528cf24b093160b48eca4e2814e3739b6a83483a9029c5c6042409b012803605280a60e5809a031c9e600b8cf22898ee63b5806a2f38bc62f78d1a3088f7240ea1b1026c3962798e8201280360528a1a00680b6171819a1128de637a9f2636b809a042866a1a08cbe0b894cd026c6b21ad986a61b809a52a40a702989e600b8c9e3b9806a43c856211940a72798e8233c801a02d85c606680a603187221ab9f7234c893232b8bee02240c719aa2f1029c0b601280360528a1a3a88ea68189b6a0f1a2820b489d252b94e653a81e27ab408f029804a00d814a03180f63a0808d03dc01a4ee938603d92d9023c0c602d804a00d814a00682020b486820f18de66da9fae3a98356023872203f86b662c42030668a1a006896a53094f61ad839616684be142810a33a8dde3798dea19f866a049ccbe3a49f263939f161a788e2155855a0b682ca17b8ac639940a72688cae217a0564ca8e8222580a503dc6b61a0a14102bc1e280d408f02394f5018c0f607a806238040a75c180ae5be404b) (ReplayFast.packedGroup 6 0x41b88ba1d082e208c881a3088cba53f8b9a346889606e82667028ada7034017289823a08580ea06e81a20b19dea8ac8c62018885e0af82fa878873e1ef88fa169801609089523a0a25666442433a0960d005c01636a82410b1c0ea068821606e820e22e8a160b182d211f83aa3778de67eb9f2619c821e32f972e2458e8265199a233983963a782321fe99922259bed0b1c0ea068821606e89863a0960e03f887e1d0822a5848896252427f77a885e03a81a68ac8c620afa1e20ea873e09f424303fa24108ec23a002960650d965a1af8e8258c800a21f80fe43690d608595b2171a1f60908da636a8dae3bc8b423818eae1c8867a0b1964a8ac8c620afa1e21cf80150b1c98228581961d082e20b182d620587b21ee87ea1dd877a59e8ebd08ec23a00282cd08ec68200280b617181a23508e8208e815221f824236a9fae024835602682be8ac964d0bfc2ce508412f04b95d1098c26217942f334d8d222d442ef07895c1098ccbe09842eb199830e1ac875108ec00a08e42cf35094390aac30e0aa4057015854a6ee42cb33986a90b0c1a208a42b725b84d50aac96e0b483220ea42a30af82d259799bd0a7d6e2002955d0a6d3a600292f10a4d31a00292dd0a3d6da00295550a2d3be00292f909fc0163794277097a156641425f121825d09bd4e21bb9445098c30a0e28a1a0b49f865cb425f7e996b5094c2d2829972d088d6ea0889509093cc6e3bf423b3509635088c3fe088422b28585f1088c9a23ef420f0529615080d5d25968bbe58f41db076887a219999107ed9a234f999d07be2c662841eb433800a48b4193064800a05341db666886266a41cb04c81ca08641d33b89b41072d1a24668d4a46a417b05e817106dc7424ef41af4dd800a4ba41934f393d234f93c9060d8a200295cd05ecb1e122851905ccb9234a415350e80fe58d414f86a803300c8d4a351965900cd6523509655008c032008815104dd30e35092f504cc35286641275438676641412328580fe17c41174b8940e03f9581044d9b61d09999032d5c203295f9043c10e298960a1b295d9043d5fa58886e257740ef04380ee56f86b256e410f57e95c21b695dd023c08e04386b61b49609043d5be1af95d503bc6b61b095d9037c0de86581da07a93c1037d31a5b781e25a740cb14280e9030c0c24bf81ea4ba40c307681de57240a75558742557409b1d09635019c06657e86ee588408f57095fa1ba9621020d2f60779611019c6d61ae9609018c61a768405b1bf9881005c0fe2608e067eb8015015c54608a403b1179bc500dc2ba669402b0ae99ad009c0264cd81064ef402703f80fa5dd401b4f480fa5e04017174883d002c1ee002802a0c2838a009801633c8c9e02d8d2e1ab81ca79f401700a838a002801a0058d4202d998a0729e9900ac1ee015802a002801a1a0833e00580365a2911244396a6350971a02096ce05286b600e405700a801a0058d4a01696a500ec2d205c402b002801a1a0801600d8d4a35080b60098ee600e8351009c0b60068d4a005805a622802661d8396015a28e3778de68029fae00a405b02d801a3528016016806201586b66394063002801a1a080168568ea23a98eaa8029b6a7eb802a0c098e500accf2002801a26186820cf803631b830e4589f6e18f814a0af85de28aa08e318973a0949b021cc876200a8345016c0b60068d42352800a1a0801600ec1920199989009c01601698d1002c1ee0068d42023809a02980c200e80620098326327a0b6002803e1758182032a20233c8ed62f18bce158a1b2074837204440cb290a25d018cc9e33c80166d98ed62eba22a005a2120e2801a018867e5d3976e5e581ea167850a04840630e287223a99b6a8a3812100ec00a0098016104803a7a793da005937e327838a6d980624fa403b0058c9e0e2801a4d0867e4df803a1b3842207a9b664fa40c300598d2032801602980de682801a25a808e501802602680c2175a2260e2832600280ee32f9f160af84e61c4a28a1829e3d03bc71278840df8448025030c0165ea801a19f80160e298d288985b61c8890e3a940a7026808e00280165c693220298cf2005800a444910e17580823b58bce2f1856204fa1b207483728808111029c01600296a6006966619f85b65b396a633c91124438ed62f38bc686c968a1be850a77b8bea030409b02380a603b8026844800a005a222037810e1c1809a47691d61c185d6899a0ee8878ee28808c5e044c4522d58af9026c02604d8cf2002809a1698d2e34ca33a02d8c9a32484e66a0803e0dc861606b410f005838a006810e88a8099043e26a88898765d885b610881c607a847a64840df00580de4e640ef029801600d993e0268352032c5ae61640a700280165c6801a00280165ae866a33c96a61b087065b3968a1429ec277f408f029801603280ee8848c9e0e280166d0808e0fb810d03bc0a600980160e298d289b998a5ec8a1a37e80b66da8449032c016085802684480ca037c09a04580b5)) (q (ReplayFast.packedGroup 6 0x2e3893229a81ba006c0b60038cf2289a0862fb801a346402700380261008406428909e018ccf2289a0f624c9b428998bce2f1856204240270038a2633c80263ad91763138bda346402702d800e00992de102956601a81a2844829e25a885e42790a233c8a262798e8255680a60598c223468bde0744027289800e0ff8ee6018961e4bd942257786760c38025018c00e0ff80b63b98cf22798e8203b80a201892ae4c293024bb92fe0a292ea812868231b88ba0c38a321dc85ae1c89fce3b4406303e80621719436506942a505866a078872236c80fd018c0fa17181a2018830e19987521c895c65898eae0788dae03f406357c95ea57995e28128121009d4222799fd2584960e5c98dca81882ee01d401b1868119005c0f23bb400f005829622b8062002800e00696ee03793d1006c062002800e005839e4f4819e815950e2879eba31398660a8995a64199be11f83960c3896e3d999a20069f2d003c0160a59f3e025827a289a2da3a08026018800a7ae98661c3825e03a800e0699c02868838a8a38dde7b19e8a12b94c9025c01601880263a0800a7ae986655b870e097811606e80ea3ec81a6700a1a21d0838a0a2818e63c402700580623a0839e815800a61980ea00992c64c0829a05b8289009c1a6815839e7ae8a1e0029c960408026025999663e80f65de40970b48096033401b0388802006403700d9301045c00a0a7930207398f9040d4fa4b1887e54089661d08156519810237694fe2259aea6db9b5903dc982002848262740cf002828a63c819e0aa4063005899e018839e6068df5003cae600340c704180f5003deee00380cd018c0160a58896018930e5889642031943a815811655a40c70058062588930e61980c5018c0160a5889600b8a2626780623fb933d018c0160a5889600b8a26267806242c933d018c0620058296225802e2178a262678136054a056619819642f933d065c0b6068819655786d60778b5236880fd065ca161d0896608aa25205981023bb8c220bc82e5054c1360a5889650a986672580b650b940e8c18966040822904dc2962258e822179426589a05655586d60778b5236880b603fc1a28be40630058e82018828a260829622592fe28d9eba6199c964bb93024b88c7e0c388ba1d0810618d406300582962258e82018960e584898203f986602d82c25854063005806203f89820a588967ae986672580b68bb81a213595ea08a95e5018c0163a09eba6199c96578962a018a2ee0ad411721a81de08f8115047de563ec8525045d63679c8f1a3828db68ad890657d823656340fb21f886a58940f726084a28aa40c70cf960a593823e58d815203195f60c386660ba97261728dce5638b423a38c220b840c7593809a0cf899e32382361fb958e055867a6d240630cf80fa04540172898062005a2da031811e05240c728980161dba2da018800a03199a254382d20029aee5bb838a0c140c76bb8a261dba2da00280b606980f6538826e33981f252c4017018800a00593d2031930289593c277a885e31880b60698951031ce820a2800a28788ba1d081968158292031838a4f0829a04d80b5065c00a3a0828a4b1829a02d816f0e5808104dcce6069812f21882323bb9e8103dc2d20029aee025828e08b9945020c7420b4821e7a483b9018c062020956659680164c2961e289a2da58195b250d839a3399e9a37e8e9604b408301880166bb9309018c082844808201882a5020c0160208a268b68135020c0620208a2602d88ae83d892e0bf80f657e962258595520eb839a3398a3631a830a37e828642a96121f8816d03dcd421a0960a55a86ba7a69ec63a8872216b95d5020c01604d40630059aee04d401708580160188082587a0565ba82ba03199ad020c062005800a5968082592a05655986d63a0a25658c963e79c81de3c68e0a08089d5020c00a81595661b589a232b885e55989a20858e82031963258f87720778b5231184b23c78312038819612d95f1018c0160858062020962281596ee037c2ba03199b1020c06200589a2815808203d80de0ae838a8578dde7b1980a8959899037ccae3a0885e08596da89596de1f98772075a0620378831075c19e3778eee0eaa19e76140f72689fee3ae8242895961279c8f1a3829c8257e408300589a232b885e7fba056018821603a808228780f60ae838a8578dde7b1980a08580c662640f75b1829e33983960c088ba0318dde08c96dd020d5fa5858eba33986ee0e680c6584808203d41cf0e2818d018c00a00582163a08d4258da05655a960a0319e66590401708e80166729956339950a58783968578dde3798dea37c9f2636b8062667837609f820d018d61e28d950a018820e2289de9018c19e28788ba08789da08c873e1fe99ae79e8b96222401708e801654394225388ce60e58e8253e887e508819e287906241a82168578dde3798dea8189f263be8062083a25653f9e8215e807607581ce08c8bb22ed87468a840633a094fa28994222879066) (ReplayFast.packedGroup 6 0x698d3e86b96ea21e9a220a3403b0e5800603a801e15f9ae200e804e13c8dde7b1806a25ea1fe092989901ad50a28294fd013cc4e321806a899403b511803a5b7401f00380ea013801e05983025438dde7b1a1fe04c401f013800628480ea0c08dde6da9ec63d5801e7d1a3020218a52113807227199a101cc3ae054404f00180ea5bb81165a7401f1e58276007403b25e8249007e02e532400703a800e001a1120c7801e6538962013829a06681ba3f7815a3d589d26da8ef279483aa1d082be6519166688976a68a85c23b9832e62085da00e98d9013c01e001a11265380ea003814603c99466559a2a0708121007c0068448a1203a83960078047011932e06983b66da8f560138fde05680d1013e11228480ea06983b66da8f56012a2f6402900e258a1ae092885e4f09b662f582123248ee22d28c01012ca120218a523f7887a4ef40478448a1203a800e06983b66da8f560119a22064815a0f340472848086294844e3f789c68c3402f66c8d3e66b401f001831e84480ea05183fa007932e06a80260378226029401f00181460e5a11203a801e0f381a686b887a07e401f0c783fa337831a033808a007919a04a400703a800e00b91ee01184160a6819a012802606e8d16001821a6ea404b00b80460a6800e538897a6569a2a72581365da98da1209881011c02e538897a28480ea00380466559a2a3b981c2636994a0c3867621980aa1f981a623c8f566538ef289684d1011c02e53891ee28480ea3139c9604d976a636866e0c381a60918252651994e2698f221d59eda3208a8100bca1203a800e0e58046058804e00b841606981ba0ed9b6a3d597ee05a80260019b8e3459baa14281c900bc04e0118a1203a80720708ee600b97ee0128f5500bc97a0e58a1203a800e0c0824a0768de666b98f67eb802e45882be5ce99a501cc046058804e25e839628480ea003924649099ca06983020928dde37a9b6a66ca00a3938f5607f83825fb887a668a232084945a27889fa062a1b2866810a346850a1588b9a2f699061c2812615686da786824e16a83d201c9c31013c162011897a28480ea0039c960c08dea6da8e4e3d597ee055841605a804e1768d1505ac8824f44157313800e055a32202c81d9055dc96313839603a978205585aa14281a6092887a15699b26688b9a7e789e271f416305881673398d3e03a83023778e927f298a5058c04625e839628480ea04583026da8f565fb815689c81ad055c0ea0928c4e00387d246681ee6268f2207f8342084838232089e205a40470e580ea055950e33c8eca53294b214286da0c08dde6da8e923d5869e17781623f7824a0114163419906e25789768149509055c0ea054cce60c08dde3a49fca52c4137725976a313a3027d1852665399462c9887a130412f33c882617d41236919949046ddc22ff9dc5037c0a602180ea28b961e655923648e99ba640999e284850a0e588ba1b680de33c9ae266b886e1dc87e60698742205812e0598eee3bd8cea3a4a0623819f2680f869e0d288321eba10224782ae2ee81e62ad82da0c540df65599021b6870a67283f231f82ca07f8e9604699ad029c0ea57098a662798960299ae26919899029cd3e62a401f0c7932e037870a0fc89ae3ef831a06180ea03c8446029825a142801e46f80e644e411b3f387d9045cce61ba81f1040c39a12b8ede0b240db18180d9037def2463861e18180dd03fd0d2002923103ed8fe00295ed03de0be1498b4e06f40f347b91f260440df26b831e11a8c8e3e88f221968b625a540d325d99b9033c9ae3f48cd20db40c30819cfd017c17e017851902ec18600140a7337808a04a40a358c81464c240971ae83b27e54087258a17501acc9e0219f0e82d404f6a0846d011d4fe07092c500dd55287f95c100bdf860d7402b28381a22ab40276a081862558171006dcf235781762518269005e0aa73f400f003802600280e9003c026069800e279800a0058cf23a0915e028999e65599ba66b896608a83960388082088801a161800a00a93cd006c026002906600b9509005c00e27980260028ca633c8e820288016083a05616180360a74017009800e33c8e82028804e0698a1e279800a00583c20e28046268858632b81ba217801a0ed8dde37a9ec63be80620ae81b67a04063652879663d40173a081a628789e6002801681585865b796c686882928948b6a11240173a089e651194fe53e9aee1d092c652ca252078801500dc00a00d404f3298026002800e0cf8cf23a080460288ee66bb820e01393a605b93bd013c00a145994663c83960c38676058402f00389e600ba369009c00e00983c20139aca011404f00983c2003806a101804728f8a2633c83a6279a0f6018892624c80460139b421fda0d901ac1ba00983c201a80b600389e60068706034820a03085f66de9a822fb8bde7ad9c39015c0561c8405302e866219a9589006c00e33c8c9e1be801a3b540270098a2629a88ae0099fee249800e33c8a3e2898052))) (q (q (ReplayFast.packedGroup 6 0x38002002a1125918012580961a59586be725a1a65619a2203e870e198962e0479e4d004c006003800256b80124c181a206e960258696561af8182002850a0c7801a1c2805e6f5401b002800e0008006586a1a600c4013001800e000961a07a80fe002981200c400b003800200195ae580818258696561af943200c9c96561800a03e80be8028ea213a400b001800e00094325869c96561867a56b9602060850a8c09f46591962e04787420419b4a78080221464007000800e00280ea004a11200193ca00299b628699521128dea3be8e4e36b8dde3a49ec60668396060850a16c876a006855a5b999c60c78ee602e98fe10689ce007802a02b99a900acbd614d83e217d401f666811288f4007000800e060800a03a800200399520c08dea3be8dde3a49ec6069801284499b62868396142801a6719ae266a800605184a65b9400766a8112001401b1ba82c9004c00e000800a54199520e580ea07a80fe060850a00483023778de67b18e927eba1fe5b98ee663f86da1a785de00584d266da1660209162308999a02c99c1005cd0e2ea8ba60d140130038002060800a65480ea04599c5001c1da7a04003000800a352801a007800658195da313932e72580b2507957a283824657f4007000800a352801a004932e844964a258801e03b80b600395d2001802e16b805200a812e1c19a8277c807a005402b000800a00680124cb801e352a112592896200b805202d95d216b803658c80a226a8b66050888200a81e27cc963d00dc002002801a004932e0078d4a844964a258802e01480b657485ae00180ee2719d563d48f560af8e923928b420b7869e0b8a1f61778c2210e8555004c002002801e352801257c943625e866600bc0020028d4a006801e03b80b657485ae1c88eb27e38fde02a930a6b8963d004c002002801a00780ee02d8c4e725917602ca3226be8a0e2eb801200b803600e866616b800a1c88eb27e384ca294403b50982b250a403757882b2579402f50595ba571824655c401f0068cf202d8002352800a3b98c9e3b5803e01395666d98bae58195d2001839a1ae854e58f401b02d8002351800a003803243890e65828c4e725958e006810e57d84ea19880963aa8eb255a9fae7e3801e50ea112688981259396363cc930d007c97a0c3850e0d8930e038810658d8f222d788aa06c401b0008d46002800e00c9c96563a1a68c09f4650e964e58d809a19e8106271887a0248f59004c96225e942d001d5b214295d1000c002004a112585896200192f642c90b603a95c216c801a33c888200a81c607896126d98bd62538c9a324885a8cf89e2042401b03a800200192f657085b200496220238d3e5878fd67258c8e17681ba1c281a26f8401300080060038416004801a554942225e92f657e8256570401b03a80ca00981ba01b9b8d004c002003814e0038006105800272592f603a957e17080ca1768019001c00257e800684496160049ae2584801e554839a00b95de1b783d500bd5fa0e69ae25848cf232795c22198441007c0020049ae2584800657e90b242d80ea0c781460fe95c2061960e09c82b22eb81d1004c002001a11258595fa0038012554839a019814e8699a22577960e0c4887a7c14013000800642c90b60039812053400700095fa508897a0019ae258480aa3d49ec600d8002508897a0019ae258480aa3d69fae3d4a0628028ee657080ee577830e004961e31b86760cd8646038845a117957e175801e140960d007c07616482b1004ca0e0008c4e72580b255f82465834007000942257e9622001955201980ca0404007000800e0538a4a0008a0e50880ea3139c9655f8006577810e091960e22a8f222d789a657080ca1c280c224f894e00485aa11780d60a09dcd001c002725957e313897a7d1a3025838526585887a0418b2627187423eb400303a8a1200180025b1838a007829a06683b66da8f5689c94e2844815a653401f00180025b1838a03a801e844994e258802e000801e844994e00196c60e280ea003995a069a28e86b8dde21e9ec66519e8a26a98da82e9a29007c00600096c60e280ea538897a007802f6b8824a652401f00094e200196c60e280ea656a28e3779ec60169ff1000ca1203a8396000801e8448045007c0060038002104839628480ea0078a4633c81a606e83b668e9b6a3d5802e00e804a28a84d22e08d166e3821a1429199012c07e0528fde4b182624f3403b0018c868999f468c0804900bd31a89c9445000c39603a803a844802e4cb8002092897625899b9000c0ea0c08dde7b181a6001839600ea11200b9ae201a8a4600380626698326327a1ae1be989a076850a26a813e0bd8002036406b0a796de258824900bc03a844839600180ea003806a01c83ce069896286b824a217887a00b81fa07d878621189aa04e90c6148a19a1c487ce027850a1b99bd501cc39600e806a84480ea313a1a668880860c0824a3779ec61e5806246f91c222780f501ae11200180ea5bb829e) (ReplayFast.packedGroup 3 0x3800258095ae58680fe50c801255886ba01396521a08b8a16b95cd004c006003800250c800a58095ae5868ee603e81820c38666142801200680164c181ba10581a20099b8d005c00e000800a3b980fa001830e5868666004965231b898656b818216b80ee07a80fe1c88ea2802863e1778016134801e22e9645007dae2010963a800962d006c00e59495ae5808182142961a16b94323b980fa19980ee07a95860cb845e0939dca76fa00a08681762518ea20159de5004c00a001800e00081ea03fa3226be815e725963a591962e5618742031400b001800e000961a00c8006)) (q (ReplayFast.packedGroup 2 0x689bd205f9a8205e9b766fe85926f2401b0fe85d60099ded005c00e000800658695ae002818216b8ee603e95860cb845e005930606e85da0689bc5005c00e000800a0608ee603e8006561845e0cb95ae580850a004932e5949ae20fe814658e802658b80e62188b2e04640130028006) (ReplayFast.packedGroup 1 0x1ae839a56b818204b85ae1428bae2f5a36658e40130028006000800e004932e594960256b961a3b980fa060866a16b850a005801a4c181ba))))) (ReplayFast.packedGroup 0 0x8006002801200396025869562))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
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
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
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
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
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
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1899:=zu 36 0 [37,44,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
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
  have Z2628:=m.sepC 51 (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3285:=zl 63 0 [62,61,59,55,47] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  intro h16 h38 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u126 (R u94 (R u90 (zu 29 1 [28,25,61] (by decide)) 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 (zu 29 1 [31,25,61] (by decide)) 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 (zu 29 1 [25,21,61] (by decide)) 90) 94) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27618 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z812,(zp true [7,47,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u38 Z1950 38),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,30,33] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z160,(zp true [14,35] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R Z1040 u92 92),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2206,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk109.2.1.2.1.1,(zp true [38,59,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3464,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z512,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1617,(zp true [14,38,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,19] [16] 1 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z905 u26 26),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2032,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z2032,Z2032⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z187,(zp true [19,35] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1105,(zp true [11,47,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk107.1.2.2.1.1,(zp true [26,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1384,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3522,(zp false [23,33,39] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨Z567,(zp true [7,19,47] [] 0 0 (by decide)),Z567,Z567⟩,⟨(R u38 Z1742 38),(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R Z2654 u56 56),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,41] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z985 u87 87),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u86 86) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u38 Z2064 38),(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93) u96 96),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1160,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3339,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩,⟨⟨Z396,(zp true [41,59] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1432,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1807,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨bk113.2.2.1.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1007,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1007,Z1007⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3067,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1213,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),Z1213,Z1213⟩,⟨bk45.2.1.1.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3417,(zp false [18,20,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z460,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z460,Z460⟩,⟨Z1577,(zp true [14,26,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.2.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z724,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1876,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),Z1876,Z1876⟩,⟨(R Z2808 u56 56),(zp false [5,17,53] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [7,35] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u38 Z1964 38),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [5,51,57] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z164,(zp true [14,47] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1065,(zp true [11,35,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk43.1.2.2.1.2.1,(zp true [26,35,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u126 (R u94 Z3203 94) 126),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1343 90),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk45.2.1.2.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3489,(zp false [20,30,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(zp true [14,41,62] [] 0 0 (by decide)),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u90 Z924 90),(zp true [11,14,59] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2046,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z2046,Z2046⟩,⟨(R u90 Z2987 90),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z191,(R (R (zp true [21,22] [16] 1 0 (by decide)) u86 86) u87 87),Z191,Z191⟩,⟨Z1114,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1114,Z1114⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z383,(zp true [35,47] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1404,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨(R Z2457 u16 16),(zp false [6,20] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 21 5 (by decide))⟩,⟨⟨Z581,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z581,Z581⟩,⟨Z1755,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1755,Z1755⟩,⟨(R u120 Z2666 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,59] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z991,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z991,Z991⟩,⟨Z2082,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z2082,Z2082⟩,⟨bk107.2.2.2.1.1,(zp false [9,23,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z247,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z247,Z247⟩,⟨Z1167,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),Z1167,Z1167⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3359,(zp false [17,20,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z400,(zp true [47,59] [16] 1 0 (by decide)),Z400,Z400⟩,⟨(R Z1437 u26 26),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,26,38] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1837,(zp true [19,38,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1018,(zp true [11,26,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z306,(zp true [26,41] [32] 0 1 (by decide)),Z306,Z306⟩,⟨(R Z1227 u56 56),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk45.1.2.1.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3434,(zp false [18,23,39] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z472,(zp true [7,11,41] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1581,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1581,Z1581⟩,⟨bk49.1.2.2.2.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 34 4 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1886,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),Z1886,Z1886⟩,⟨(R u120 Z2819 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,47] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u38 Z1969 38),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2946,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z172,(zp true [14,59] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R (R Z1091 u86 86) u87 87),(zp true [11,38,41] [] 0 0 (by decide)),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2225 43),(zp true [26,38,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z359,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z359,Z359⟩,⟨(R u90 Z1353 90),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3496,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,14,47] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (zp true [19,21,22] [] 0 0 (by decide)) u86 86) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z953,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z953,Z953⟩,⟨(R u38 Z2050 38),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1150,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3321,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩,⟨⟨Z387,(zp true [35,62] [32] 0 1 (by decide)),Z387,Z387⟩,⟨Z1418,(zp true [14,19,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2483,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 23 2 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1780 u102 102),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2672 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z998,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z998,Z998⟩,⟨(R u120 Z2092 120),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3047,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u38 Z263 38),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1173,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1173,Z1173⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3392,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z405,(zp true [47,62] [32] 0 1 (by decide)),Z405,Z405⟩,⟨(R Z1488 u30 30),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1850,(zp true [19,41,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z141,Z141⟩,⟨Z1025,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1025,Z1025⟩,⟨Z2176,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z2176,Z2176⟩,⟨Z3105,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z310,(zp true [26,59] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1266,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨bk109.1.2.2.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3452,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z484 u26 26),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1585,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1585,Z1585⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z758,(zp true [7,35,62] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1890,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨(R u120 Z2870 120),(zp false [5,23,30] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R (zp true [31] [16,32] 0 1 (by decide)) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z2018,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z2018,Z2018⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [6,20,30] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z181,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),Z181,Z181⟩,⟨Z1098,(zp true [11,41,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk107.2.1.1.1.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3261 u128 128),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z372,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z372,Z372⟩,⟨Z1362,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3506,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2650 u56 56),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,35] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z960,(zp true [11,19,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z2056,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z2056,Z2056⟩,⟨bk43.2.2.2.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1154,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1154,Z1154⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3326,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩,⟨⟨Z392,(zp true [38,59] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1422,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1422,Z1422⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨Z613,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z613,Z613⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,6,9] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1002,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1002,Z1002⟩,⟨(R Z2097 u102 102),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u64 Z3059 64),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1204,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1204,Z1204⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3397,(zp false [17,30,53] [] 0 0 (by decide)),Z3397,Z3397⟩⟩,⟨⟨Z429,(zp true [7,11,19] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1573,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 31 4 (by decide))⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),Z1859,Z1859⟩,⟨Z2801,(zp false [5,17,20] [] 0 0 (by decide)),Z2801,Z2801⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z154,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),Z154,Z154⟩,⟨Z1034,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1034,Z1034⟩,⟨Z2202,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z2202,Z2202⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z328,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z328,Z328⟩,⟨(R Z1279 u26 26),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk109.1.2.2.1.1,(zp true [38,41,47] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3458,(zp false [20,23,30] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1589,(zp true [14,35,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨Z775,(zp true [7,38,62] [] 0 0 (by decide)),Z775,Z775⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2878 120),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z821,(zp true [7,47,62] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u38 Z1955 38),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u120 Z2889 120),(zp false [5,30,53] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z161,(zp true [14,38] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1041 u92 92),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 (R u94 Z3191 94) 126),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u109 Z2328 109),(zp true [41,47,59] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3465,Z3465⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(zp true [14,38,62] [] 0 0 (by decide)),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,19] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z906,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z906,Z906⟩,⟨Z2038,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z2038,Z2038⟩,⟨(R u126 Z2983 126),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z188,(zp true [19,47] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1107,(zp true [11,59,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z380,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z380,Z380⟩,⟨Z1385,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3524,(zp false [23,51,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z568,(zp true [7,19,59] [] 0 0 (by decide)),Z568,Z568⟩,⟨(R u38 Z1743 38),(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u120 Z2659 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z986,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z986,Z986⟩,⟨Z2067,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),Z2067,Z2067⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1161,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3351,(zp false [17,20,23] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z397,(zp true [41,62] [16] 1 0 (by decide)),Z397,Z397⟩,⟨Z1433,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1433,Z1433⟩,⟨(R u49 Z2505 49),(zp false [17,20] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 27 0 (by decide))⟩,⟨⟨Z618,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z618,Z618⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1009,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1009,Z1009⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3070 64),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z300,(zp true [26,35] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1215,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1215,Z1215⟩,⟨bk45.1.2.2.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3418,(zp false [18,20,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z463,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z463,Z463⟩,⟨Z1578,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1578,Z1578⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u86 86) u87 87),Z1879,Z1879⟩,⟨(R u120 Z2815 120),(zp false [5,18,23] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zp true [7,38] [32] 0 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u38 Z1965 38),(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z165,(zp true [14,59] [16] 0 0 (by decide)),Z165,Z165⟩,⟨Z1068,(zp true [11,35,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk43.2.1.1.1.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u126 (R u94 Z3204 94) 126),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨Z353,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z353,Z353⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp false [20] [40,46] 1 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3491,(zp false [20,30,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u64 Z1632 64),(zp true [14,47,59] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u86 86),(zp true [11,14,62] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2047,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z2047,Z2047⟩,⟨(R u90 Z2988 90),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z192,(R (R (zp true [21,22] [32] 0 1 (by decide)) u86 86) u87 87),Z192,Z192⟩,⟨(R Z1116 u30 30),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3317,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z384,(zp true [35,59] [16] 0 0 (by decide)),Z384,Z384⟩,⟨(R Z1409 u92 92),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2476,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2476,Z2476⟩,(zb 22 0 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1771,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1771,Z1771⟩,⟨(R u120 Z2667 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z992,Z992⟩,⟨(R u120 Z2083 120),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u38 Z256 38),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1169,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1169,Z1169⟩,⟨bk107.2.1.2.1.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3378,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z401,(zp true [47,59] [32] 0 0 (by decide)),Z401,Z401⟩,⟨(R Z1439 u26 26),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,26,41] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1841,(zp true [19,38,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [13,59] [16] 0 0 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(zp true [11,26,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2155,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2155,Z2155⟩,⟨(R Z3102 u92 92),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z307,(zp true [26,47] [16] 1 0 (by decide)),Z307,Z307⟩,⟨(R u120 Z1246 120),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk45.2.1.1.2.2.2,(zp true [35,38,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3436,(zp false [18,23,51] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z474,(zp true [7,11,59] [] 0 0 (by decide)),Z474,Z474⟩,⟨Z1582,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 34 5 (by decide))⟩,⟨⟨Z750,(zp true [7,35,41] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1887,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z1887,Z1887⟩,⟨(R u120 Z2821 120),(zp false [5,20,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [7,47] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1996,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1996,Z1996⟩,⟨Z2949,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨Z173,(zp true [14,62] [16] 1 0 (by decide)),Z173,Z173⟩,⟨(R (R Z1093 u86 86) u93 93),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨bk107.1.2.2.2.2.1,(zp true [26,38,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3237,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨Z365,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z365,Z365⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3498,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1678,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1678,Z1678⟩,⟨Z2628,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z957,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z957,Z957⟩,⟨(R u38 Z2051 38),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2999,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1151,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3322,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨Z389,(zp true [38,41] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1419,(zp true [14,19,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R Z2484 u128 128),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1781,(zp true [19,26,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u120 Z2673 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z999,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z999,Z999⟩,⟨Z2093,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z2093,Z2093⟩,⟨Z3052,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u38 Z267 38),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1201,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z1201,Z1201⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3393,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z406,(zp true [59,62] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R Z1489 u30 30),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.1.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,(zp true [19,47,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z146,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z146,Z146⟩,⟨Z1027,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1027,Z1027⟩,⟨Z2177,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z2177,Z2177⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z316,(zp true [26,62] [16] 1 0 (by decide)),Z316,Z316⟩,⟨Z1270,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1270,Z1270⟩,⟨bk109.2.1.1.1.1,(zp true [35,47,59] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3454,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R Z485 u26 26),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1586,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨bk113.1.2.2.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z772,(zp true [7,38,41] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u120 Z2872 120),(zp false [5,23,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zp true [59] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z2020,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z2020,Z2020⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [6,20,51] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z184,(zp true [19,26] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1099,(zp true [11,41,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [31,59] [16] 0 0 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1364,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1364,Z1364⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3510,(zp false [23,30,33] [] 0 0 (by decide)),Z3510,Z3510⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2651 u56 56),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z970,(zp true [11,19,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z2058,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z2058,Z2058⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1155,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3327,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩,⟨⟨Z393,(zp true [38,62] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1423,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1423,Z1423⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 24 4 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1003,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1003,Z1003⟩,⟨Z2102,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2102,Z2102⟩,⟨Z3061,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1206,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1206,Z1206⟩,⟨bk45.1.2.2.2.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3399,(zp false [17,51,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1574,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨bk49.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 31 5 (by decide))⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87) u93 93),Z1862,Z1862⟩,⟨Z2804,(zp false [5,17,23] [] 0 0 (by decide)),Z2804,Z2804⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),Z156,Z156⟩,⟨(R Z1036 u92 92),(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2203,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z330,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z330,Z330⟩,⟨(R u90 Z1283 90),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk109.1.2.1.2.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3460,(zp false [20,23,39] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1590,(zp true [14,35,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨Z776,(zp true [7,41,47] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R Z1939 u102 102),(R (R (zp true [21,28,35] [] 0 0 (by decide)) u86 86) u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2879 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(zp true [7,59,62] [] 0 0 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u38 Z1956 38),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u93 93),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [5,33,39] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z162,(zp true [14,41] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1044,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨bk43.2.1.1.1.1,(zp true [26,35,38] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [28,47] [32] 0 0 (by decide)) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk45.2.2.1.1.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3467,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(zp true [14,41,47] [] 0 0 (by decide)),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z907 u26 26),(zp true [11,14,41] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2043,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z2043,Z2043⟩,⟨(R u126 Z2984 126),(zp false [6,30,51] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z189,(zp true [19,59] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1108,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3283 64),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z381,(zp true [35,38] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1397,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,33] [40] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3528,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z573,(zp true [7,19,62] [] 0 0 (by decide)),Z573,Z573⟩,⟨(R u38 Z1744 38),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u120 Z2660 120),(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2080,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),Z2080,Z2080⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1164,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3352,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z398,(zp true [41,62] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R Z1434 u26 26),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk113.1.1.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 53 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1014,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1014,Z1014⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3099 u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z303,(zp true [26,38] [32] 0 1 (by decide)),Z303,Z303⟩,⟨Z1218,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1218,Z1218⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3432,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z466,(zp true [7,11,35] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1579,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1884,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u86 86) u87 87),Z1884,Z1884⟩,⟨(R u120 Z2816 120),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [7,41] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u38 Z1966 38),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z166,(zp true [14,59] [16] 1 0 (by decide)),Z166,Z166⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(zp true [11,35,59] [] 0 0 (by decide)),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z354,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),Z354,Z354⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,5] [40] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3493,(zp false [20,30,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u64 Z1634 64),(zp true [14,47,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [11,26] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z936,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z936,Z936⟩,⟨Z2048,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z2048,Z2048⟩,⟨(R u126 Z2989 126),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z193,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),Z193,Z193⟩,⟨(R Z1119 u30 30),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u107 Z2241 107),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z385,(zp true [35,59] [32] 0 0 (by decide)),Z385,Z385⟩,⟨(R Z1410 u92 92),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2479,(zp false [6,30] [46] 0 1 (by decide)),Z2479,Z2479⟩,(zb 22 3 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1778 u102 102),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2669,(zp false [3,33,39] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z995,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z995,Z995⟩,⟨Z2084,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z2084,Z2084⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z261,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),Z261,Z261⟩,⟨Z1170,(R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86) u93 93),Z1170,Z1170⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3382,(zp false [17,23,30] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z402,(zp true [47,59] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1477,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1477,Z1477⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,26,47] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1847,(zp true [19,41,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2734,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2734,Z2734⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,59] [32] 0 0 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1021,(zp true [11,26,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z2170,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z2170,Z2170⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z308,(zp true [26,47] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u45 Z2312 45),(zp true [35,41,47] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z477,(zp true [7,11,62] [] 0 0 (by decide)),Z477,Z477⟩,⟨Z1583,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1583,Z1583⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z752,(zp true [7,35,47] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1888,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1888,Z1888⟩,⟨(R u120 Z2867 120),(zp false [5,20,53] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zb 63 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [7,59] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z2006,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z178,(zp true [14,62] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R (R Z1094 u87 87) u93 93),(zp true [11,38,59] [] 0 0 (by decide)),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk107.1.2.2.2.2.2,(zp true [26,38,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z366,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z366,Z366⟩,⟨Z1360,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [3,30] [46] 0 1 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3500,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3500,Z3500⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2644,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2644,Z2644⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z958,(zp true [11,19,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u38 Z2053 38),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1152,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3324,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩,⟨⟨Z390,(zp true [38,47] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1420,(zp true [14,19,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R Z2485 u128 128),(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 24 1 (by decide))⟩,⟨⟨Z602,(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),Z602,Z602⟩,⟨(R Z1782 u102 102),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2674,(zp false [3,39,54] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1000,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1000,Z1000⟩,⟨(R u120 Z2094 120),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u64 Z3053 64),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z268,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z268,Z268⟩,⟨Z1202,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1202,Z1202⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3394,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [59,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1490 u30 30),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2521 113),(zp false [20,51] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,(zp true [19,47,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z150,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),Z150,Z150⟩,⟨Z1028,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1028,Z1028⟩,⟨Z2178,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z2178,Z2178⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z320,(zp true [26,62] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R Z1275 u26 26),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk109.1.2.2.1.2,(zp true [35,47,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3455,(zp false [18,39,51] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1587,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1587,Z1587⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨Z773,(zp true [7,38,47] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u120 Z2873 120),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z883,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z2021,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z2021,Z2021⟩,⟨(R u126 Z2973 126),(zp false [6,23,30] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z185,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z185,Z185⟩,⟨Z1101,(zp true [11,41,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3263,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [31,59] [32] 0 0 (by decide)) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1365,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3517,(zp false [23,30,53] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z559,(zp true [7,19,35] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2652,(zp false [3,20,39] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,38] [16] 1 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z983 u87 87),(zp true [11,19,59] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u38 Z2060 38),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨bk43.2.2.2.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1156,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1156,Z1156⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3328,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩,⟨⟨Z394,(zp true [41,47] [16] 1 0 (by decide)),Z394,Z394⟩,⟨Z1430,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1430,Z1430⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1004,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1004,Z1004⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3063 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1209,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1209,Z1209⟩,⟨bk45.2.1.1.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3401,(zp false [18,20,23] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1575,(zp true [14,26,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1863,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u87 87) u96 96),Z1863,Z1863⟩,⟨Z2806,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2806,Z2806⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z158,Z158⟩,⟨(R Z1037 u92 92),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2204,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z331,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z331,Z331⟩,⟨(R u90 Z1284 90),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk109.1.2.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3462,(zp false [20,23,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1591,(zp true [14,35,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2574,(zp false [3,6,39] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 37 3 (by decide))⟩,⟨⟨Z808,(zp true [7,41,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u38 Z1944 38),(R (R (zp true [21,28,38] [] 0 0 (by decide)) u86 86) u93 93),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 Z2882 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R (zp true [7,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u38 Z1962 38),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [5,39,51] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z163,(zp true [14,47] [16] 1 0 (by decide)),Z163,Z163⟩,⟨Z1045,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1045,Z1045⟩,⟨bk43.1.2.2.2.1.1,(zp true [26,35,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1341 90),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u38 Z2331 38) 45),(zp true [41,59,62] [] 0 0 (by decide)),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3488,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1621 u93 93) u96 96),(zp true [14,41,59] [] 0 0 (by decide)),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u90 Z923 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2044,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2044,Z2044⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z190,(zp true [19,62] [16] 1 0 (by decide)),Z190,Z190⟩,⟨Z1111,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),Z1111,Z1111⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩⟩,⟨⟨Z382,(zp true [35,41] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1403,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨Z2435,(zp false [5,53] [40] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3531,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z579,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z579,Z579⟩,⟨(R u38 Z1749 38),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u120 Z2665 120),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z989,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z989,Z989⟩,⟨(R u120 Z2081 120),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z244,Z244⟩,⟨Z1166,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3357,(zp false [17,20,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z399,(zp true [47,59] [16] 0 0 (by decide)),Z399,Z399⟩,⟨(R Z1435 u26 26),(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 27 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,26,35] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1833,(zp true [19,35,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1016,(zp true [11,26,35] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z304,(zp true [26,41] [16] 1 0 (by decide)),Z304,Z304⟩,⟨Z1222,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1222,Z1222⟩,⟨bk45.1.2.1.2.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3433,(zp false [18,23,30] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z470,(zp true [7,11,38] [] 0 0 (by decide)),Z470,Z470⟩,⟨Z1580,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1580,Z1580⟩,⟨bk49.1.2.2.2.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1885,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),Z1885,Z1885⟩,⟨(R u120 Z2818 120),(zp false [5,20,23] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,41] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u38 Z1967 38),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2942,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z167,(zp true [14,59] [32] 0 0 (by decide)),Z167,Z167⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(zp true [11,35,62] [] 0 0 (by decide)),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨bk43.2.1.1.2.1.2,(zp true [26,38,41] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3211,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨Z356,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z356,Z356⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [3,20] [40] 1 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3495,(zp false [23,24,30] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,14,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u64 Z1643 64),(zp true [14,59,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z941,(zp true [11,19,26] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z2049,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z2049,Z2049⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z194,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),Z194,Z194⟩,⟨Z1149,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2242,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2242,Z2242⟩,⟨Z3320,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩,⟨⟨Z386,(zp true [35,59] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R Z1411 u92 92),(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2482 u128 128),(zp false [9,20] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,21,35] [] 0 0 (by decide)) u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1779 u102 102),(zp true [19,26,35] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2671 120),(zp false [3,33,51] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z997,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z997,Z997⟩,⟨(R u120 Z2085 120),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u38 Z262 38),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1172,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86) u96 96),Z1172,Z1172⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3388,(zp false [17,23,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z404,(zp true [47,62] [16] 1 0 (by decide)),Z404,Z404⟩,⟨(R Z1487 u30 30),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1849,(zp true [19,41,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u38 Z2753 38),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u38 Z2753 38),(R u38 Z2753 38)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z139,Z139⟩,⟨Z1022,(zp true [11,26,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2175,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z2175,Z2175⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z309,(zp true [26,59] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1254,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1254,Z1254⟩,⟨bk109.1.2.2.2.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3451,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1584,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z753,(zp true [7,35,59] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1889,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(zb 63 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [7,59] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z2017,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z2017,Z2017⟩,⟨(R Z2970 u26 26),(zp false [6,18,30] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z179,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),Z179,Z179⟩,⟨Z1096,(zp true [11,38,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3260 u128 128),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z369,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z369,Z369⟩,⟨Z1361,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3501,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2648,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z959,(zp true [11,19,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z2054,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1153,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),Z1153,Z1153⟩,⟨bk43.2.1.2.1.1,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3325,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩,⟨⟨Z391,(zp true [38,59] [16] 1 0 (by decide)),Z391,Z391⟩,⟨Z1421,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1421,Z1421⟩,⟨(R Z2486 u128 128),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1784,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨Z2678,(zp false [3,39,57] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),Z88,Z88⟩,⟨Z1001,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1001,Z1001⟩,⟨(R u120 Z2095 120),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3056,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3056,Z3056⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1203,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1203,Z1203⟩,⟨bk107.2.2.1.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3395,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1572,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨Z2522,(zp false [20,53] [40] 1 0 (by decide)),Z2522,Z2522⟩,(zb 31 3 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,(zp true [19,59,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2787,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩,(zb 57 5 (by decide))⟩⟩,⟨⟨⟨Z152,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),Z152,Z152⟩,⟨Z1031,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z1031,Z1031⟩,⟨Z2201,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2201,Z2201⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z323,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),Z323,Z323⟩,⟨(R Z1278 u26 26),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3456,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1588,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨bk113.2.1.1.1.1,(zp false [3,5,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨Z774,(zp true [7,38,59] [] 0 0 (by decide)),Z774,Z774⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2876 120),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z904 u26 26),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2022,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z2022,Z2022⟩,⟨(R u126 Z2978 126),(zp false [6,24,30] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z186,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z186,Z186⟩,⟨Z1102,(zp true [11,47,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3521,(zp false [23,30,57] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z565,(zp true [7,19,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1731,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨(R Z2653 u56 56),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z984 u87 87),(zp true [11,19,62] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u38 Z2062 38),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1158,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1158,Z1158⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3337,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3337,Z3337⟩⟩,⟨⟨Z395,(zp true [41,47] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1431,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1006,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1006,Z1006⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u64 Z3065 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1212,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),Z1212,Z1212⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3412,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z459,(zp true [7,11,26] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1576,(zp true [14,26,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1875,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u86 86) u87 87),Z1875,Z1875⟩,⟨Z2807,(zp false [5,17,30] [] 0 0 (by decide)),Z2807,Z2807⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [14,35] [16] 1 0 (by decide)),Z159,Z159⟩,⟨(R Z1039 u92 92),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2205,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z2205,Z2205⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z335,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),Z335,Z335⟩,⟨(R Z1306 u93 93),(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk109.1.2.1.1.2,(zp true [38,47,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3463,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1592,(zp true [14,38,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨Z810,(zp true [7,41,62] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u38 Z1949 38),(R (R (zp true [21,28,41] [] 0 0 (by decide)) u86 86) u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 Z2885 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R (zp true [7,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
