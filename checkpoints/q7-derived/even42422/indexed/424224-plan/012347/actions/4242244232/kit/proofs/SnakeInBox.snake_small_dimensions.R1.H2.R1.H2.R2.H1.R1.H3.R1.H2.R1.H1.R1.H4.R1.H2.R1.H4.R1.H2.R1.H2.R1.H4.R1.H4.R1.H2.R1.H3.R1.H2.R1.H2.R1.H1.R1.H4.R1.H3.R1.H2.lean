import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30740 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 222127) (lf 5637) (lf 5637)) (node (lf 25677346447) (lf 26886324296) (lf 25677346447) (lf 25677346447)) (node (lf 64318131) (lf 12805998670900) (lf 64318131) (lf 64318131)) (node (lf 25473621) (lf 11704364717092) (lf 25473621) (lf 25473621))) (node (node (lf 22720877191) (lf 211253) (lf 22720877191) (lf 22720877191)) (node (lf 6587436553) (lf 6132958833949720) (lf 6587436553) (lf 6587436553)) (node (lf 8809175004832938) (lf 14523468636172) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 124651) (lf 8174890991509540) (lf 124651) (lf 124651))) (node (node (lf 4865508142411944966) (lf 209251) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14642600461) (lf 24175994908) (lf 14642600461) (lf 14642600461)) (node (lf 28642218693) (lf 6204150064894984) (lf 28642218693) (lf 28642218693)) (node (lf 120427) (lf 8598067143015472) (lf 120427) (lf 120427))) (node (node (lf 28635902613) (lf 42778652) (lf 28635902613) (lf 28635902613)) (node (lf 32123997839) (lf 7471478959269928) (lf 32123997839) (lf 32123997839)) (node (lf 11759152057324558) (lf 11703823127566) (lf 11759152057324558) (lf 11759152057324558)) (lf 33484564149))) (node (node (node (lf 99987) (lf 206101) (lf 99987) (lf 99987)) (node (lf 22051) (lf 11564209944592) (lf 22051) (lf 22051)) (node (lf 15988452903) (lf 12806267106358) (lf 15988452903) (lf 15988452903)) (node (lf 47691) (lf 16377557605414) (lf 47691) (lf 47691))) (node (node (lf 71179) (lf 209815) (lf 71179) (lf 71179)) (node (lf 61166247) (lf 11977606847512) (lf 61166247) (lf 61166247)) (node (lf 8740166173) (lf 14525085546532) (lf 8740166173) (lf 8740166173)) (node (lf 26511909) (lf 8317002870458404) (lf 26511909) (lf 26511909))) (node (node (lf 6581132813) (lf 218023) (lf 6581132813) (lf 6581132813)) (node (lf 31859237549) (lf 14595931543580) (lf 31859237549) (lf 31859237549)) (node (lf 60661447) (lf 6272595201104908) (lf 60661447) (lf 60661447)) (node (lf 62248653) (lf 8176268602279996) (lf 62248653) (lf 62248653))) (node (node (lf 48050839) (lf 22591340584) (lf 48050839) (lf 48050839)) (node (lf 8737020433) (lf 14178785991720) (lf 8737020433) (lf 8737020433)) (node (lf 105105) (lf 6626088460504078) (lf 105105) (lf 105105)) (lf 65400503))) (node (node (node (lf 51712645) (lf 215327) (lf 51712645) (lf 51712645)) (node (lf 24338844293) (lf 11564224630800) (lf 24338844293) (lf 24338844293)) (node (lf 48065177) (lf 14593515618362) (lf 48065177) (lf 48065177)) (node (lf 128667) (lf 16241460828208) (lf 128667) (lf 128667))) (node (node (lf 10342373899) (lf 213321) (lf 10342373899) (lf 10342373899)) (node (lf 5370334616419582986) (lf 14588952215576) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740695583) (lf 16795921606716) (lf 8740695583) (lf 8740695583)) (node (lf 29150759) (lf 8597241167111206) (lf 29150759) (lf 29150759))) (node (node (lf 46473871) (lf 221565) (lf 46473871) (lf 46473871)) (node (lf 14911036967) (lf 11978420542494) (lf 14911036967) (lf 14911036967)) (node (lf 31329718981) (lf 16376747056140) (lf 31329718981) (lf 31329718981)) (lf 122543)) (node (node (lf 42283669) (lf 24201953332) (lf 42283669) (lf 42283669)) (node (lf 91699) (lf 23110647852) (lf 91699) (lf 91699)) (node (lf 32940337813) (lf 13490531108884) (lf 32940337813) (lf 32940337813)) (lf 63035))) (node (node (node (lf 52236935) (lf 216361) (lf 52236935) (lf 52236935)) (node (lf 23532490375) (lf 14587878473744) (lf 23532490375) (lf 23532490375)) (node (lf 8202774059) (lf 17070110579776) (lf 8202774059) (lf 8202774059)) (node (lf 48671) (lf 16799269709932) (lf 48671) (lf 48671))) (node (node (lf 11839114384516) (lf 214359) (lf 11839114384516) (lf 11839114384516)) (node (lf 88621) (lf 14589757504540) (lf 88621) (lf 88621)) (node (lf 50159263) (lf 13078211099656) (lf 50159263) (lf 50159263)) (node (lf 12674634408300584) (lf 6909079025907754) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 47000211) (lf 14594741413912) (lf 47000211) (lf 47000211)) (node (lf 25682075307) (lf 14589757521950) (lf 25682075307) (lf 25682075307)) (node (lf 53843597) (lf 8174887770284044) (lf 53843597) (lf 53843597)) (lf 32005804208)) (node (node (lf 3899402765) (lf 26221264954) (lf 3899402765) (lf 3899402765)) (node (lf 92725) (lf 8738529486074926) (lf 92725) (lf 92725)) (node (lf 60999) (lf 6626364143719444) (lf 60999) (lf 60999)) (lf 65658046)))) (node (node (node (node (lf 71301) (lf 199949) (lf 71301) (lf 71301)) (node (lf 13078217176206) (lf 28496937044) (lf 13078217176206) (lf 13078217176206)) (node (lf 49638053) (lf 14042952400948) (lf 49638053) (lf 49638053)) (node (lf 25473609) (lf 13491071125540) (lf 25473609) (lf 25473609))) (node (node (lf 20573393541) (lf 220469) (lf 20573393541) (lf 20573393541)) (node (lf 14105727525) (lf 7258858749180952) (lf 14105727525) (lf 14105727525)) (node (lf 96829) (lf 14525081352212) (lf 96829) (lf 96829)) (node (lf 100003) (lf 6626916047021092) (lf 100003) (lf 100003))) (node (node (lf 27824824975) (lf 207209) (lf 27824824975) (lf 27824824975)) (node (lf 14645746189) (lf 24452819996) (lf 14645746189) (lf 14645746189)) (node (lf 30791797381) (lf 8174887233413128) (lf 30791797381) (lf 30791797381)) (node (lf 62773995) (lf 8601365677923376) (lf 62773995) (lf 62773995))) (node (node (lf 14592728181394) (lf 13422887981086) (lf 14592728181394) (lf 14592728181394)) (node (lf 8386960926004366) (lf 12804388058152) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 54365839) (lf 13490529536014) (lf 54365839) (lf 54365839)) (lf 33484548789))) (node (node (node (lf 5509637) (lf 214297) (lf 5509637) (lf 5509637)) (node (lf 87715) (lf 14175560022032) (lf 87715) (lf 87715)) (node (lf 10915272581729302) (lf 14180660314166) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 42571) (lf 12942120613930) (lf 42571) (lf 42571))) (node (node (lf 37558923) (lf 217409) (lf 37558923) (lf 37558923)) (node (lf 31319216805) (lf 6556683130660888) (lf 31319216805) (lf 31319216805)) (node (lf 16017949) (lf 14525086070822) (lf 16017949) (lf 16017949)) (node (lf 61196965) (lf 6626366559638566) (lf 61196965) (lf 61196965))) (node (node (lf 18698144586764) (lf 209269) (lf 18698144586764) (lf 18698144586764)) (node (lf 6626779844921484) (lf 28479367196) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 9816541705) (lf 5780426305054732) (lf 9816541705) (lf 9816541705)) (node (lf 62233261) (lf 8389848737566780) (lf 62233261) (lf 62233261))) (node (node (lf 48053911) (lf 12392634017836) (lf 48053911) (lf 48053911)) (node (lf 10700453750265872) (lf 11980299590700) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 58963) (lf 6626913094231054) (lf 58963) (lf 58963)) (lf 126647))) (node (node (node (lf 43330181) (lf 198949) (lf 43330181) (lf 43330181)) (node (lf 8033879178167428) (lf 7048850952969232) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 65367705) (lf 14181201910842) (lf 65367705) (lf 65367705)) (node (lf 49757) (lf 15966851354674) (lf 49757) (lf 49757))) (node (node (lf 10342375949) (lf 212301) (lf 10342375949) (lf 10342375949)) (node (lf 23533541003) (lf 13764321644568) (lf 23533541003) (lf 23533541003)) (node (lf 8471207455) (lf 11014210853896) (lf 8471207455) (lf 8471207455)) (node (lf 61197991) (lf 8316453383075878) (lf 61197991) (lf 61197991))) (node (node (lf 23798817421) (lf 26210238480) (lf 23798817421) (lf 23798817421)) (node (lf 8468059687) (lf 12390729017374) (lf 8468059687) (lf 8468059687)) (node (lf 31329718921) (lf 6625950753114124) (lf 31329718921) (lf 31329718921)) (lf 62770863)) (node (node (lf 56967833) (lf 13425310200886) (lf 56967833) (lf 56967833)) (node (lf 15449482771) (lf 14591639726124) (lf 15449482771) (lf 15449482771)) (node (lf 7755433910044820) (lf 5851895635134484) (lf 7755433910044820) (lf 7755433910044820)) (lf 65922747))) (node (node (node (lf 52252295) (lf 207147) (lf 52252295) (lf 52252295)) (node (lf 31052357287) (lf 13763247902736) (lf 31052357287) (lf 31052357287)) (node (lf 5660817894048293914) (lf 14595397822536) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 54887) (lf 8174203796737060) (lf 54887) (lf 54887))) (node (node (lf 14041895736452) (lf 218459) (lf 14041895736452) (lf 14041895736452)) (node (lf 14642600491) (lf 22565376028) (lf 14642600491) (lf 14642600491)) (node (lf 17070641) (lf 5851894024521736) (lf 17070641) (lf 17070641)) (node (lf 33481412297) (lf 8597928898754602) (lf 33481412297) (lf 33481412297))) (node (node (lf 76309) (lf 26213891100) (lf 76309) (lf 76309)) (node (lf 23802498703) (lf 8739901728136222) (lf 23802498703) (lf 23802498703)) (node (lf 53840525) (lf 6909074999375884) (lf 53840525) (lf 53840525)) (lf 64349875)) (node (node (lf 9998691925767180) (lf 27431573568) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 7126927893) (lf 14591905005614) (lf 7126927893) (lf 7126927893)) (node (lf 111315) (lf 6626913899537428) (lf 111315) (lf 111315)) (lf 62017)))) (node (node (node (node (lf 71303) (lf 208141) (lf 71303) (lf 71303)) (node (lf 21650550928) (lf 33317503043) (lf 21650550928) (lf 21650550928)) (node (lf 64318117) (lf 17066620911668) (lf 64318117) (lf 64318117)) (node (lf 31765017) (lf 16789606033444) (lf 31765017) (lf 31765017))) (node (node (lf 27022140041) (lf 219447) (lf 27022140041) (lf 27022140041)) (node (lf 10421727417093128) (lf 6133646028722200) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 8202775085) (lf 28366159920) (lf 8202775085) (lf 8202775085)) (node (lf 30724709) (lf 6697971986495524) (lf 30724709) (lf 30724709))) (node (node (lf 6132957785691270) (lf 203117) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25412589221) (lf 17067426214940) (lf 25412589221) (lf 25412589221)) (node (lf 8036632797480068) (lf 6697968228399112) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62772939) (lf 8597929972496434) (lf 62772939) (lf 62772939))) (node (node (lf 8139287) (lf 13425303909406) (lf 8139287) (lf 8139287)) (node (lf 6589012521) (lf 14041341788200) (lf 6589012521) (lf 6589012521)) (node (lf 32132402831) (lf 16789064443918) (lf 32132402831) (lf 32132402831)) (lf 17075377121460))) (node (node (node (lf 9705989) (lf 211229) (lf 9705989) (lf 9705989)) (node (lf 5262036981152760836) (lf 6132957760207888) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50163367) (lf 13768348176438) (lf 50163367) (lf 50163367)) (node (lf 6237280849675981850) (lf 16240655521834) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 44899979) (lf 198981) (lf 44899979) (lf 44899979)) (node (lf 46486153) (lf 12527371054104) (lf 46486153) (lf 46486153)) (node (lf 49640628) (lf 12943174170674) (lf 49640628) (lf 49640628)) (node (lf 64342725) (lf 6626778876502054) (lf 64342725) (lf 64342725))) (node (node (lf 21647138445) (lf 217465) (lf 21647138445) (lf 21647138445)) (node (lf 8316454338906252) (lf 7259546749259806) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 11546531175368712) (lf 11428944694284) (lf 11546531175368712) (lf 11546531175368712)) (lf 25166254492718)) (node (node (lf 19244814706696) (lf 12530341407790) (lf 19244814706696) (lf 19244814706696)) (node (lf 23802499729) (lf 12530047020076) (lf 23802499729) (lf 23802499729)) (node (lf 124627) (lf 8316450161850382) (lf 124627) (lf 124627)) (lf 13237654830239832))) (node (node (node (lf 69127) (lf 207141) (lf 69127) (lf 69127)) (node (lf 7394316839) (lf 12388858357776) (lf 7394316839) (lf 7394316839)) (node (lf 65360537) (lf 14595394670656) (lf 65360537) (lf 65360537)) (node (lf 24422941) (lf 13494292351036) (lf 24422941) (lf 24422941))) (node (node (lf 4830535838627795972) (lf 216399) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25144678027) (lf 17062862831640) (lf 25144678027) (lf 25144678027)) (node (lf 11193036840655902) (lf 6273006981097480) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 60657319) (lf 8387371883595814) (lf 60657319) (lf 60657319))) (node (node (lf 42279561) (lf 11222520970264) (lf 42279561) (lf 42279561)) (node (lf 14914706987) (lf 12528176360478) (lf 14914706987) (lf 14914706987)) (node (lf 61709003) (lf 8314800625960972) (lf 61709003) (lf 61709003)) (lf 62773937)) (node (node (lf 15481371) (lf 24470405174) (lf 15481371) (lf 15481371)) (node (lf 25146254995) (lf 7049267296364590) (lf 25146254995) (lf 25146254995)) (node (lf 45651) (lf 6696320571557908) (lf 45651) (lf 45651)) (lf 55869))) (node (node (node (lf 5509489161) (lf 216367) (lf 5509489161) (lf 5509489161)) (node (lf 8104935923207842) (lf 17061789089808) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25685227163) (lf 14596203128910) (lf 25685227163) (lf 25685227163)) (node (lf 120549) (lf 6626366291203108) (lf 120549) (lf 120549))) (node (node (lf 6312697351) (lf 215393) (lf 6312697351) (lf 6312697351)) (node (lf 8199099917) (lf 23110637596) (lf 8199099917) (lf 8199099917)) (node (lf 101059) (lf 8174062599686152) (lf 101059) (lf 101059)) (node (lf 61196969) (lf 8597242509288496) (lf 61196969) (lf 61196969))) (node (node (lf 11415071237) (lf 25007256604) (lf 11415071237) (lf 11415071237)) (node (lf 25681548967) (lf 11842315376680) (lf 25681548967) (lf 25681548967)) (node (lf 29715958413) (lf 8597924872222732) (lf 29715958413) (lf 29715958413)) (lf 125557)) (node (node (lf 10069198377858070) (lf 28505319488) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 15719492133) (lf 14042152343598) (lf 15719492133) (lf 15719492133)) (node (lf 108231) (lf 6697969839011860) (lf 108231) (lf 108231)) (lf 201987)))) (node (node (node (node (lf 75403) (lf 220433) (lf 75403) (lf 75403)) (node (lf 21650550928) (lf 10464704606224) (lf 21650550928) (lf 21650550928)) (node (lf 32932981397) (lf 14042957649972) (lf 32932981397) (lf 32932981397)) (node (lf 65385161) (lf 12941583743014) (lf 65385161) (lf 65385161))) (node (node (lf 7048438653193348) (lf 217403) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31317118629) (lf 6415395885439000) (lf 31317118629) (lf 31317118629)) (node (lf 16021037) (lf 25274924604) (lf 16021037) (lf 16021037)) (node (lf 28625477) (lf 8386821859342372) (lf 28625477) (lf 28625477))) (node (node (lf 7259959083474566) (lf 203119) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 31855040141) (lf 28476211228) (lf 31855040141) (lf 31855040141)) (node (lf 5876288089845695494) (lf 8386818101245960) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 8812479994762410) (lf 8175856285416508) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14429703) (lf 14044987168798) (lf 14429703) (lf 14429703)) (node (lf 6589010449) (lf 17065010298920) (lf 6589010449) (lf 6589010449)) (node (lf 54366865) (lf 6625951021549582) (lf 54366865) (lf 54366865)) (lf 31254071))) (node (node (node (lf 18106885) (lf 218397) (lf 18106885) (lf 18106885)) (node (lf 5263726381305709572) (lf 6133644954980368) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25683650215) (lf 17066889363510) (lf 25683650215) (lf 25683650215)) (node (lf 128723) (lf 12942925920304) (lf 128723) (lf 128723))) (node (node (lf 7118946179815563) (lf 206149) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 87595) (lf 8738526533284888) (lf 87595) (lf 87595)) (node (lf 8740697655) (lf 16243057796668) (lf 8740697655) (lf 8740697655)) (node (lf 118375) (lf 8315628749348902) (lf 118375) (lf 118375))) (node (node (lf 23794622089) (lf 212349) (lf 23794622089) (lf 23794622089)) (node (lf 6589011471) (lf 6345165384997918) (lf 6589011471) (lf 6589011471)) (node (lf 52792969) (lf 13078212148236) (lf 52792969) (lf 52792969)) (lf 122603)) (node (node (lf 19253271209992) (lf 13770113454126) (lf 19253271209992) (lf 19253271209992)) (node (lf 46488233) (lf 13766999703596) (lf 46488233) (lf 46488233)) (node (lf 6128983214411523140) (lf 11703824700436) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65399513))) (node (node (node (lf 4722237929827078151) (lf 202023) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 5299825134215644166) (lf 12801175221264) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33333792920) (lf 27405621312) (lf 33333792920) (lf 33333792920)) (node (lf 58043085) (lf 16792827258940) (lf 58043085) (lf 58043085))) (node (node (lf 27560057483) (lf 212309) (lf 27560057483) (lf 27560057483)) (node (lf 8245948290520738) (lf 12803044293660) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 50165423) (lf 11428943645704) (lf 50165423) (lf 50165423)) (node (lf 12674634408839240) (lf 8315629286219818) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 75283) (lf 12803740038168) (lf 75283) (lf 75283)) (node (lf 14910508559) (lf 8738527338591262) (lf 14910508559) (lf 14910508559)) (node (lf 14649952781) (lf 6626363069977612) (lf 14649952781) (lf 14649952781)) (lf 121577)) (node (node (lf 49102491) (lf 13770116599866) (lf 49102491) (lf 49102491)) (node (lf 8527424343074466) (lf 12530323844142) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 42567) (lf 6203876797598740) (lf 42567) (lf 42567)) (lf 65924799))) (node (node (node (lf 4757210232804084740) (lf 203057) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 86569) (lf 20417886232) (lf 86569) (lf 86569)) (node (lf 25684694683) (lf 14523467587592) (lf 25684694683) (lf 25684694683)) (node (lf 120551) (lf 6274934884556836) (lf 120551) (lf 120551))) (node (node (lf 10615529999) (lf 221537) (lf 10615529999) (lf 10615529999)) (node (lf 6588484109) (lf 13767268129820) (lf 6588484109) (lf 6588484109)) (node (lf 11428729413) (lf 6626087655197704) (lf 11428729413) (lf 11428729413)) (node (lf 65393321) (lf 8316454725253168) (lf 65393321) (lf 65393321))) (node (node (lf 4974933053048890372) (lf 17596444) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32128196267) (lf 11979762719784) (lf 32128196267) (lf 32128196267)) (node (lf 106063) (lf 5850795318192142) (lf 106063) (lf 106063)) (lf 16271059509)) (node (node (lf 25677872795) (lf 51167296) (lf 25677872795) (lf 25677872795)) (node (lf 10844766129644564) (lf 17065815621678) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 102039) (lf 8597925945964564) (lf 102039) (lf 102039)) (lf 207763))))) (node (node (node (node (node (lf 5639) (lf 218375) (lf 5639) (lf 5639)) (node (lf 25677344399) (lf 26894712904) (lf 25677344399) (lf 25677344399)) (node (lf 25414690469) (lf 12806007059508) (lf 25414690469) (lf 25414690469)) (node (lf 23374409) (lf 12116681580580) (lf 23374409) (lf 23374409))) (node (node (lf 22722974343) (lf 212277) (lf 22722974343) (lf 22722974343)) (node (lf 14105727527) (lf 6344065068055576) (lf 14105727527) (lf 14105727527)) (node (lf 8809175004832922) (lf 14525079255052) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 120483) (lf 8315628480913444) (lf 120483) (lf 120483))) (node (node (lf 21378702987) (lf 199017) (lf 21378702987) (lf 21378702987)) (node (lf 8199096845) (lf 24184383516) (lf 8199096845) (lf 8199096845)) (node (lf 30791799493) (lf 6626362533106696) (lf 30791799493) (lf 30791799493)) (node (lf 29153899) (lf 8317004481071152) (lf 29153899) (lf 29153899))) (node (node (lf 28635900549) (lf 25200156) (lf 28635900549) (lf 28635900549)) (node (lf 6697148857535630) (lf 12392079583272) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11759152057322510) (lf 12116139991054) (lf 11759152057322510) (lf 11759152057322510)) (lf 32947153589))) (node (node (node (lf 6836920372497540) (lf 208149) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 26147) (lf 11976528377872) (lf 26147) (lf 26147)) (node (lf 10911423350197270) (lf 12806275494966) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 63069) (lf 16789874468902) (lf 63069) (lf 63069))) (node (node (lf 3938827) (lf 211265) (lf 3938827) (lf 3938827)) (node (lf 31317118601) (lf 7048852026711064) (lf 31317118601) (lf 31317118601)) (node (lf 17070637) (lf 15971281588260) (lf 17070637) (lf 17070637)) (node (lf 62247653) (lf 8319476771639332) (lf 62247653) (lf 62247653))) (node (node (lf 6581132809) (lf 199029) (lf 6581132809) (lf 6581132809)) (node (lf 31856089741) (lf 27405621276) (lf 31856089741) (lf 31856089741)) (node (lf 60657287) (lf 6624438924614668) (lf 60657287) (lf 60657287)) (node (lf 62248621) (lf 8317006091683900) (lf 62248621) (lf 62248621))) (node (node (lf 41758355) (lf 26216529960) (lf 41758355) (lf 41758355)) (node (lf 8737018385) (lf 14591102855208) (lf 8737018385) (lf 8737018385)) (node (lf 103057) (lf 8385307078052878) (lf 103057) (lf 103057)) (lf 126707))) (node (node (node (lf 39131781) (lf 217375) (lf 39131781) (lf 39131781)) (node (lf 30783396517) (lf 11839094151184) (lf 30783396517) (lf 30783396517)) (node (lf 65367733) (lf 24989696058) (lf 65367733) (lf 65367733)) (node (lf 17209452237978) (lf 16378899782704) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 10346568203) (lf 214345) (lf 10346568203) (lf 10346568203)) (node (lf 5372023466279846922) (lf 20426293272) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740691487) (lf 16793084143166) (lf 8740691487) (lf 8740691487)) (node (lf 62771943) (lf 6697972254930982) (lf 62771943) (lf 62771943))) (node (node (lf 21647137417) (lf 211867) (lf 21647137417) (lf 21647137417)) (node (lf 8468585999) (lf 8737702704864286) (lf 8468585999) (lf 8468585999)) (node (lf 61190857) (lf 16789063919628) (lf 61190857) (lf 61190857)) (lf 62758575)) (node (node (lf 40184457) (lf 26219675700) (lf 40184457) (lf 40184457)) (node (lf 7933291059) (lf 17065547169836) (lf 7933291059) (lf 7933291059)) (node (lf 32941386389) (lf 15964432289812) (lf 32941386389) (lf 32941386389)) (lf 128755))) (node (node (node (lf 43851399) (lf 197931) (lf 43851399) (lf 43851399)) (node (lf 31050257063) (lf 19352551440) (lf 31050257063) (lf 31050257063)) (node (lf 8471209515) (lf 28479367232) (lf 8471209515) (lf 8471209515)) (node (lf 24202299619416) (lf 6203878945082404) (lf 24202299619416) (lf 24202299619416))) (node (node (lf 14038137640068) (lf 217431) (lf 14038137640068) (lf 14038137640068)) (node (lf 6588487205) (lf 21231582236) (lf 6588487205) (lf 6588487205)) (node (lf 13150432353438) (lf 15964429144072) (lf 13150432353438) (lf 13150432353438)) (node (lf 65393383) (lf 8175716430542890) (lf 65393383) (lf 65393383))) (node (node (lf 47001235) (lf 21917384728) (lf 47001235) (lf 47001235)) (node (lf 23802500751) (lf 21231599646) (lf 23802500751) (lf 23802500751)) (node (lf 31863445189) (lf 8315625259687948) (lf 31863445189) (lf 31863445189)) (lf 124531)) (node (node (lf 8194894349) (lf 26886312000) (lf 8194894349) (lf 8194894349)) (node (lf 8201201189) (lf 13767268139054) (lf 8201201189) (lf 8201201189)) (node (lf 36375) (lf 6274932737073172) (lf 36375) (lf 36375)) (lf 64609470)))) (node (node (node (node (lf 75397) (lf 203021) (lf 75397) (lf 75397)) (node (lf 13078217174158) (lf 28505325652) (lf 13078217174158) (lf 13078217174158)) (node (lf 49638037) (lf 14180391878708) (lf 49638037) (lf 49638037)) (node (lf 25473561) (lf 15964972306468) (lf 25473561) (lf 25473561))) (node (node (lf 22720877189) (lf 210231) (lf 22720877189) (lf 22720877189)) (node (lf 14103628297) (lf 7469964983286808) (lf 14103628297) (lf 14103628297)) (node (lf 8740173365) (lf 28363014180) (lf 8740173365) (lf 8740173365)) (node (lf 8530729332999330) (lf 6697284791723044) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529856651) (lf 209257) (lf 23529856651) (lf 23529856651)) (node (lf 23801976485) (lf 24981304348) (lf 23801976485) (lf 23801976485)) (node (lf 8036632798268098) (lf 8315624722817032) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65919723) (lf 6697973865543730) (lf 65919723) (lf 65919723))) (node (node (lf 14592727393412) (lf 13423693290526) (lf 14592727393412) (lf 14592727393412)) (node (lf 8386960926002318) (lf 12804396446760) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 62758543) (lf 15964430716942) (lf 62758543) (lf 62758543)) (lf 32943483573))) (node (node (node (lf 9703941) (lf 217369) (lf 9703941) (lf 9703941)) (node (lf 91811) (lf 19352533008) (lf 91811) (lf 91811)) (node (lf 50163379) (lf 14592978747446) (lf 50163379) (lf 50163379)) (node (lf 42523) (lf 13079559568426) (lf 42523) (lf 42523))) (node (node (lf 40704651) (lf 219457) (lf 40704651) (lf 40704651)) (node (lf 44386953) (lf 12389923711000) (lf 44386953) (lf 44386953)) (node (lf 16013853) (lf 14525088692272) (lf 16013853) (lf 16013853)) (node (lf 64346853) (lf 6696735304340518) (lf 64346853) (lf 64346853))) (node (node (lf 18698144586760) (lf 203659) (lf 18698144586760) (lf 18698144586760)) (node (lf 8316454742348964) (lf 33317503004) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 11964549641) (lf 6624851241478156) (lf 11964549641) (lf 11964549641)) (node (lf 31869737645) (lf 8600954971672636) (lf 31869737645) (lf 31869737645))) (node (node (lf 48049799) (lf 23128211500) (lf 48049799) (lf 48049799)) (node (lf 10700453750263824) (lf 6556685815015468) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 42515) (lf 6697969033705486) (lf 42515) (lf 42515)) (lf 64868023))) (node (node (node (lf 51718789) (lf 199973) (lf 51718789) (lf 51718789)) (node (lf 8034428933981316) (lf 11976541494288) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 47534745) (lf 14593518774330) (lf 47534745) (lf 47534745)) (node (lf 25475613) (lf 16241729263666) (lf 25475613) (lf 25475613))) (node (node (lf 10346576397) (lf 210255) (lf 10346576397) (lf 10346576397)) (node (lf 31587130027) (lf 14039199553560) (lf 31587130027) (lf 31587130027)) (node (lf 8470158879) (lf 6624438387743752) (lf 8470158879) (lf 8470158879)) (node (lf 62770887) (lf 8386822127777830) (lf 62770887) (lf 62770887))) (node (node (lf 42279565) (lf 21915287568) (lf 42279565) (lf 42279565)) (node (lf 6319525391) (lf 12390737405982) (lf 6319525391) (lf 6319525391)) (node (lf 8177644761352328) (lf 6696319497816076) (lf 8177644761352328) (lf 8177644761352328)) (lf 62758575)) (node (node (lf 56963721) (lf 24470388790) (lf 56963721) (lf 56963721)) (node (lf 5516420680164066322) (lf 17065547186220) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600134121530516) (lf 6203739358644244) (lf 8600134121530516) (lf 8600134121530516)) (lf 65918651))) (node (node (node (lf 6977933276680327) (lf 208171) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31050256007) (lf 14038125811728) (lf 31050256007) (lf 31050256007)) (node (lf 5660817894048289818) (lf 17069305282632) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58983) (lf 8385310030842916) (lf 58983) (lf 58983))) (node (node (lf 14041896524420) (lf 207763) (lf 14041896524420) (lf 14041896524420)) (node (lf 8199099941) (lf 13766462820380) (lf 8199099941) (lf 8199099941)) (node (lf 21998972991536) (lf 6203737748031496) (lf 21998972991536) (lf 21998972991536)) (node (lf 33481412265) (lf 8316591358901290) (lf 33481412265) (lf 33481412265))) (node (node (lf 11415071251) (lf 26218093596) (lf 11415071251) (lf 11415071251)) (node (lf 32124526247) (lf 14589760677918) (lf 32124526247) (lf 32124526247)) (node (lf 58038925) (lf 8175712404011020) (lf 58038925) (lf 58038925)) (lf 64874163)) (node (node (lf 9998691925764108) (lf 27691621440) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 15717393957) (lf 23379083310) (lf 15717393957) (lf 15717393957)) (node (lf 111303) (lf 6697282644239380) (lf 111303) (lf 111303)) (lf 49729)))) (node (node (node (node (lf 75399) (lf 206095) (lf 75399) (lf 75399)) (node (lf 21650550928) (lf 33337176160) (lf 21650550928) (lf 21650550928)) (node (lf 64318101) (lf 7191379980619828) (lf 64318101) (lf 64318101)) (node (lf 56994505) (lf 11704633152550) (lf 56994505) (lf 56994505))) (node (node (lf 27022144137) (lf 210235) (lf 27022144137) (lf 27022144137)) (node (lf 23800925861) (lf 11565289984024) (lf 23800925861) (lf 23800925861)) (node (lf 8202775069) (lf 28366684210) (lf 8202775069) (lf 8202775069)) (node (lf 27576901) (lf 6909078220601380) (lf 27576901) (lf 27576901))) (node (node (lf 7258857692533894) (lf 207213) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 23264578189) (lf 26862452764) (lf 23264578189) (lf 23264578189)) (node (lf 101959) (lf 6909074462504968) (lf 101959) (lf 101959)) (node (lf 62772907) (lf 8598067411450930) (lf 62772907) (lf 62772907))) (node (node (lf 14430743) (lf 21918941214) (lf 14430743) (lf 14430743)) (node (lf 8737021485) (lf 14178781265960) (lf 8737021485) (lf 8737021485)) (node (lf 16383071587470) (lf 5851894829828110) (lf 16383071587470) (lf 16383071587470)) (lf 16868812368052))) (node (node (node (lf 18094597) (lf 212253) (lf 18094597) (lf 18094597)) (node (lf 5263726381306497570) (lf 10877021469712) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 64847543) (lf 14043226085430) (lf 64847543) (lf 64847543)) (node (lf 113355) (lf 16378094476330) (lf 113355) (lf 113355))) (node (node (lf 53288587) (lf 200005) (lf 53288587) (lf 53288587)) (node (lf 61170345) (lf 12802240574488) (lf 61170345) (lf 61170345)) (node (lf 49640620) (lf 12943177316402) (lf 49640620) (lf 49640620)) (node (lf 64342693) (lf 6697147621204006) (lf 64342693) (lf 64342693))) (node (node (lf 23794622093) (lf 199555) (lf 23794622093) (lf 23794622093)) (node (lf 8316454742345868) (lf 11566103679006) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 11547632701049864) (lf 11703822603276) (lf 11547632701049864) (lf 11547632701049864)) (lf 12885122300288046)) (node (node (lf 9857674860046344) (lf 13424771230766) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 46489257) (lf 12530055408684) (lf 46489257) (lf 46489257)) (node (lf 108179) (lf 8386818906552334) (lf 108179) (lf 108179)) (lf 65400565))) (node (node (node (lf 3936775) (lf 208165) (lf 3936775) (lf 3936775)) (node (lf 7392742919) (lf 12526288923664) (lf 7392742919) (lf 7392742919)) (node (lf 24474898584) (lf 26868748352) (lf 24474898584) (lf 24474898584)) (node (lf 47693) (lf 15968193531964) (lf 47693) (lf 47693))) (node (node (lf 4830535840238408708) (lf 218447) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31590276779) (lf 11566088993820) (lf 31590276779) (lf 31590276779)) (node (lf 25684700847) (lf 6624850704607240) (lf 25684700847) (lf 25684700847)) (node (lf 8671741968485542) (lf 8601364335746086) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 46473865) (lf 13421544225816) (lf 46473865) (lf 46473865)) (node (lf 14910510607) (lf 8738252460682270) (lf 14910510607) (lf 14910510607)) (node (lf 8247326714725514) (lf 8596275604768780) (lf 8247326714725514) (lf 8247326714725514)) (lf 122601)) (node (node (lf 15482395) (lf 26220216374) (lf 15482395) (lf 15482395)) (node (lf 32664021683) (lf 12392884889646) (lf 32664021683) (lf 32664021683)) (node (lf 45639) (lf 6907426805663764) (lf 45639) (lf 45639)) (lf 47677))) (node (node (node (lf 9804456457) (lf 219439) (lf 9804456457) (lf 9804456457)) (node (lf 8104385361822854) (lf 10878086297624) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25416263339) (lf 17070110589006) (lf 25416263339) (lf 25416263339)) (node (lf 124645) (lf 6696735035905060) (lf 124645) (lf 124645))) (node (node (lf 10607664647) (lf 217441) (lf 10607664647) (lf 10607664647)) (node (lf 14645746219) (lf 12392873352220) (lf 14645746219) (lf 14645746219)) (node (lf 102083) (lf 8314800089090056) (lf 102083) (lf 102083)) (node (lf 33481411273) (lf 6697973597108272) (lf 33481411273) (lf 33481411273))) (node (node (lf 11422413333) (lf 26221245468) (lf 11422413333) (lf 11422413333)) (node (lf 23533014671) (lf 11842323765288) (lf 23533014671) (lf 23533014671)) (node (lf 31863442061) (lf 8316587332369420) (lf 31863442061) (lf 31863442061)) (lf 15733664309)) (node (node (lf 10069198377858062) (lf 25198627) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 15719492117) (lf 14179591298094) (lf 15719492117) (lf 15719492117)) (node (lf 126675) (lf 8175713477752852) (lf 126675) (lf 126675)) (lf 203659)))) (node (node (node (node (lf 83595) (lf 210195) (lf 83595) (lf 83595)) (node (lf 42283152) (lf 7469551592681488) (lf 42283152) (lf 42283152)) (node (lf 32930876053) (lf 14180396604468) (lf 32930876053) (lf 32930876053)) (node (lf 56988313) (lf 13079022697510) (lf 56988313) (lf 56988313))) (node (node (lf 7048439726935172) (lf 219451) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 46486183) (lf 11840167893016) (lf 46486183) (lf 46486183)) (node (lf 16021021) (lf 31193907304) (lf 16021021) (lf 16021021)) (node (lf 28625445) (lf 8597928093448228) (lf 28625445) (lf 28625445))) (node (node (lf 7259959083209862) (lf 205711) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25413638821) (lf 25198620) (lf 25413638821) (lf 25413638821)) (node (lf 54366919) (lf 8597924335351816) (lf 54366919) (lf 54366919)) (node (lf 121453) (lf 8316593774820412) (lf 121453) (lf 121453))) (node (node (lf 40185491) (lf 14594742986782) (lf 40185491) (lf 40185491)) (node (lf 8737021457) (lf 7472853348814888) (lf 8737021457) (lf 8737021457)) (node (lf 106129) (lf 8385169639098382) (lf 106129) (lf 106129)) (lf 65400563))) (node (node (node (lf 37032581) (lf 220445) (lf 37032581) (lf 37032581)) (node (lf 24338846373) (lf 6555857423192080) (lf 24338846373) (lf 24338846373)) (node (lf 25683644055) (lf 13768878751802) (lf 25683644055) (lf 25683644055)) (node (lf 108187) (lf 13080364874800) (lf 108187) (lf 108187))) (node (node (lf 72205) (lf 209221) (lf 72205) (lf 72205)) (node (lf 7931189803) (lf 13764315349016) (lf 7931189803) (lf 7931189803)) (node (lf 8740697647) (lf 16246165788732) (lf 8740697647) (lf 8740697647)) (node (lf 29151847) (lf 8597103728156710) (lf 29151847) (lf 29151847))) (node (node (lf 38084233) (lf 213919) (lf 38084233) (lf 38084233)) (node (lf 14911036971) (lf 6415534129699870) (lf 14911036971) (lf 14911036971)) (node (lf 31325523593) (lf 13490529011724) (lf 31325523593) (lf 31325523593)) (lf 122599)) (node (node (lf 40185493) (lf 14044991363118) (lf 40185493) (lf 40185493)) (node (lf 46488209) (lf 14041878659116) (lf 46488209) (lf 46488209)) (node (lf 6128138514200037396) (lf 12116141563924) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65393369))) (node (node (node (lf 37556871) (lf 204071) (lf 37556871) (lf 37556871)) (node (lf 5299825683971458054) (lf 13763241607184) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33333268632) (lf 17069842143296) (lf 33333268632) (lf 33333268632)) (node (lf 58042572) (lf 16244145182788) (lf 58042572) (lf 58042572))) (node (node (lf 23257750149) (lf 214357) (lf 23257750149) (lf 23257750149)) (node (lf 8245123388097674) (lf 21223193628) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 50165407) (lf 11703821554696) (lf 50165407) (lf 50165407)) (node (lf 12674634408839208) (lf 8597104265027626) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 13380115) (lf 13425302336536) (lf 13380115) (lf 13380115)) (node (lf 14914706959) (lf 13765120655390) (lf 14914706959) (lf 14914706959)) (node (lf 11688645605233732) (lf 6696731814679564) (lf 11688645605233732) (lf 11688645605233732)) (lf 62247601)) (node (node (lf 49100435) (lf 14044994508858) (lf 49100435) (lf 49100435)) (node (lf 8527149196461202) (lf 8738254608165934) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 61011) (lf 6274245542300692) (lf 61011) (lf 61011)) (lf 65920703))) (node (node (node (lf 4758337232222555140) (lf 208177) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6587436581) (lf 13764315330584) (lf 6587436581) (lf 6587436581)) (node (lf 33738815147) (lf 12937537026056) (lf 33738815147) (lf 33738815147)) (node (lf 124647) (lf 6626778608066596) (lf 124647) (lf 124647))) (node (node (lf 10615528971) (lf 197987) (lf 10615528971) (lf 10615528971)) (node (lf 14642600485) (lf 14179586563100) (lf 14642600485) (lf 14642600485)) (node (lf 5840188786643076100) (lf 8174200038640648) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61182633) (lf 8386823469955120) (lf 61182633) (lf 61182633))) (node (node (lf 28628560531) (lf 51150876) (lf 28628560531) (lf 28628560531)) (node (lf 32123999887) (lf 8737704047041576) (lf 32123999887) (lf 32123999887)) (node (lf 14918915599) (lf 6624851509913614) (lf 14918915599) (lf 14918915599)) (lf 30714421)) (node (node (lf 21650812559) (lf 33328787520) (lf 21650812559) (lf 21650812559)) (node (lf 10844766129637396) (lf 6556824327711796) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126615) (lf 8598063384919060) (lf 126615) (lf 126615)) (lf 208131))))) (node (node (node (node (node (lf 4650039322884967428) (lf 201993) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 11016497343630) (lf 27431583820) (lf 11016497343630) (lf 11016497343630)) (node (lf 25414690453) (lf 8738530291381300) (lf 25414690453) (lf 25414690453)) (node (lf 31765077) (lf 12254120535076) (lf 31765077) (lf 31765077))) (node (node (lf 27017941639) (lf 214325) (lf 27017941639) (lf 27017941639)) (node (lf 14103629321) (lf 6555171302161432) (lf 14103629321) (lf 14103629321)) (node (lf 8809175004828826) (lf 28361956366) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 124611) (lf 8385997225615396) (lf 124611) (lf 124611))) (node (node (lf 21378702983) (lf 201065) (lf 21378702983) (lf 21378702983)) (node (lf 14645746213) (lf 17066620905500) (lf 14645746213) (lf 14645746213)) (node (lf 30791801541) (lf 6626774849970184) (lf 30791801541) (lf 30791801541)) (node (lf 28628523) (lf 8319478382252080) (lf 28628523) (lf 28628523))) (node (node (lf 12389946041476) (lf 51167260) (lf 12389946041476) (lf 12389946041476)) (node (lf 8386960926004390) (lf 12529510149160) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853350202382) (lf 12253578945550) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33484557013))) (node (node (node (lf 68101) (lf 211225) (lf 68101) (lf 68101)) (node (lf 84643) (lf 12801165244432) (lf 84643) (lf 84643)) (node (lf 10915272581735462) (lf 8738530559816758) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 47643) (lf 12117486886954) (lf 47643) (lf 47643))) (node (node (lf 11278859) (lf 213313) (lf 11278859) (lf 11278859)) (node (lf 46486181) (lf 7259958260816920) (lf 46486181) (lf 46486181)) (node (lf 17070621) (lf 16246159497252) (lf 17070621) (lf 17070621)) (node (lf 64344805) (lf 8601226628356132) (lf 64344805) (lf 64344805))) (node (node (lf 6581131785) (lf 205173) (lf 6581131785) (lf 6581131785)) (node (lf 25412586125) (lf 17069842143260) (lf 25412586125) (lf 25412586125)) (node (lf 8106588688450694) (lf 8594763776269324) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245581) (lf 8387374836385852) (lf 62245581) (lf 62245581))) (node (node (lf 48049811) (lf 22591356968) (lf 48049811) (lf 48049811)) (node (lf 10700453750265896) (lf 17065010315304) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 27702431888) (lf 6626363338413070) (lf 27702431888) (lf 27702431888)) (lf 64874167))) (node (node (node (lf 43326085) (lf 218399) (lf 43326085) (lf 43326085)) (node (lf 6345029317903492) (lf 11839102539792) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 48059033) (lf 17067426218042) (lf 48059033) (lf 48059033)) (node (lf 25475669) (lf 16791216646192) (lf 25475669) (lf 25475669))) (node (node (lf 3896777221) (lf 216393) (lf 3896777221) (lf 3896777221)) (node (lf 5372024290913567754) (lf 17062862815256) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8471211567) (lf 11013942417416) (lf 8471211567) (lf 8471211567)) (node (lf 64869095) (lf 6909078489036838) (lf 64869095) (lf 64869095))) (node (node (lf 23794621065) (lf 13425300239376) (lf 23794621065) (lf 23794621065)) (node (lf 14914708015) (lf 6415946446563358) (lf 14914708015) (lf 14914708015)) (node (lf 56988297) (lf 5992632050796556) (lf 56988297) (lf 56988297)) (lf 62772943)) (node (node (lf 56963733) (lf 24201969716) (lf 56963733) (lf 56963733)) (node (lf 7933290003) (lf 13767005999148) (lf 7933290003) (lf 7933290003)) (node (lf 32939281045) (lf 16239310198804) (lf 32939281045) (lf 32939281045)) (lf 128747))) (node (node (node (lf 52240007) (lf 199979) (lf 52240007) (lf 52240007)) (node (lf 31052354215) (lf 17061789073424) (lf 31052354215) (lf 31052354215)) (node (lf 5658706694147429402) (lf 17070915889216) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 52837) (lf 6274247689784356) (lf 52837) (lf 52837))) (node (node (lf 7189451020506244) (lf 210267) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8200149547) (lf 17063668104220) (lf 8200149547) (lf 8200149547)) (node (lf 17071677) (lf 16239307053064) (lf 17071677) (lf 17071677)) (node (lf 61198025) (lf 8316453919946794) (lf 61198025) (lf 61198025))) (node (node (lf 47003283) (lf 26212352024) (lf 47003283) (lf 47003283)) (node (lf 32124526251) (lf 17063668121630) (lf 32124526251) (lf 32124526251)) (node (lf 31863445133) (lf 8597100238495756) (lf 31863445133) (lf 31863445133)) (lf 30729779)) (node (node (lf 9996488740972556) (lf 26894700608) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8201201173) (lf 14042147094574) (lf 8201201173) (lf 8201201173)) (node (lf 60951) (lf 6626776460582932) (lf 60951) (lf 60951)) (lf 33619041470)))) (node (node (node (node (lf 83589) (lf 204045) (lf 83589) (lf 83589)) (node (lf 13078081645710) (lf 33317503011) (lf 13078081645710) (lf 13078081645710)) (node (lf 64322229) (lf 14592710311988) (lf 64322229) (lf 64322229)) (node (lf 31765065) (lf 16239850215460) (lf 31765065) (lf 31765065))) (node (node (lf 22722978441) (lf 213303) (lf 22722978441) (lf 22722978441)) (node (lf 14105727497) (lf 10878103600152) (lf 14105727497) (lf 14105727497)) (node (lf 8740173341) (lf 28363538470) (lf 8740173341) (lf 8740173341)) (node (lf 117349) (lf 8315765919867940) (lf 117349) (lf 117349))) (node (node (lf 23529856647) (lf 199021) (lf 23529856647) (lf 23529856647)) (node (lf 25413638827) (lf 14593515615260) (lf 25413638827) (lf 25413638827)) (node (lf 8036082504795268) (lf 6626912288924680) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248619) (lf 8175717504284722) (lf 62248619) (lf 62248619))) (node (node (lf 14592728181380) (lf 12528863702046) (lf 14592728181380) (lf 14592728181380)) (node (lf 8386960790473870) (lf 8738528680768552) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 27836386959) (lf 16239308625934) (lf 27836386959) (lf 27836386959)) (lf 17075377129684))) (node (node (node (lf 18092549) (lf 218393) (lf 18092549) (lf 18092549)) (node (lf 84517) (lf 17061789054992) (lf 84517) (lf 84517)) (node (lf 48064167) (lf 24452825142) (lf 48064167) (lf 48064167)) (node (lf 38427) (lf 13491876431914) (lf 38427) (lf 38427))) (node (node (lf 44898955) (lf 220481) (lf 44898955) (lf 44898955)) (node (lf 61166245) (lf 12389932099608) (lf 61166245) (lf 61166245)) (node (lf 25416264365) (lf 15971284734000) (lf 25416264365) (lf 25416264365)) (node (lf 62245573) (lf 6907841538446374) (lf 62245573) (lf 62245573))) (node (node (lf 18698144585736) (lf 214393) (lf 18698144585736) (lf 18698144585736)) (node (lf 8315629705185420) (lf 6133646834028574) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14112033289) (lf 6906326220285964) (lf 14112033289) (lf 14112033289)) (node (lf 16317982808236) (lf 8390123615475772) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6414433838244998) (lf 23128227884) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10700453749739536) (lf 12392608065580) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 109267) (lf 6909075267811342) (lf 109267) (lf 109267)) (lf 127609))) (node (node (node (lf 51726981) (lf 202021) (lf 51726981) (lf 51726981)) (node (lf 8034429470852228) (lf 8737700825816080) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 65366697) (lf 8740317803096122) (lf 65366697) (lf 65366697)) (node (lf 24422989) (lf 16791485081650) (lf 24422989) (lf 24422989))) (node (node (lf 4829408839209325572) (lf 213327) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 25144153739) (lf 14176638508056) (lf 25144153739) (lf 25144153739)) (node (lf 11193036841708590) (lf 11015016163336) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 62770855) (lf 8597928361883686) (lf 62770855) (lf 62770855))) (node (node (lf 46473869) (lf 26210254864) (lf 46473869) (lf 46473869)) (node (lf 14910510631) (lf 6556821374921758) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 6907425731921932) (lf 20748875) (lf 20748875)) (lf 62773993)) (node (node (lf 7610840062175368) (lf 26220199990) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5516420955041973266) (lf 6556686083450926) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8599858840176788) (lf 6274108103346196) (lf 8599858840176788) (lf 8599858840176788)) (lf 60013))) (node (node (node (lf 70153) (lf 210223) (lf 70153) (lf 70153)) (node (lf 31052353159) (lf 8739899849088016) (lf 31052353159) (lf 31052353159)) (node (lf 25685227187) (lf 14595934693452) (lf 25685227187) (lf 25685227187)) (node (lf 6381115388755739682) (lf 8596416264948772) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 73231) (lf 211297) (lf 73231) (lf 73231)) (node (lf 6051088909) (lf 22573764636) (lf 6051088909) (lf 6051088909)) (node (lf 35395) (lf 6274106492733448) (lf 35395) (lf 35395)) (node (lf 65393381) (lf 8601364872617002) (lf 65393381) (lf 65393381))) (node (node (lf 7121154581) (lf 24470383644) (lf 7121154581) (lf 7121154581)) (node (lf 25682075279) (lf 8740314044999710) (lf 25682075279) (lf 25682075279)) (node (lf 62233229) (lf 8316449893414924) (lf 62233229) (lf 62233229)) (lf 65922739)) (node (node (lf 81439) (lf 27700010048) (lf 81439) (lf 81439)) (node (lf 15717393941) (lf 17065815605294) (lf 15717393941) (lf 15717393941)) (node (lf 126681) (lf 8315763772384276) (lf 126681) (lf 126681)) (lf 31769153)))) (node (node (node (node (lf 83591) (lf 211217) (lf 83591) (lf 83591)) (node (lf 42286232) (lf 5921439209238544) (lf 42286232) (lf 42286232)) (node (lf 25414683285) (lf 7472854959427636) (lf 25414683285) (lf 25414683285)) (node (lf 65385173) (lf 12116950016038) (lf 65385173) (lf 65385173))) (node (node (lf 5921439234722948) (lf 212283) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 44388005) (lf 7470652178059288) (lf 44388005) (lf 44388005)) (node (lf 16021045) (lf 25274918460) (lf 16021045) (lf 16021045)) (node (lf 27576869) (lf 8175715625236516) (lf 27576869) (lf 27576869))) (node (node (lf 7259957204161670) (lf 209261) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 31855040165) (lf 27400372252) (lf 31855040165) (lf 31855040165)) (node (lf 20746823) (lf 8175711867140104) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 8601228507404338) (lf 65918635) (lf 65918635))) (node (node (lf 14429715) (lf 26213908510) (lf 14429715) (lf 14429715)) (node (lf 6589012497) (lf 14591099699240) (lf 6589012497) (lf 6589012497)) (node (lf 106189) (lf 6203738553337870) (lf 106189) (lf 106189)) (lf 17075373451444))) (node (node (node (lf 9710085) (lf 215325) (lf 9710085) (lf 9710085)) (node (lf 5263725831013024772) (lf 10877029858320) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 48058007) (lf 14180665039926) (lf 48058007) (lf 48058007)) (node (lf 128733) (lf 16790411339818) (lf 128733) (lf 128733))) (node (node (lf 44906123) (lf 202053) (lf 44906123) (lf 44906123)) (node (lf 61166217) (lf 7471889128649752) (lf 61166217) (lf 61166217)) (node (lf 49637548) (lf 14526165583932) (lf 49637548) (lf 49637548)) (node (lf 60132005) (lf 6908253855309862) (lf 60132005) (lf 60132005))) (node (node (lf 38084237) (lf 201607) (lf 38084237) (lf 38084237)) (node (lf 89647) (lf 11840973199390) (lf 89647) (lf 89647)) (node (lf 31325523653) (lf 12116139466764) (lf 31325523653) (lf 31325523653)) (lf 25166254480430)) (node (node (lf 19253271211028) (lf 23396646958) (lf 19253271211028) (lf 19253271211028)) (node (lf 46489233) (lf 12804924929068) (lf 46489233) (lf 46489233)) (node (lf 109141) (lf 11291507836948) (lf 109141) (lf 109141)) (lf 65400553))) (node (node (node (lf 10228231) (lf 197927) (lf 10228231) (lf 10228231)) (node (lf 7394315783) (lf 12526297312272) (lf 7394315783) (lf 7394315783)) (node (lf 33333799080) (lf 17069305270336) (lf 33333799080) (lf 33333799080)) (node (lf 24418845) (lf 16243071440956) (lf 24418845) (lf 24418845))) (node (node (lf 4830535840239196676) (lf 221519) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 31590274699) (lf 11978407427100) (lf 31590274699) (lf 31590274699)) (node (lf 25684700831) (lf 8595175556261896) (lf 25684700831) (lf 25684700831)) (node (lf 119401) (lf 6626779413372970) (lf 119401) (lf 119401))) (node (node (lf 46482065) (lf 13424497027096) (lf 46482065) (lf 46482065)) (node (lf 8468057615) (lf 12803045880862) (lf 8468057615) (lf 8468057615)) (node (lf 105037) (lf 6626088192068620) (lf 105037) (lf 105037)) (lf 62771889)) (node (node (lf 41760403) (lf 25007259706) (lf 41760403) (lf 41760403)) (node (lf 32662447763) (lf 6556823522405422) (lf 32662447763) (lf 32662447763)) (node (lf 61017) (lf 8314801699702804) (lf 61017) (lf 61017)) (lf 30726717))) (node (node (node (lf 9808650761) (lf 198961) (lf 9808650761) (lf 9808650761)) (node (lf 8104935117636742) (lf 11565283686424) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25684698795) (lf 17070915895380) (lf 25684698795) (lf 25684698795)) (node (lf 117443) (lf 8174478674646052) (lf 117443) (lf 117443))) (node (node (lf 6316368399) (lf 218465) (lf 6316368399) (lf 6316368399)) (node (lf 14641550861) (lf 12805191785500) (lf 14641550861) (lf 14641550861)) (node (lf 104131) (lf 8596275067897864) (lf 104131) (lf 104131)) (node (lf 33481411241) (lf 6909079831214128) (lf 33481411241) (lf 33481411241))) (node (node (lf 11422415381) (lf 16795164) (lf 11422415381) (lf 11422415381)) (node (lf 32123999911) (lf 11979754331176) (lf 32123999911) (lf 32123999911)) (node (lf 31867640461) (lf 11015017736206) (lf 31867640461) (lf 31867640461)) (lf 31779413)) (node (node (lf 10069198377856014) (lf 42778688) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 15717386773) (lf 8739903875619886) (lf 15717386773) (lf 15717386773)) (node (lf 108183) (lf 8316450967156756) (lf 108183) (lf 108183)) (lf 204035)))) (node (node (node (node (lf 99979) (lf 198933) (lf 99979) (lf 99979)) (node (lf 18979) (lf 10464712994832) (lf 18979) (lf 18979)) (node (lf 8597930391455892) (lf 14592713467956) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 65385113) (lf 13491339560998) (lf 65385113) (lf 65385113))) (node (node (lf 7048439728771718) (lf 197951) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 23800925833) (lf 11840176281624) (lf 23800925833) (lf 23800925833)) (node (lf 8740170269) (lf 31730778220) (lf 8740170269) (lf 8740170269)) (node (lf 30722629) (lf 8316590553594916) (lf 30722629) (lf 30722629))) (node (node (lf 74257) (lf 207215) (lf 74257) (lf 74257)) (node (lf 23801973389) (lf 33317486620) (lf 23801973389) (lf 23801973389)) (node (lf 60658375) (lf 5217064030575628) (lf 60658375) (lf 60658375)) (node (lf 28613165) (lf 8386962519522364) (lf 28613165) (lf 28613165))) (node (node (lf 41759383) (lf 21918957598) (lf 41759383) (lf 41759383)) (node (lf 8737020457) (lf 13766469128232) (lf 8737020457) (lf 8737020457)) (node (lf 105161) (lf 8596275873204238) (lf 105161) (lf 105161)) (lf 127735))) (node (node (node (lf 39129733) (lf 210207) (lf 39129733) (lf 39129733)) (node (lf 23264053893) (lf 11564216242192) (lf 23264053893) (lf 23264053893)) (node (lf 8668436843023510) (lf 14043757707322) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128715) (lf 13492681738288) (lf 128715) (lf 128715))) (node (node (lf 3896777227) (lf 206151) (lf 3896777227) (lf 3896777227)) (node (lf 6320051723) (lf 14039194304536) (lf 6320051723) (lf 6320051723)) (node (lf 8740697631) (lf 16243057802812) (lf 8740697631) (lf 8740697631)) (node (lf 27577895) (lf 6626916315456550) (lf 27577895) (lf 27577895))) (node (node (lf 23798817423) (lf 215421) (lf 23798817423) (lf 23798817423)) (node (lf 8468586023) (lf 6556271619103774) (lf 8468586023) (lf 8468586023)) (node (lf 61182661) (lf 15964430192652) (lf 61182661) (lf 61182661)) (lf 62770863)) (node (node (lf 42283671) (lf 23396663342) (lf 42283671) (lf 42283671)) (node (lf 46486161) (lf 14179318136876) (lf 46486161) (lf 46486161)) (node (lf 6128983214411523092) (lf 12253580518420) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17144231350488))) (node (node (node (lf 39654023) (lf 207143) (lf 39654023) (lf 39654023)) (node (lf 5299825684776764422) (lf 14038120562704) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 95803) (lf 14596199980096) (lf 95803) (lf 95803)) (node (lf 49759) (lf 16381584137284) (lf 49759) (lf 49759))) (node (node (lf 27560059533) (lf 218453) (lf 27560059533) (lf 27560059533)) (node (lf 8245948021818506) (lf 13765120637980) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 50163375) (lf 12116138418184) (lf 50163375) (lf 50163375)) (node (lf 12673603213496360) (lf 6626916852327466) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4938833749578622995) (lf 21917368344) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5444222897855679502) (lf 14039999610910) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 11687544079550476) (lf 8315212942824460) (lf 11687544079550476) (lf 11687544079550476)) (lf 121521)) (node (node (lf 49100427) (lf 14594750326842) (lf 49100427) (lf 49100427)) (node (lf 8527424074368146) (lf 12805193364526) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 42519) (lf 6626089265810452) (lf 42519) (lf 42519)) (lf 65662190))) (node (node (node (lf 4758337233296296964) (lf 197939) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5513169417) (lf 20426274840) (lf 5513169417) (lf 5513169417)) (node (lf 25145726619) (lf 14525078206472) (lf 25145726619) (lf 25145726619)) (node (lf 118467) (lf 6697147352768548) (lf 118467) (lf 118467))) (node (node (lf 10615528967) (lf 200035) (lf 10615528967) (lf 10615528967)) (node (lf 8200149517) (lf 23379074076) (lf 8200149517) (lf 8200149517)) (node (lf 5840189336398889988) (lf 8314937528044552) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 33481396905) (lf 8597929704060976) (lf 33481396905) (lf 33481396905))) (node (node (lf 28635900563) (lf 26894700572) (lf 28635900563) (lf 28635900563)) (node (lf 25681546895) (lf 12392071194664) (lf 25681546895) (lf 25681546895)) (node (lf 11759152057324614) (lf 11291506264078) (lf 11759152057324614) (lf 11759152057324614)) (lf 6705586425683814452)) (node (node (lf 25677872791) (lf 33337176128) (lf 25677872791) (lf 25677872791)) (node (lf 49638067) (lf 12531120761908) (lf 49638067) (lf 49638067)) (node (lf 16934037458070) (lf 8601224480872468) (lf 16934037458070) (lf 16934037458070)) (lf 209815))))) (node (node (node (node (node (lf 69253) (lf 206089) (lf 69253) (lf 69253)) (node (lf 13078217176214) (lf 27700019278) (lf 13078217176214) (lf 13078217176214)) (node (lf 32930883237) (lf 13768073445428) (lf 32930883237) (lf 32930883237)) (node (lf 23374361) (lf 12941315307556) (lf 23374361) (lf 23374361))) (node (node (lf 27022135943) (lf 219445) (lf 27022135943) (lf 27022135943)) (node (lf 6587435529) (lf 10878095211544) (lf 6587435529) (lf 6587435529)) (node (lf 8809174868251802) (lf 28361959444) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124579) (lf 8597103459721252) (lf 124579) (lf 124579))) (node (node (lf 23529857679) (lf 202089) (lf 23529857679) (lf 23529857679)) (node (lf 14641547789) (lf 24444431388) (lf 14641547789) (lf 14641547789)) (node (lf 30789700229) (lf 6697143594672136) (lf 30789700229) (lf 30789700229)) (node (lf 29152811) (lf 8601228238968880) (lf 29152811) (lf 29152811))) (node (node (lf 14588969297028) (lf 33337176092) (lf 14588969297028) (lf 14588969297028)) (node (lf 8385998717799566) (lf 12529518537768) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 62758599) (lf 12940773718030) (lf 62758599) (lf 62758599)) (lf 33484556981))) (node (node (node (lf 3412485) (lf 213273) (lf 3412485) (lf 3412485)) (node (lf 85667) (lf 19344144400) (lf 85667) (lf 85667)) (node (lf 10915272581735446) (lf 13768341880886) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 48667) (lf 12254925841450) (lf 48667) (lf 48667))) (node (node (lf 11279883) (lf 215361) (lf 11279883) (lf 11279883)) (node (lf 23800924809) (lf 11977615236120) (lf 23800924809) (lf 23800924809)) (node (lf 16017965) (lf 14523475451942) (lf 16017965) (lf 16017965)) (node (lf 61196997) (lf 6204154091426854) (lf 61196997) (lf 61196997))) (node (node (lf 18693983049736) (lf 207221) (lf 18693983049736) (lf 18693983049736)) (node (lf 31855037069) (lf 27674057756) (lf 31855037069) (lf 31855037069)) (node (lf 102985) (lf 11015017211916) (lf 102985) (lf 102985)) (node (lf 62245549) (lf 8319479992864828) (lf 62245549) (lf 62245549))) (node (node (lf 41758343) (lf 26216546344) (lf 41758343) (lf 41758343)) (node (lf 10699422554935312) (lf 11980291202092) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 43603) (lf 6626775655276558) (lf 43603) (lf 43603)) (lf 126695))) (node (node (node (lf 51714693) (lf 220447) (lf 51714693) (lf 51714693)) (node (lf 8034429471640226) (lf 11976533105680) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 65367721) (lf 13768885047354) (lf 65367721) (lf 65367721)) (node (lf 25475661) (lf 12943194355762) (lf 25475661) (lf 25475661))) (node (node (lf 6047408653) (lf 211277) (lf 6047408653) (lf 6047408653)) (node (lf 25144679083) (lf 7472851201331224) (lf 25144679083) (lf 25144679083)) (node (lf 8471211551) (lf 6624300948789256) (lf 8471211551) (lf 8471211551)) (node (lf 61198023) (lf 8175715893671974) (lf 61198023) (lf 61198023))) (node (node (lf 38083209) (lf 21915271184) (lf 38083209) (lf 38083209)) (node (lf 14911036943) (lf 6556683935967262) (lf 14911036943) (lf 14911036943)) (node (lf 61182601) (lf 6203738284902412) (lf 61182601) (lf 61182601)) (lf 62772911)) (node (node (lf 42283657) (lf 26219692084) (lf 42283657) (lf 42283657)) (node (lf 15450533427) (lf 14179322862636) (lf 15450533427) (lf 15450533427)) (node (lf 8600134121530564) (lf 16789066016788) (lf 8600134121530564) (lf 8600134121530564)) (lf 128699))) (node (node (node (lf 43855495) (lf 203051) (lf 43855495) (lf 43855495)) (node (lf 24607805063) (lf 7472850127589392) (lf 24607805063) (lf 24607805063)) (node (lf 5660817894048293930) (lf 33317503040) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 54885) (lf 6626091413294116) (lf 54885) (lf 54885))) (node (node (lf 14041896524426) (lf 212315) (lf 14041896524426) (lf 14041896524426)) (node (lf 6588487181) (lf 11979749609500) (lf 6588487181) (lf 6588487181)) (node (lf 17071665) (lf 16789062871048) (lf 17071665) (lf 17071665)) (node (lf 61197993) (lf 8386822664648746) (lf 61197993) (lf 61197993))) (node (node (lf 7400970914441363) (lf 21918923804) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25682075303) (lf 14177443814430) (lf 25682075303) (lf 25682075303)) (node (lf 62233285) (lf 6697968765270028) (lf 62233285) (lf 62233285)) (lf 64875251)) (node (node (lf 9998691925767188) (lf 27423184960) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 15719492147) (lf 14179586572334) (lf 15719492147) (lf 15719492147)) (node (lf 6165082517612825622) (lf 8597101312237588) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 62049)))) (node (node (node (node (lf 99973) (lf 206093) (lf 99973) (lf 99973)) (node (lf 21650813585) (lf 33328787552) (lf 21650813585) (lf 21650813585)) (node (lf 47532693) (lf 24184389684) (lf 47532693) (lf 47532693)) (node (lf 23368217) (lf 16377289169956) (lf 23368217) (lf 23368217))) (node (node (lf 27017945737) (lf 214327) (lf 27017945737) (lf 27017945737)) (node (lf 10417878186084360) (lf 8736602387921944) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 17070651) (lf 28364587050) (lf 17070651) (lf 17070651)) (node (lf 28627557) (lf 8597240898675748) (lf 28627557) (lf 28627557))) (node (node (lf 27829026447) (lf 200045) (lf 27829026447) (lf 27829026447)) (node (lf 23801976461) (lf 24989692956) (lf 23801976461) (lf 23801976461)) (node (lf 8036632260609156) (lf 8597237140579336) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65920747) (lf 8386823738390578) (lf 65920747) (lf 65920747))) (node (node (lf 77335) (lf 13424767036446) (lf 77335) (lf 77335)) (node (lf 90673) (lf 13766462832680) (lf 90673) (lf 90673)) (node (lf 32132404879) (lf 16376747580430) (lf 32132404879) (lf 32132404879)) (lf 17075377129652))) (node (node (node (lf 5511685) (lf 220441) (lf 5511685) (lf 5511685)) (node (lf 7125357093) (lf 5921851526102032) (lf 7125357093) (lf 7125357093)) (node (lf 64843443) (lf 17066889347126) (lf 64843443) (lf 64843443)) (node (lf 63003) (lf 15965777612842) (lf 63003) (lf 63003))) (node (node (lf 53287563) (lf 222127) (lf 53287563) (lf 53287563)) (node (lf 31317117577) (lf 12527362665496) (lf 31317117577) (lf 31317117577)) (node (lf 25416001708) (lf 16246162642992) (lf 25416001708) (lf 25416001708)) (node (lf 62245541) (lf 8596691411293222) (lf 62245541) (lf 62245541))) (node (node (lf 19499129481) (lf 215971) (lf 19499129481) (lf 19499129481)) (node (lf 8316454742348940) (lf 11566095290398) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 11547632701049924) (lf 11291505739788) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 122479) (lf 8601229849581628) (lf 122479) (lf 122479))) (node (node (lf 78361) (lf 26217594924) (lf 78361) (lf 78361)) (node (lf 46489261) (lf 12392616454188) (lf 46489261) (lf 46489261)) (node (lf 108227) (lf 8175712672446478) (lf 108227) (lf 108227)) (lf 31779433))) (node (node (node (lf 6907426824589445) (lf 204069) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 85543) (lf 12388849969168) (lf 85543) (lf 85543)) (node (lf 65366681) (lf 17067426234426) (lf 65366681) (lf 65366681)) (node (lf 47701) (lf 13081975487548) (lf 47701) (lf 47701))) (node (node (lf 4830534739116168196) (lf 215375) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 31590275755) (lf 14588955371544) (lf 31590275755) (lf 31590275755)) (node (lf 11193036841704478) (lf 5780425768183816) (lf 11193036841704478) (lf 11193036841704478)) (node (lf 64868007) (lf 8598065800838182) (lf 64868007) (lf 64868007))) (node (node (lf 23798817417) (lf 26212317208) (lf 23798817417) (lf 23798817417)) (node (lf 8468059663) (lf 12528167971870) (lf 8468059663) (lf 8468059663)) (node (lf 28089931) (lf 8174063136557068) (lf 28089931) (lf 28089931)) (lf 122605)) (node (node (lf 8141339) (lf 14180682603574) (lf 8141339) (lf 8141339)) (node (lf 32662973107) (lf 12392876501038) (lf 32662973107) (lf 32662973107)) (node (lf 8600133718083732) (lf 6625951826855956) (lf 8600133718083732) (lf 8600133718083732)) (lf 59965))) (node (node (node (lf 9802355207) (lf 215343) (lf 9802355207) (lf 9802355207)) (node (lf 6415535501558918) (lf 14587881629712) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25685227179) (lf 17069842153548) (lf 25685227179) (lf 25685227179)) (node (lf 118501) (lf 6204153822991396) (lf 118501) (lf 118501))) (node (node (lf 10607664651) (lf 213345) (lf 10607664651) (lf 10607664651)) (node (lf 14641550885) (lf 23102248988) (lf 14641550885) (lf 14641550885)) (node (lf 36419) (lf 6625950216243208) (lf 36419) (lf 36419)) (node (lf 61197001) (lf 6626917657633840) (lf 61197001) (lf 61197001))) (node (node (lf 11416121877) (lf 26220194844) (lf 11416121877) (lf 11416121877)) (node (lf 32128197295) (lf 17063668138014) (lf 32128197295) (lf 32128197295)) (node (lf 31867640517) (lf 8386818638116876) (lf 31867640517) (lf 31867640517)) (lf 8813030826419378)) (node (node (lf 10069194215795726) (lf 28496930880) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8201194005) (lf 13767274434606) (lf 8201194005) (lf 8201194005)) (node (lf 111255) (lf 8597238751192084) (lf 111255) (lf 111255)) (lf 197891)))) (node (node (node (node (lf 99975) (lf 216337) (lf 99975) (lf 99975)) (node (lf 42286224) (lf 6132545443344400) (lf 42286224) (lf 42286224)) (node (lf 32932981413) (lf 13768079740980) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 12254388970534) (lf 56994457) (lf 56994457))) (node (node (lf 7047339141565572) (lf 215355) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 22726658697) (lf 11565298372632) (lf 22726658697) (lf 22726658697)) (node (lf 8202770973) (lf 28369305660) (lf 8202770973) (lf 8202770973)) (node (lf 30726757) (lf 8316453114640420) (lf 30726757) (lf 30726757))) (node (node (lf 7259959083474570) (lf 197999) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25412589197) (lf 27669331996) (lf 25412589197) (lf 25412589197)) (node (lf 19172871) (lf 8316449356544008) (lf 19172871) (lf 19172871)) (node (lf 61707947) (lf 6909218880781372) (lf 61707947) (lf 61707947))) (node (node (lf 14433815) (lf 13770109259806) (lf 14433815) (lf 14433815)) (node (lf 8737021481) (lf 22573776936) (lf 8737021481) (lf 8737021481)) (node (lf 106185) (lf 6274107298039822) (lf 106185) (lf 106185)) (lf 31780407))) (node (node (node (lf 18098693) (lf 217373) (lf 18098693) (lf 18098693)) (node (lf 5263726380768838660) (lf 8736601314180112) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 64843431) (lf 14592981903414) (lf 64843431) (lf 64843431)) (node (lf 113307) (lf 12255731147824) (lf 113307) (lf 113307))) (node (node (lf 53302923) (lf 204101) (lf 53302923) (lf 53302923)) (node (lf 8174891678910600) (lf 12802248963096) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 97855) (lf 15971287879740) (lf 97855) (lf 97855)) (node (lf 8601235784829092) (lf 8174891259944998) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 21647138441) (lf 211325) (lf 21647138441) (lf 21647138441)) (node (lf 6589011495) (lf 11840981587998) (lf 6589011495) (lf 6589011495)) (node (lf 61182663) (lf 12940773193740) (lf 61182663) (lf 61182663)) (lf 25166253431854)) (node (node (lf 19253271211016) (lf 26218102830) (lf 19253271211016) (lf 19253271211016)) (node (lf 23801975441) (lf 12804933317676) (lf 23801975441) (lf 23801975441)) (node (lf 15725791765) (lf 11428946791444) (lf 15725791765) (lf 15725791765)) (lf 65399529))) (node (node (node (lf 10231303) (lf 200999) (lf 10231303) (lf 10231303)) (node (lf 5298136284355380230) (lf 12801166832656) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33333799064) (lf 14595931543616) (lf 33333799064) (lf 33333799064)) (node (lf 47645) (lf 16380510395452) (lf 47645) (lf 47645))) (node (node (lf 23257750155) (lf 211285) (lf 23257750155) (lf 23257750155)) (node (lf 6556273527833738) (lf 12528165338140) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 50165431) (lf 11291504691208) (lf 50165431) (lf 50165431)) (node (lf 16267907625) (lf 8174891796815914) (lf 16267907625) (lf 16267907625))) (node (node (lf 6203464102779016) (lf 13424765463576) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 14914706983) (lf 12803054269470) (lf 14914706983) (lf 14914706983)) (node (lf 14649955909) (lf 6204150601765900) (lf 14649955909) (lf 14649955909)) (lf 122545)) (node (node (lf 41760395) (lf 26221248570) (lf 41760395) (lf 41760395)) (node (lf 6556824359486610) (lf 12530315455534) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 45591) (lf 8596276678510612) (lf 45591) (lf 45591)) (lf 13378460767533116))) (node (node (node (lf 9808654857) (lf 201009) (lf 9808654857) (lf 9808654857)) (node (lf 8104935922943110) (lf 12389920552984) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684698779) (lf 12112903299080) (lf 25684698779) (lf 25684698779)) (node (lf 117411) (lf 8315216164049956) (lf 117411) (lf 117411))) (node (node (lf 10611335695) (lf 220075) (lf 10611335695) (lf 10611335695)) (node (lf 8200149541) (lf 23370685468) (lf 8200149541) (lf 8200149541)) (node (lf 100933) (lf 6203875186985992) (lf 100933) (lf 100933)) (node (lf 65393353) (lf 8175717235849264) (lf 65393353) (lf 65393353))) (node (node (lf 4974933052512019460) (lf 42762268) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25681548943) (lf 7048854174194728) (lf 25681548943) (lf 25681548943)) (node (lf 8318657665534092) (lf 5780426573490190) (lf 8318657665534092) (lf 8318657665534092)) (lf 31779381)) (node (node (lf 5155429569463331854) (lf 25200192) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 10844766129644580) (lf 14591908161582) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 126663) (lf 8386819711858708) (lf 126663) (lf 126663)) (lf 206083)))) (node (node (node (node (lf 83603) (lf 205077) (lf 83603) (lf 83603)) (node (lf 20003) (lf 10877012555792) (lf 20003) (lf 20003)) (node (lf 93751) (lf 17066620928052) (lf 93751) (lf 93751)) (node (lf 17071611154584) (lf 16240118650918) (lf 17071611154584) (lf 17071611154584))) (node (node (lf 7048439728771716) (lf 205119) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 44387977) (lf 6556270813797400) (lf 44387977) (lf 44387977)) (node (lf 17070645) (lf 14523474927652) (lf 17070645) (lf 17070645)) (node (lf 30722597) (lf 8598065532402724) (lf 30722597) (lf 30722597))) (node (node (lf 2285640201) (lf 209263) (lf 2285640201) (lf 2285640201)) (node (lf 25413638797) (lf 26868748316) (lf 25413638797) (lf 25413638797)) (node (lf 52792967) (lf 11014211902476) (lf 52792967) (lf 52792967)) (node (lf 12814616116631596) (lf 8598068753628220) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 40185479) (lf 26213924894) (lf 40185479) (lf 40185479)) (node (lf 6588486161) (lf 14041347037224) (lf 6588486161) (lf 6588486161)) (node (lf 53842577) (lf 6274244736994318) (lf 53842577) (lf 53842577)) (lf 65400551))) (node (node (node (lf 43324037) (lf 213279) (lf 43324037) (lf 43324037)) (node (lf 30781297317) (lf 7470651104317456) (lf 30781297317) (lf 30781297317)) (node (lf 48065193) (lf 14181197185082) (lf 48065193) (lf 48065193)) (node (lf 104091) (lf 15966582919216) (lf 104091) (lf 104091))) (node (node (lf 6047406603) (lf 211273) (lf 6047406603) (lf 6047406603)) (node (lf 14376787499) (lf 14176633782296) (lf 14376787499) (lf 14376787499)) (node (lf 8740695599) (lf 16383604743228) (lf 8740695599) (lf 8740695599)) (node (lf 31252071) (lf 6697285060158502) (lf 31252071) (lf 31252071))) (node (node (lf 42279567) (lf 219517) (lf 42279567) (lf 42279567)) (node (lf 6589009423) (lf 11978412153886) (lf 6589009423) (lf 6589009423)) (node (lf 52791945) (lf 16239308101644) (lf 52791945) (lf 52791945)) (lf 122575)) (node (node (lf 40185481) (lf 26218119214) (lf 40185481) (lf 40185481)) (node (lf 12186746441872) (lf 14591636570156) (lf 12186746441872) (lf 12186746441872)) (node (lf 6128983214008076308) (lf 12940775290900) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 128635))) (node (node (node (lf 43848327) (lf 208167) (lf 43848327) (lf 43848327)) (node (lf 24607806119) (lf 14175560040464) (lf 24607806119) (lf 24607806119)) (node (lf 8471737907) (lf 27674057792) (lf 8471737907) (lf 8471737907)) (node (lf 48719) (lf 16248977021032) (lf 48719) (lf 48719))) (node (node (lf 27560057477) (lf 221525) (lf 27560057477) (lf 27560057477)) (node (lf 8245948290253962) (lf 14177439071260) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 50163359) (lf 12940772145160) (lf 50163359) (lf 50163359)) (node (lf 12674634408824872) (lf 6697972791801898) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 39660179) (lf 26212335640) (lf 39660179) (lf 39660179)) (node (lf 23802500775) (lf 14177439088670) (lf 23802500775) (lf 23802500775)) (node (lf 53843653) (lf 6626775386841100) (lf 53843653) (lf 53843653)) (lf 119473)) (node (node (lf 12803069781130) (lf 25007276090) (lf 12803069781130) (lf 12803069781130)) (node (lf 8527424342803602) (lf 12805201753134) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 48663) (lf 8596414117465108) (lf 48663) (lf 48663)) (lf 65662142))) (node (node (node (lf 20573393543) (lf 207155) (lf 20573393543) (lf 20573393543)) (node (lf 14103629349) (lf 17062862796824) (lf 14103629349) (lf 14103629349)) (node (lf 6697975103968410) (lf 14521858017292) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 118435) (lf 6908253586874404) (lf 118435) (lf 118435))) (node (node (lf 10615537167) (lf 207203) (lf 10615537167) (lf 10615537167)) (node (lf 14645748269) (lf 12805997094940) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336935760900) (lf 8596412506852360) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8741766846058664) (lf 8316592164207664) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 28628560517) (lf 25183772) (lf 28628560517) (lf 28628560517)) (node (lf 32128196263) (lf 7190003980462120) (lf 32128196263) (lf 32128196263)) (node (lf 11758050531118094) (lf 11428945218574) (lf 11758050531118094) (lf 11758050531118094)) (lf 33484564181)) (node (node (lf 25677872783) (lf 14045667956808) (lf 25677872783) (lf 25677872783)) (node (lf 47539877) (lf 12531129150516) (lf 47539877) (lf 47539877)) (node (lf 111193) (lf 11429486808100) (lf 111193) (lf 111193)) (lf 220075))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d38c0a0ba8ef23288b79280cb5a28061070648251840cb5a7eb60ff36b8c1a03a8a2a29960fb1cb897e27560f73a08fc183ccf3e3718f7983bcbfa3de8dee2925d673ce8fbd683da0e75984fa73e60eb0838435826cc0e82660e71288851438d24243860e30b783cd2e5cb5a2e560df32b82da822a0db8118369835c3060be8045834c352833c3b210660cb3598d15831c3a224982da0f360c329c8bf982fcc6a31b890582eccae3088eea80960b720588b582ccb1608b60af04480fe011484f213911b234911a44ad27644a60ab2d389f22dc51174a191153a3ce8e829cf463d38d15456d15e45660a349091a1827c0e60db609b0b78369240c786240609726d9e852e5c3022e560932d88c85823c15e011608b0b689520f36087354848d820cc12331508f457908d447d25e447607f4789053497905181ecef67f84f373cf8f36345600f32e83a633191da4a18322264a00d804e01241e60773e28f8634560732d88f863b7606f32e8cc581ac6a677d60673e389b63f260632d68cb22e54b8f2d68b95280ca022e3605f7219c4a1a69c29816d1567f283e5815cb5a2e351eb47b91e9814c2c21eb604f0e8891a0f3604b0f3a047419904d810c39e0c89fbe0f8603f7a5836980ec3227fe60373e389b63ef6033270a02f3a08fc504fc34e28f8bf904ec13a003813d7f4cdda7f44e933a38e92345602b3c08f0e34560270b79fdb2d39fd9808cd4a3c956e779b8786422890247b91355b8d6e25b9601f1e19e15806ce72805ce7634560134a191d9803d07a0f8600b0eb82061025fe33038b4e7f8600747b9155800ce1a16d56e33f596e17e9c9ae7e95fff0e98f82330832e1e1898e234912a49d907e0f8527349d92717feccc225e83a60f85ff71e187f17fcc19203999897fbd1b2460d2764605feb49791b57f9c81a25a5fe32de836a7f7d1b249d904d7f6cb7a46d925e41a83cd7f5cd863ee5fd33ce8dc63458f8a39c8fb97f3cb5a3c28e223455fcb47b9089419d2764195fc741e92864515fc30e79e8a7efc3ce7eed07a4a190617edcc163315fb30eb840d11ac07211a5faf32c8a022e45fab3688d9e2fe5fa73e39f873d48fbd7d1c44e3689f457aec44e7ae886e2fe8da27e15ebb11384e222a8f3e7ae42cb3408d060b287b97e8c0860745f9f34d8e3d7e6c596345505b47b90597e5c15a0705f4b3589f4929acd4e29a8dfd7e4d09649a90ee1d35f8f114815a18b85b948cc26607050b342c925648c8e617ddce1a056863216e5f1f7c790957d6c16a32141d71159f59073c1ce00481d57bccd9a3899ef213b50cb3588f1d42ace0e1a9814e161446702b869610e90aa12c8cca33484667dd9f8942ac43a42a90ae499926a42490ca1198cce7e2c14e1a585857e1c0d21395f6b0589f697e0ccd238f5f7f2768ab227f5f7b17089697ddd0c64245f7300382217dbc4562008ed21ed517347591717dac6c616d5f677c590912b2caca2ba8c857d8c9da2db89f97d5c6720539f557d7c45633c8d0213b80261ef568b25e89725a25f5b008803213b8cf61ef5f5710e85c61605f530258b8a0c55f4f3918d157d2cb8a3ca5f4703484e97aecda22fe52530259eb93fecffa494520f495920d7d0c3ba0ed8045404d26a40450cf4338fe67b44fdf3f780097cfc68a1d25f3b38a8c857cdd25648847577bf87557ccc9da34e8b6e27f4adf112809220a84992b1cade2b18c8543ec8127ca505f49990f9400d0024174a232788a217cbc0d22fe524b45b92364925f2b112808a19284897c9c0c61395f234049f1f49a90ed7c6c4de138802233c85bd48acffa48a5f1749990a97c4c14a2ac9ed61625f0f112809a35a84957c2caaa4868e3d3f9cfe642c52033368ffa4805f0727980ca2c88d962925f031d29eff42a926643a5efb49a90c9491cefa43e92664915ef7278809a35a8a19410c9e20268d6a2874ff33fc9041431d2664315ef300885b5407d1d64075eef4059eeb49591697b9c44a0268d6a1245ee3488909b49590997b7ce2e05b85b97b6c2c23b488e61ee5ed738f90c649992197b4c44202b869612c42334a1907908bc22e00882317b3c0aa35e84b167ac16e32159e30588e1a16f518b490918966ac50613d99e1667d99e66a87d267a599f1f687d66674a83056861e0704a6b2a08a6a2fe5ecb38a85b57b1cf963e48d157b0de921069ebf0eb80457aec9e22e28d62288551319a81ea5444e233888e1e321551354081f25445eb74778dc349d91b136fcdc23328dbd7acd1b649790697abd06649d91dd7aaca9a2ae5ea7704854a71e51a7697854a69a4fb32fe8fb23214fff3ff91a57a8cf8e3f05e9f3e38eda1ee5e9b38985bd7a5d07a4a19049240c3a224988d123fc90232088fd7a4c3460ea84197a3c70213b5e8b330839e79d5e870ec840d7a0c97279fc78621341272fb8bda0498a9579ec78624587f179dc98279b5e730e6811a22a5e6f0cb83e179accba32f98e5057c1560578c85799c43a11a5e6302181c5) (ReplayFast.packedGroup 6 0x5df81925d8998a3d08a724a18bf97b3c4360d8d5de32ba16e5b895362d1977203b9782852977e478976241488860d882da5d65eb330a9eb22e45e8f01e80822e459ab0308bf94a1c31e5da52770d2804549acab62be919646352673bf9fcd497ccbe7cd525b34c9f11495cca27f65243330a04148fcca28095237305a00d48bccae822521f35d8e61485ccba820446b350846947fc4527c651fb10f9f8947dcd327df51ef1149ef1475c50266a480b2029ed9457c50a7b343e733083e512bc43e12b47971139e8d111c4461e5479b111879912cc43e12c44bb10f84b9161c44216145831108581162c44216249f727689f527ec9da27e49ff27689fd11cc43a11c4aff32f8afd2decb4e2de4b732d38b712dfcb4e2df43ef33083ed0f7ccc20f743eb33083e92c2ccbe2c24b0732f8b052beccbe2be4b0332f8b0111bc43a11b446310e8461444d15e4444c6347b8c6102cd1ee02c507347b90713f8d2563f8500b495900945ed26a45e516749a9165425d26a42551d349a921d40bd24240b50c349090c13fdd25e3fd51cf4979259442d25e442500749d9005464d276464510749d910540dd28640d42bb4a182b9449d28644950db4a190d9450d14248f51cb450921545dd14245d4a334758a31409d1d6409500f475900d44fd23644f503f48d903d336d2663364fdf4998fdd471d26648b513b4999139336d1f633651c347f8cd945ed1fa3364c634748c6140dd1ca31850074738c612f3d1c62f34ff74708bcd28cd17a28c42bb40d82b902cd00602c400b3fd80093facfea0024fe33f8800912dc43e12d61570cb83e333083e1852cc1681b60d323a85b234085ae00c87b9280cc2632c8a0181fc33a1035e773309e7581ccc368556053115a0517ccc06e7cc50ab11090a97dac4527da5f271139f25678c4526785ecb1149ec97a7c4567a75e9b1149e99126c44a12644971128495285c9e22854a1f2788a1d3b7cb623b742cf2d982cd123c44a12344931128491122c44a12244eb11384e913bc44e13b45af11485ad139c44e13944e311384e1137c44e1374b9f2d68b9d2e4cb5a2e44b9b2d68b992a9c9ea2a94a1b2788a19292c9e629245bf11485bd16cc45216c45bb11485b916dc45216d47bb11587b91efc4561ef47b711587b51ebc4561eb47b311587b126ac9aa8345fd73d1a0717ddc4527dd5edf1149edd7ede1760da5faf28e8bf97cdc3de3168afd5dfc3265dacc1632e836e81f9fb55d3cdee3de56e701d812959ac2a204e53570c98851468cf4e7f54cc73628dfd28de16e3cea16e227975a25488925d8896a5e08cba4d596e228d833a0de966a5b9976a3e38fba8528e765d384e27cd4a3785b889e5d688925d88cc65e08cba46d8c2a2d69fae59a839e5b9976a3e38fba8528bfa5df8e5e5d38a2628d90865de924207f91a22c15faf85b889e5d6895225a889233191b630a8b5a5b8a17e2fe83820e3841e7d19fae52181ce5dd819237ba1936639aaa1429ad5331d7825dca19285b889e5d68952224976225a8cba46d8c2a2d68cae865966a5b9976a3048cc5865c37a0e388925d8889e5b8841e52180ea3cea0325d39eba12899f1864e16e227975a25488925d8896a32e91b630a8b5a85f966a5b9976a3048cae331cf3a33156e70e78f8226396e5863d12a41f617f2249762227833a85fa1833cea03185fd6e25d39eba7cdc4a270c5e6f1e19d795dfccc279b896e75951b785ba1825df97827cd953637b8c3246d61770c9976146dc2de3008b4e32b8f3a3de8ee27f88b7a0c991b65d8925e7e9906a86297697cde16e5dfa1765e0516b38f9f3645a61773008f3a227a17e5d6a1760e783a259aa0365da618b32b83a224d83cd860e1825df51b346c92764138361861cef685d518328a9eaa298918246461835dc978286096e203ba16e0b78c0632b8f3a331976a0e88936812618354d97825dca16e32b8f3a85f889e5d689523018cc67f683a25da4cc732e8f8e7e9a14a3ee8fbe5d8974e39f89b65de966a07f839e0cb8cc680483dd85fcef6227975985ec206082804585dccae2549fd985cc33a825616f5e18fce5e0604b812836185ac816229616733083220f8616332882de8136087112a0857acc2d20d8518749791852ddcb4e0b7a04e7ac8b75801cc1e0db508b422a006275615f84f89d5816c72e32fa05941dd15e41d615b03b8ca20b78362811a04d41ed07a4a1874645189d5855c33a107811e0e6605b07fa05983dc9c283d5f8726f9f8545fd19645f61532d38b75853c1920f4614b26c8fbd851cca2850c2de7f8613f4199149816e05a275613b46590297f6c2ea7f661370ba83cd84cd08244788513fbc00a4758fed84bc3220da612b038836d849ccc22659e6d848cbf20e651bb47b91b940cd15e40c51974a19195800c0760704373114a0010d8c3722eb8361847cf7a81c9fd1846cc5e31183cd845d05245361133258cba2a6a10640a902e4a1924246591e62bf8ba6331610f2eb8baa214610b)) (q (ReplayFast.packedGroup 6 0x74a9ad617c9ded6a7e38e6b085ee6a7638f18185fa7405c9339f8b4970bdc0a70b84fe724638b0e183118d8e38a8d89ab21779a918d8c5ea8d8638b6b69d2e1769dc98e1e386178860673b63876ae85d66a861473b8a1458e0c4fe1419cf58dfcada073637b00a802e8295cfb73ea37a74e85fe748637b17b85f678d5cfb73e9dfe1829de58ddcd5e1245a5b01a80720189a59871cc02871637340c91f18dbc6ea138431b30083198dac9264955113359848d3bccef2444636769985d669763631839ce1894e25241f635f7ab83d1870d066870511384282ea46f91121fd635b1b2a35738985b18d4c5de6e2634f1429cc58d2c54e122634760f989e1e198718b1c326305a2c51e5cd5e12343d736687950f2c3ca31283d58d0cb02310cc4281b633f3f08fc63d3a0758cec08e8cdc15207163334848db98cbcb4a8cacb163b06327113844a15b63230248b9d8c7c0920268b918c6c4ee3d38d9a3f2631725583d1314d086828908233081ee28a8ff63148afd8c4ce967a8436b3088369025e0560258b8d3b6c7b23b68ed63ef630f3c78d622e4409702583098c2ce823f18fc22f68f4e31a8b922e38d6281d63077ea84ed093c1920936103309a1018c0c67e71062ff021808e2e45ebf8b69ebd8bede4e2969e4585ecd4615b5ebf85e84138b68416104834e7af62f78298fc58bcc11604080458bbc15208a4e8f3ef8e8e3f062eb36ea2e747290a58b8c3b210462df2f78bf22a5603f8b7a03e1f487ca70362df6de9c8e1f79c09852e0128525fff24a9ffd8b6c3aa0d1840d8b5e1fe27d5f130ea9f118b4cd2a7df62cf36e80f68b2d00e4845edb1d68d367b690f18b1c2da325a0db836a0c58b0c07607162bf2a68b018aec2ea6fc62b711fa0a57f8c2e67f862b331e8fc15a9c3265a954ff0b994fd443c2de303839e44362af0cb8a2a265a2418aac3260c895ad8a9c20e10562a33a08ec1299ccbe28a8a65850cca20c9a1418a7c39e859629b30880e67f6607b0b9a079890c1fe89083ed80fdb7e1f19b697f8cc9e7f8510f0cba03e85547f32de910e1fc62974439ff58a2e28a8a6a29676a86066ab629b17185f217b9ab18a5c5d61769abd8a2e28a73d9a8e1789cdd8a2e28a6a285fa738629317185f617b9dc98a3c5d61779df18a2c5ce1729a910afc2be0d6628735984998a0cb3a04b627f0c8a03e8594a87039976929bca8629b8bf989ecd8e3628bf989bcc023038c06564626b1e194a9899e26e89987ce89a62770c9836989bdcb289b9c99854c9f2854627307ba2595a9c3225a9607b327a079160c14e19c858189bc7c6708626b1f89c09899dc8e1f59c0d898c6320dc51bb1678d15443d1ba443520348090a57fdc92a7fd5efb7be90ed897c3a232b89360f4625b68f99920929b05895c2da0da625341983d141cd07244d431b804a22d0c4c31a005831181ec32681e624f004812d892c08a07062470878b25890e0262c1623f05685b588ec0be5b962378068fb988cce827a8622f322a06d88acd8681d62272fd8419133c4ce011622326581ea0fa621f81d8fb9886c3a6885c9920f962130228499883cd563848d15470d1c245c89f5882cf8e24161b707ba1b62c0620707b824d880c1ee0f761ff45d90a587ecd5a28661f73cb8f6187ccbf63ef61e33ee8fbe397896e8788b0587bc39e0f861eb2928bf9879cf8240d61e346a908e0f961bf86f83dd877c2320f961db33d8f1d875c15207057873e38fc9041c1060cf83995e0c39e0f34a372a690350d8d7820d88fce5e188a228d421b28a8af9085c21608680451e5c0c61e555df804a06d28dca3657761d33ce8fb937acdea34561cf35a8a21479e0a247961c78718b79872e152871cdc2870d1de81b61bf2f18afd86ec98e0e9a15586dcc5a0f761b32fb8b2586bc9be10361ab0238a19869c15207261a30d98b79867d186298619b32782e63bd8b79865cc7a2bb617f3098f0a281a05585dcf5226f8fc985bc0b604b609b04ba08b0098309820cf8e3ef60433ef8fba25b8e5e0fa8b02809e0a2421600f02181c1462cf4a1e78edd168c5a22424a672f3918a2995fef00c83097f7dfee2dc4e234658b052c7ce222c78aa57f6c3260db527728a8afd0d5c35649d5fcf0c8839e0f75fb72969ca57e2cc7e2c94f2b38d8fad3c8cf2a3398f217dfde667c787597cdca9a2bf5f1b3168afd0d8e16e0d897817c4c3460b35ef336684ed7b6d09a7995ecf0768afd7accd4e28643677f783655decfde40e55370268d6a1264afb2a68af946dcc96852436357791b654d8c96305a14a47890520d857778158b8e0c18a190d8c36254d888e7ed5773815809628651b70d895360b691b55d8c326826575b328a14a4789487414a0994a1ce363b051b72269759285cd4e2854fe33f890150d8dece5b895360d8948603895de32b91b62d6a16e30a92865dc813a5d89776073819266257633078cb22ca97825dea14a28a91e2461905229889ee7ac528752180e22ce97825dd81ce) (ReplayFast.packedGroup 6 0x27165bf840882628065bb0cb83ed863e18e23564f793d91d996dc8d6076849e15c870d96cc05611b65af32a81960f457ab26197a92e7cf16282ca0a2e74f073c18edd96acc6244d65a706383d1968c0c6088619f86791e1967cd1639085a72a885a638c657b3a0a579877e1de451659b2c38bf9432cb924328b8d965c58e19665930e78322308a0dd961ce7e961658f25e89825fd5faf27c8c0a3268b715f9ce7e3a097e53d5cf567eb658b189a501961cf5226b9785552c1ee552658338b8aa5937c1ee2a68ca633083a625e8f820f9a4de41f8bba401657f2f98fb988cc9b288c657b3d489ba3f265773d489ba80b64df330a4dd95ccf523ee64df2a681ee93783de2ec900641f656f3a0870d95aca9a4b765675bc87265b844c3130856d958ca6e37f4afb2a6919640d8bb22be655f2c582ad956ce4e3598659955c08a93f61db337a1d9954ccea3428f1d953dfaa13a654b0549529951cb2e089552b02d822150dd52a03a9435873c09a87365433a78fb994fc81e94ec09212559e31bb99e194dc15208865330b087b9797c4de13880ce7ea5e0f7979e0e17b9d4994bc16e16f652b38685b9949c44a11486517acca7a7ac6523357849528fca3e0438a95947cce23408f1d946c0b604a646b359863a91a6517358808e28865130c8a201943cf523f160432a6a0414c7ccc24c7650b38685b1941cd5e126650305681c993fcd6612563331638709277c9de8cc6167264a16593eca3a36964f744988d5724dc923b044cf1c584ce1c464f30f781da2c964ef02f813193acd663c759eb3e399ea24264e707a83e515dc5762355e8f7a38399938c00e0048221937ca9a07b83de809e0262bf64db3738de281d64d77419fda76c64d33bb8eea60664cf2798b5e2fe64cb06b81b601164c72f48bea0e664c33388cf237f5e070cd82cd73fddea73f860a78164bf6f89e2e2db9e3d848cbd684861e702d807604c52df2d38c9a40152db4b792da0115fdf7f78a5d4c7c3a6879531b4c6931e01164bb0cf810a0e6628f3d48f461ed6153326a1517e0c5067e05fe33bd9fe1853ccaa85362570c9a255888cc2284a61f7308a1f5871cc8a8715fdb171a28d5e0c32e8884b573089fd928ccc965e042bb2d582b9277c9de28c623b14ea2398dbcd9a8db487703388758d3c15a8d3634b01fa34986bc35286b619b303a19911ac43a11a51f701991f547bc6ea47b480b1158809872cc02322a1c992dc7a67f564b33d38f4681da01a3f04b1f32181662c7526b2a6926992bca9a49d64ab3f58fce4fe5cd32d789e630e8f3a2fe5a133f593e167dc01e33a99d31538491475d9d268491d6734850e67d64a72d789e63dc8f662fe64a3116a362182a385927c8f232164938e3865575bcf529245a136749a1274084fa75b635f322a35e88b649b30a8b91925cc3a2d789e63d0a4930d08bf9923c9260e883cd7abd1b67aba0c50c6c31a0f85b7b24e9b79922c9b610a611b1e19c8d6dec2ea3289fc137adb7a1f59b69317d06649ca11a3eb48cf26ca081232c8ce31788c9375cdd637a523f303923d8ebc162389a3ad921c00e004823591dc5ae16c801291d6263056a2617bfcede345515f02b9efd10fc43e457623b0a2a239920c0be04a647f33c85b591ee2e636d6377022a37591dcce2124647305685ad91bcd5291ac08a1246467218a46336484e11e6ceca1e661670e9a165917cd52157807e1246437151a435916d1c64816457428900e03c645340390a1913cebe3de644b36684e9911cd9213a644302f80b61c344cf16484cd90fc7fa21e643b3b282b6111643736480be13a6433382858590bcd9a13849071ff890590ac0c613757cf5f381ee52364273818e3d908c0be139641f02f84dd906cd9213964170908759904c0a603d566307c81ea598640f43c909a118640b7d9a3e9901cc12628640309f842d8ffc0aa8f963fb02a84b58fdca8e04c5f574319f557e7ce067e763f338385858fbcd7636e63eb02b86b28f9cd8212c63e305482258f7c1627a663db324a06d88bcc0288b63d724d97118f4c4b28f3cdba2f2d1ca42f484b3669f25118c06211848472128bca21163cb30c8c3a04d63c705886e616d63c301989f67bb819d8efc05679963bb7b88e3d8bacd7634aa2ea8edc0627994a7f29f9ef58ecce0e19d874e7be85857e0c0ae7e063af1bd85b57c8c74e7c881a17e0cd7a7bfc67e1d39efe12c4ccb3329f818eacf822638cae0e7a15641f906644a92720f488d617a8fad21dcbf63ee8fbe36686fe21d84ed8e9ced21ed633701d825e8cd61f362196c682589b687c63a33518d563de639f031a3198e6cba62f1a06e80483e13d8cf2e36b8f618e5cc2e04482fe0e663936af9cf61839df18e3c5b216f815a199634f189808a0745f73006803607059d37dc8512141851a6745f737dc851613f99ed7dce34e6755acb74386066b25daf7dc81c573adcea7719d2a1719ded73addae17285ee73a5daf74085d676b5ac3389a23d6a7da9e))) (q (q (ReplayFast.packedGroup 6 0x47876a9308dfe9b6870e3468d462379f8e405da5245d800a4c39c226a19a5a17c84f64059c3d696da5a11b85f27e4530f69d9c126c49cba70e85f236084f6457400b6948f9a7069c9672d9b8a70f9b1a69f82b602b800945ddc8a3e69c812a4c02200481311f9c8660608f6a362856a2a48d463ad870e1148e1a22c88aa0e1838e45d818634589b27dd87e692a934d45dc62a91747e706187e234592f64c28fda4c347e31f89b766da84f66db47e31f89c0e0f19a5d1f8c7de0f19a6a13d9a611f7dc7213d9c311f3c7ce1f791761f887c66f747cf1f387e674d87da74447e71f287e674747cf6e69b9e1f39bad45dc7de6f487d66fc47df1fa87de1f49e2145bc02200481292a4c8663da856a22c8a9221981823da8d8a15a83862a3a4c237f8ce63548d4a26c88aa20e87be009803200581321da866616e870d3b5cd3611c90924318e0a47e4ecf8d8a38618485e66a24a932198f6a15a88b20e18a8e01d88663da8d8a15a8dfe3398d5235289b222a828e20e813200987bd061cece3b58839060c86e90d417f0e58a9204e400b1fa8b6e10e8d3a276818211c817e0028fea45d903e7cc81960bc417f05f818645b82f1060cb6e276909242790a23f7903e45c82f20609f319bbc2b60bb44473b284459bacd3e1fa806a11b6453016a45203d66e70d4a6969b8cc8210666df07f832e0fa66db3538dfd827cc1e82766d702da2ed9b4c3aa10251b30b991b286661bf46582320e7a1bd809c1fe26183e68e6a02545bd16e27f66cf21587ad89ad4b289a94a19b2ca3a2a566c7358a1a9814c02600c82290b1c7ae81482c60e656433228c8e32596418aecef68ae645391484699b0c16216f66bf8dc8251959e5661cb873a5d466bb26d83b28209ea22fda3ae1066523948865e12266b701fa687354849594ec16216b63932d98b5a0c55e8f30b82fe7a3638b3b487b18c6c3a60cb898e0fb61c33298192870a25d20dc83694e630f349843e27d916642b610b158838e04a5f2384282ea46f90760f257378e49735735cb1e889434f8c6a39e0d384192e5cc2e2e54e2b0ea9e05248ce2a16e445f24887861179d116d1cc2e32ca30e818502312886b9407cf269268f1d405c56a34c8ab201990163818e3e48892264269eea40791f606881aa2da81466c984721f082ea8e29af1405cd322ac80666d190164089eea1f091f627d8ef6293a68676950234059022426922a11c8e3e3819cd5768c82293f5ba720484896d1dda26d180666a6cab205181a1696dc067c89c19694da5a6e99a5201b9a996e9c05e0199ba58e4e6b68e485ee17c9ad98e4e6b66b186068e466b7182860e17d9abd5cde6b65cd9a8e184a3915cdc5fe5cd66b77419aa217e9d2d7c8dc1e6be9c12697868e05186022ac9f219acdfaa87a49a726988ad9abce2a16c66ab1d78e923b066a70b692419a8ccbe3238a3584eca9a07c8b0284ea1059a7cb5a2d88f259a6d5de5e060e73cba0e59a5cf523f266937e98f5216f8e2a3ee4c5731583ed9a3df1a8d0a4bb476a4b99a2cf8e3ee66873db8d4a8768dfd99dc86299d66830138d1e2aca67f29689f599ec8ea7a6650718aa50599dc6fa14a84dd99cc7ae1ec802633d84ed8dac3a28da4e2f38b85b5987c2de89f652f0b7924193cc31e2fca4f1379c8924e54dd33798dd281d64bb0fa83e62eba61d86dd19608ca1b58d0d0868d0a0a22e98b053d8cc1a3d86153301a151879c25e8795f5f30da4b921cce2e94b41d721c86e223a81d67d785bd83be0f283b4c5f32b8c5d8eac9568ea666f0c9a0dd868cc0e868525b110925986ce1b23f14c4330481ee3104aa32a88e31203c80e99aced23c9589b3bd98995fac1ee07a97e9999cf8e8744c4328a8c41998c1fe312665f0b9a1c5497c1ee304921628a91da3109196497665b26c9785995ce8287457371809a9151fd47e0399735282e2862828499994c5f65b8664f3ce8f7a37c88a5992d6ea07f9725991cc2a818664303b977d7c6d19608c81ee2f1c3ea0f98bc67c64dcb3778dc998fc992610663b1cc8255372cdca345516f40f916d98dc7421d196e198ce4da3928ec1035cbee035662f459920986dc1ee86d8bc62c162170e9a21598ac0e60954c43421823282891da3108afd312cfba3ef8e5e25ba3420f98c4a316a06e4798b01989cc8e81b91da08c919686f6623323a06d824cd167b1a091987cc4a81b61bf2a681ee86f61f736aa1f58d0d08608ca0a2476a341885c1ea885661b1daa2a1823cbea0cfa08d985c9960e7a155984dfd680645a37d085a2011660f0b78b79982c01a00f8309981c92e96b660392c8fbd97fc5de71465fb0158d3611b65f71bb825e19465f31839c815eac9825ea4a1f35a8a1d97bd14242f5ecf7b382ad97ac5028ff65e708c9ff9978c45611488fd977c94296b65db0b4a189975ce521dd8665298ca2a29865d326c9ea1973c0c613a65cb3eea4b680660e70cb899683961330cb899684984a284c65c71dd8361970cfbe3ee8e82) (ReplayFast.packedGroup 6 0x64785f634d85de1839c4a699879a66d80760a285621df866a29d871a04c813a87980a203080be0e183962fe9c268d4806a0029cbe13f8d7a12c8bca42b8f5a425846e1f087d222a885e713400b3aa80091c6c076712828a170871a0704a7702e837e04a471b2939c4a158828a170877e19a991e008815245b8b2e6c0837e0e183961c69cbe8f49c269539faa21ba3022fe471b3aa8a760608bfa127800b00287198f4c4fe35e80ae8f45fe700881c17dec076730ca92070479b1708e3671885f6177a7729dda3527f99cc21faa6ea424905e7de87fa713879a22e89657dece367de9c611e6c2b61e667771708e369dd9c619dce7729ddc81625a677314584fa0609c5d48cc15248c676f1709112359a2129db854a9d0676f152a73d9d7e75e69b9a661799a7d97fdc0270685e67035cc371a85de730591f64785de64e63538d49b7172fdc5e1779cbd718dc62182a5fd718dc621759ca99dacd7a2f259d301f99d1020c08287e67679d99c021819c519d9c5e21769c0d9d8c54a7b954d75358fd652e675f9d79c621789ca99d7c61217a9c519d6cfba3a0877d9d5c5ce714675369b85ca699674f9d29c4a69a85da70185e271c85c220489699d2c5c2073674720ba2859d0e74218085ea712674371885ce720673f69a9a7e1749a659cee116275627f25e83a689f67371b4a5a12f1d19a41f8bc587fe1fe11a67139c4a1518c8c09a8c8673386b8c827e1617786b8c8285d672f10d842e0cea0cd443c982443524332882de25e891a490672b4688dfd9c9ca2a2c1672331ca1d1847cf3a847671f30ea71b3ce9c223de451f128851d9c5c9421c989d59c4d1ae46582199c3cf3a82060df0c8839e837660f3de8dd622962b3328a60d881cf122e361b38aca1b186fc19286f902a881670b3c4a6459c1c02207167033cea0359bfc23287b66fb1cb89d59bde15e0f46317063a3159bcc60268b66df3bf8f0a3a464e7261a4e57f1c9d67f1a03989fc2e689f548752190698cecad28ce4837359883599fcd2699f66db0ec8f8e26d890947edf164319ed233491f92f2c4b22f28db5979c9c20878fca31e8c822c98bf210665b31cc9021958e28a1948361934c456114890d1eecb621ee57ab0ce8409314cf2e0cb898e30681ee0e98c520fb416705982295b6ceee3bd96d95a6da6a08f99b959ecd021ef56775ea967a5a6897659d567b25c897e59e41a77bb81a58f0ca5a8f0643727c98a90cfc33e66a57ab25e97a9902c4ea0df9fa98e1c5ea737636393498ca3bd98218c0ca720308a49890cd3e96c622711384521c3619f5ee967e26397ad823c336823613739fa1d184ccdaa3de60eb7e9a6ae8d58fb9836c21a3048c8e42360872d09eb1099c29209984097f6e0868a49fda76a608773d9d2e1749ce17e4ceaa70843af0eb8409154c552821411f03f811e0dfa1e97e3c93a0e7a1867d78bae97990617d7cca284d5ebb107a171747cea67085cbb0e4837a2fe5cb718da34921ade5e21a9eb9537cd36183a3b5399c68239954c353794c1725c4a27615c873cba13171bcee23eb5c5719b8851315ca2a890492f3158afd15dc3a224b8575711cf8224d83a2234508f479a06d2c2cbc22c24c57330919e46a8ff64238c55034c0d21395c3b25f89d67f1a6dd708dfd23e1a1d1537cfd65375bdf15c86596ebe2263f25b9b0b6a0d9422d08a8555b233928d15696cc1228aa19e81b558f0d494cf103a0ea10651c327691c151fc74a43c8fe68fa50cf43391f950dcf3a3f1524b1b98d927c95247491947e03b80e2533524750d958d43fcb6e7d8924a3be4a6f2f7886a45d48bf0a681cd11cc7d21f69c21111c44672788be2319c51060cebe060444722f88c271541830609a5a6dd9c2a11c844629b8d923548dfe13a9f5e22c4a6f3548d921118dfe648886a29b444736499223d68f6e3dd9c8a45d883e216888671b9f0e1f682b63b29c7a1118d3a2db924511cdc2a36499226dd81826969c0601a90fe3db8f767228d3e1fa917620f885a2219c6e0ad8446417909211c8f9e170896a71c51777d184ea0338bf943fdb767019c2a364818269690fe13a917622c50ff364992220f886a2168a6a71b9c7a43f9c8a352a56143fcd420ad87d201a8b6e11190fe41791724249f3227e84722938e3a37f8d4672051777d78dfe3528d4645d41836968bda2fd8f6a6c8886e060839a22c5b233af9c291b7dee211c400b1b686de0025a5b159854270a5a531289afd5bde4aa4c3d3f23f49425405d0165fc8fd25f550173f58ed73f397d9362d6f63f396f1219e40a11b47e71f99c868c09b1d1f9c7e61a386b270a47e76c186826bf400b2a3930e1f988663da856a22a87fa20688121f088b20e383860608d8a9308dfe9b68a923468d4626c800a01d9f8e1c3875e070400b3b5800a6a14ed7694866a40586c20029cc271a9b227089c461838ed5405d17640582426c68f9a6c8530f15a8f6a06088661f988b20e1838e22a87c2204881a1fe866a362823a)) (q (ReplayFast.packedGroup 6 0x223976627795e1282cee20d8889a5d7893e22397664d6935e257976e1e18a0a5e48a1f0b9a2968664a0b223889a19a8f0a3bfa01a1eca1d2787a6ae76e869a19d9d7a14d9ddd277c32624f896e32ba6a659b89b65db8f821e183a26e68baa21348bf3c2886f3bfa019217c36220acfd654e479b45689d51e4c3621a7cfd63f4979515ed752154cfd60d8454f0298a5a03da2ca36f40fb5ba8fd65bc40532b49eb1002c0fa01485ea17485e60028e36170854e97f9ca29d89c71153c54e1549a764699ee5154c8128849f2a35a9ea5153dc066979c1214ec29a2b481cd12dcbfa21ba54d11bcd7636e92067c5869a10f40fb01485ea174800a170846e03e84b6204853a69a991e71f453b204854a1549f2a69e44b77018ebe70540fb11b805217a85d200285c203e8a4e29684b6204853a7ca848a01f998914ec54a15344b77019a5e66b829a1589f790accc2e81540fb11b805217a85d2002853a03e9c0643e9a6903ec53a11b82b243e805211b853a0ac80fa19a8d3217a8e0a38d85c2204a76e1229cb66a180926629a4e28791627c591c610f9a621b5921e6a040fb17a85c203e90fa204848a72d848e003998a33784e6698844314284b503ec57a17a8e0a174844217090fa1df869e6988d7a1a5869a68f8272662805a14280f91a7c69e69c879268f86a63ab9a811e4c86290a469f1a486a21a79a626a0884a68f42b301485ea00285c269782b222f471b218a42d0acc00a01485ea69782b26ff8d322aa871a19a86d6707879227d805a01b99ae6da838688e479338284bb12e91611c6c05200285ea697829a170853a1df44bb471921d0acc05217a8e0a17484420028d7a1c682b266b850a1e684b67b4857a1a680f90acc71a35e800a01485ea697853a36a846e34c8e0a170828a01d877e19a885e6be81ce0708aaa45b82b20e19b690acc0ae053849e276844247089f63b191627c58fde7b484ba0ac82b670b883e1fe87b51c6c00a01485ea697853a170804a016806e66b9b6a0a281c20e1916d14ec052002853a016871a1e4856266b4793152871b1749c06153c55666e453b01485d2002853a35e882a152800a14e8d7a153453b01485d2002853a1e4871a20adc0614a9c291c6c54a002853a1e4854f14d9bfd14ec4f21e68d3201485ea00285c27b4854e4829212459900e27d8aaa1c6853a02980f608e882a14981ce697482b0739a611c6c4f201485d20029c0670aa74e14b823a90499b9153c4f21c6453b14e99b214999ad14ec53a1539bfd1e6cd328f3479313c879a12d805217a85d200285c21e4882a1539a5e6be885f01d828a875482b1709c0669a9b0601f885d1e6c4f234c805217a8e0a174844200285c215e86961a680fa1e48dba482916627d8aaa1e6a74e0a39a691e6c54e6979afa01d828a869479317099ae66e998a66482bb022923103ecd3227680aa1c6920648292127c58cda3f79166403a3fa2d4a67e27e80fa03d83261e48f322ab8c0e0b5825240a902e46582ba2c08c4e2778bcd1c6cd3236e446f01485d2179800a38da5fe71c854a11b44b735e8a5a34ca3ce10f446f38d800a97fa75e022805217985d271c8d32170848a91ba46a1f09ca672c846e6df806e1ff9c8e3b284b62938f5e43f44b73d78eca01b8b6e34c84b63be8a5a49399be3fc828a9bb835e04e44b701b8d3228790fe45c8cd64848db111bc5c20228ae1014c00a38d85c270080529d79c5217f9c4a1528a09014c82a7168d3211b800a7008e3617088129db84b6155854a15699b69d09c5e014a73e1c6879912ddc6a2048d32293848a7ca848e0038016024807e6998cde3398d526dc99b62ac9c5e2db8a1e4589f1641784b671a8d2e1429c2613a883e216a43a7134d2f5bf8a025c0471b4829b720228719287c06e7d8482b0029c0202685c235a849a7b9854a2049c4a17f9c5111bc00a700882a152846d1c6d166287446f20a800a7008e36170846e717855291b871911bc00a70085c211b80922b8c81e122446f11b99b60029c021709ee67168a5a20a8e366dc8a0a9d79a662aca6824589f166e9801620491121239c6a3398b6e2b884b71f69c4e1ed883e2169c2602a8d7a14284b52b8d82a6098adf32ca321282c08a91a848a71a88123ea9c5120ac00a7008e36170a742712a73e17f808a7149ba6170800a7008e369d0a73e0229c4a17f9c529d19c6a34b846e66d8a0a2b7882a3548d6a7179c5a72f8a1f0168a5a27ea67e2da8aaa0c580327e84a0b170800a7008e369d0a73e0229c4a17f9c5211b99b66dc80527169ef62878ae22048a09014c5c20029c0238da7429cf808a71285fe714a74671a8d2e0149cbf45c92121e6591f354a2111e6c4f214a855a7099c5e35e8a5a36e405301485c20029c0238da7429cf808a71285fe714a74671a8d2e7d88a5a1569c5d11bc00a700846e71285fe71485561e6485f097a1d51e6c5c201f9ba511bc00a70085c201f8e368d2854e11b871b204a75d11bc28a730400b38d85c2) (ReplayFast.packedGroup 6 0x26f9f860d4a6e1647c1f298e53771c082292ece6624dd4b3f2cf8bb24af93f24bd998a2789a8646d9eae30a91de4e190663c4991d6a1d3e20b791b64779066862591f9768b993b3cc123f74bc7147a4a23b34b3f2ec93da2f18b3e4a49b6a4fc8c3a27889e62638c424f28dee2ce8a964f492f6036a1bd2f1cbb26474ba33238a9a32f83a607b8bc69898ba240155df577a1ed2cfcbb22cf598b3248cae4c24b3f4fc9a864f48b3e4f28c123d0932a32495de6625a874fc9a864fc8c122d193c96a1da866dacf424ca5a8798891da08c998b86e991f9259399502c326501c2de521a1894c7cf3a9704bb3662991e3f58bb222e93da2788b5e27992ca30e940a2a68f3a75b93a6247a4de329929a2d194069708c6a2ad9416926930a0b49fc12adcca62d389f2301931e46391ae2ad8f9a2dc540b3f5940a662991e3f5930a2468bb24b283a625e93da2d0929a07b83e608c9146228934e1d189d5662cfd62ec8f424b2591f3f5933d3d0c33a7344bb32ec9b6a0c783266a1891a0e88fd64e9998a3d08c32505940664788864e35b6b6a19b6a34293da2ec835e22e801e010891a3f5941630a998a1ef93a66e68f120c289624e382da1e19bd16e6cc2a32b8f820e88cbe278a0562e68c6a32c82d2874940a8628e5e2be90616daccda6a1cfd64c24bb33f5933e3f593da80e9086828907e0e98f820d78bb25029b6a6a194156dac35e282c9e2007804230a8cb2282a0552eccf3a32f8a9a32992de40194162ec8c2a2bf89de07fa5764df5a8749093093d0cc2a3d0a4cd503c73627553db4f6940d6a0ccae7f053db3f593d969ecf1254e5a7730b8b9169ccc2e2e65a670639a6d54ecc2e54e59b7157a6b566cdc6297f598b3d08352933591f3018ef6495582b31c8bf9609ce1a8f14e6f9afa06d39ae37298a4cd339a8cd239b579303ba0495e3cc967ab578b8c7a685458c636458576f0a581cd5d9ce4e7d3480f359880d5d8c556768575f2b481c50d9cc060d9a1515bbc242662517f7688f79298ca2a27c8a9a298917e2bf554720ba4fd548d54654880e65bb554703880ea55157576728f9a67357537c3a2655c0d9de1409ccd5bfc9be0d494ce320a57959bc32679f553b0c08b993f8cfe206655337d9a3bd522c9be943535f7a5a09d4d6e31e8a1525332a81920e7a25279d524f25b8b51484c3fe08b520721d91c37cba6b1469cc0627c8a2a7f751830baa1c5327c39e28c9fba0f846bb32786b9310c1ee3109f1a92e516320b9111448d1167a0505b448905a2d5511b01ea099439c15279850df7b88469417cc8e9a64fdf325839e577a125336d4868584b7b016a67d287ce7238c4a0b2e48f120c249df00b80420d6a4cd20acef6287479b9cea09d1e4cb4239646bb3018b791a7c3de4768bae81b45533ce943688a8fbd147c69e5b887923ce851e23385520d88e8295da03280ba5c225b8f7e3e18fd6247976659b832e0e9879a20a86ba42082324149146275a6365228b465e288d303ba0051e6d35e4d69fd25d996e2227a71e25787b25d791121e19d1278688d213f8c4d154c7923ce851e23385525db46bb80ea1ba54c457b7589b4e1a59da9147c79214788920d8882a7e98886257869e3f58a0a4d6935e5d4a5665db897615e86ba5e4879a59b8cda0e98bcd1e6cf3a26f9f8650d9de631a8c8239d9f924998f791aed75e866879a46f457b221975e0d88bfe30a8f723f7979226f89dd147c7921ae8c3a0d8882a1a796e21ae857a1e4836230e88a63dc8c2a30c8bfe3f597665e2979203b851d3ffc9f2460451f327832625f84a21cb836e41290564149116430914e211851e275878211689123e7883a0b4a1a1322cc8a99046bb1e4869e2c286ba15e4b0b90ba72279746bb1e48f3a1a796e2417896e446a68a26d8362397872e39f8fd65d9966e5e384a20cb8cda1ae90e64379fca3ff911e0fb88523168b09446d05e1e4869e0d88fd65b883621cb89c64d6935e5d9976e128891e446a1d29c68f86458895e5d787b279b51632278f12206882654e97926ee82de578511b0d8976e247935e4d68f3a3ed8e7239f8e76446a02a8478f7a1fe8eaa758511b0d8976e2479766229895e5d7995275887869d69d7a107811e0b1505f1e4869e5b8a70e0d88fd65db836225d8f3a3ef8f869c394364d6935e5d99fd280684a22478f7a3c3895e76148c3128898a75588c27614cd71288cd53fcc6fe90b4fdf5d7976e59ba27e5e44fab0e78c0e9874f330e192522a54edb305a2553b2cc160c9a12936cccae254a6a534bd11a2114cdb07a81fe5228b365e34cd72629d7d313d12e44788452f3e1de2754b53328a52d2c0ceda2b8c9728074a0b24f891e5d5485f5d8a046858469f1e4889a0d8869e3f5975d1a7c89a1a7888e3cea082257836222894363a0857a2178fd624f953a5d98a0a5e4897e277cef678f485f1a794363a0857a3cea0820d888a2223889a30aa64e3f588a228295391a7c3621a78362228885e3f58362226975e)))) (q (q (q (ReplayFast.packedGroup 6 0x72999b670362577239c721af8445894c3920e090c988ac6a623562131a586a6765620f0e4838222490c9882c8921ec61df7239b7e1f69cb1873c86a0e4842986fc87a212a50d86dc65286ce28a147617b357a179869c6567f6851d395c47e194865639581c5868c88a21a566f8958baa59b5c9725f9c95867dcae867840a6c3833a1a386b22299c7214d9c31867e6c2714869a19d9c3271c853690a61631ac869a76edb529b09db9854c6762f3612b682850a77b55ff1459ccd0a7dd8657f829e68884fa1429d227cb9e3157fdd8677984f614185027489e3266d9a212d9c94a24795fd1eecb661ee46df34d86de38f61273e083a296a88d5842c3fe90060ef1b9a53983ac68e1d360e3650851265b594713d994582ac52a1c6609b121a355819cd52345603b188851d809c0227a6601f0909f81804c95a0d846ff36686fe13b4b5f2d88b5e883600714ba4217fcce0e7d89fdf35d90d64508e617f2cc7295f594714199457ebc4861475f8b120851d7d8c6768fc5f4f2d6a1ce2ce904136ee62e36e5f3f218a4457cbc55a9a15f1b34a84fe7c65f2b0a9828e1965f1b35e8db97b8c68297a59eb29699e97b4cea23ee5ebf029824603d5eb3196851d7abc0868e45ea72f48c857a5c6ee4845e831729ad96a8daa27a09aae1799abd7a0c61217a9da96a8dac676c85e277c5a8b6a285f218085ce73b5a8b6a29aa21719ab96a2c5d217d9a8979fc486198422300b803a0885e6f0ff827a10b5d7f301a0a9755cfd65b75d0b804a215731cfd66354b1b2f88b1a3215cbf3f498b172dd8b63f398b14b5c46a4b59e4523dc8f69275c5f6b79d321839e59710c89a22387b170bc3b2882537f72f937d6daceea7eb49fb29689f94ddc15209a8b16031937529bcbf629b5b2b59da19d67ac05a8c352db01c92d9666cc2289d51a732691a5287cf8a287598b3d4a0e90a7c29e842525b17a92594dbcd424db52c317492c11c6c6fe1c6576309aa339577c25e9525417303a2b105fc56a05f53ff150a4651bcc6f299e53db01f97614f2c64e8dd416f05ba58138bc16e38b53bb2cd830d1cac7361ca83614edc30e83b53b33e3a5c9133e226133427309ca5f52beccbe2be53a70ee99e9496ce0a496539306ea5d54dccc1684b536f01c89fd4d9c4ee4cdc0ce7cb533332595dd4cbc39e8c54943250a5a54c8c33a8e59ebd4c6c32e327531701da1d54c4d736199851d4bec076056828e07052e72739f3d4b7c55a76852db350a2d611a484b1c088494b5cd3679952c319c814e90c50ff17d86026974d3b34e90fd4adcd368ef52af7319d0a1ac9b294aac6f68f752a74a99c4219d9c254a9c68219b9c654a2dc3271c868272b51938258bf68194e973a5a5e5335c9c23a5821e86c4cab3a5833a270821e979841a2fb9f892cfc66a1388cd50c3c30e3d6a4aa2cf4c1b07f89860f94b3f2cf830d24bc32e2a681fe28a8c1a24b4c8f007802e04b803a07192be4f492f64a49ff24f24bb32fda0352cfcfd24fc4abb5cd96e1282c33a6da49af9cba2e10f0c21a466919232a8a9a32f89f29c492de0f08ab9109c39e0f9430f109830e70b8b3e4f08a0a26c89ae4df93f24c293a63ce933e2529e8a08c914683e934e22892ca277910e30a9415282c30e2cf93c29c39c2d109c30e2cf93c29c09c2d0c3dc2e4a98b3e70b830e10992b62d18b3e4f68e5e2828bb24cca0da4cb4bb32d18c8e4ff8c122cf93da4ab8f3a3e38bb1323d3da397a0da3238a9a2d1928a4f2839e8098e824dc528b3f592f5479d1e688b4a0b4eda0da4ec442770b8b3e4f68a0a4aa84264ad928a39793da3cea08225ba68e72d52b799992894abdcc24ed442707b842673093214aadc2e4a9cb3e9c092894a7cc322a5528b3f593ad0c3c30e2d08a0b3f592910c3dc2e2d0830e3d0842e2829cc24a24a0b00b8b4200e8f4208993da4a2801e0108cfa109a49613b9afe7348bf64a78a0a4c684a22289311282d3da4a2929e10992a6007804200e802e3e3939a66292da2618a094a9d7828d08e5e9a2529f10993164d98f8e4db998a4b58982282c39e8e6a1e1109c1ee717430f70b92b60c3a7024a2430f4f68a0a4b0a22e476823200780420c3929e2d0803a00b82264a9842607b839e6baa2020ba832e4aa88864ab52b770b928a9c08b424f6998a2828b3a305a06e476823200780420c3842600b812e4ad8322880925e0e792f94add32e4b4933603999994a2cb422cf8b3a4ec92e64a2801e010802e29393ae4e492b6282812e10d80e60c393ba666c2de66653933259216476823222493927a28f424c85cc33ce88cd72fcfd64db5cb73f593291a7cc960e781ee8d0a1b61a74ab72a68ab571acc968385b1f6bf9b021a69b1d718d9b21475c5f07c9315704c41e0ce9c11716cc3675b5c13270a2a56dac41e8a9530f2a68a2a0869c122bf4b3f2cf930e6da5c4f1dd851d4c3d30e70be4aa509530f3f6930d704c6b21a386a67535ba705da25d6e6c9be9b95b6b4fc8b3e92a5a87) (ReplayFast.packedGroup 6 0x223961a26f84290a7cf8e25880960248c4e3c7893e3e187b27a7a532215885a71080260059be20a78fd654b82da5764f1f24f8f1e0e08f8e3e18fb622487b24b38f3a3d6893e3e28c7231a838e2289cba3db9f4681992d23f594de73399de74a850a53fd70e1e19715537c7d26fb9bba6f999a635d850a02a8d2a2f2866a1ac89c60ff9af54b4de1e6869e1a75e8d7614280aa7448d2a2f2866a85852cf30e8f3a3e18f8a31c8f7a0de9cd20534f1f3e18f8e0e09be23c79e3e1f6a20a7854f1f3ce8f863e38c72224837a72ea4a61ec94367858d961f49d221128d6681d4c4f0248c4e3c78fd63f4809624f8f8e25892ce6f896560b695a14b3cf8e3c789623f488ae943809210a8c820d4841a4aa8f523f58f8694c96da21e84361de852a09886528a297954b2e0168bd4f1f02492ca3c784294b2c092313cfd23f58c4e3e18c6a89498e93c7c9be22b4c4f3f58fd2024893e3e389622da8ef63c88c4e59582ea0e09bf1313cb6a0c49bf20ba94fd12be18a41c9c45024cfd23e38962025809212b8c4e3f59655313cf8e3e18c8286b87b224f8f8a3df8fd63f488ae81f8fb627097f262798728d18902787a16231344af3f48f8e258809602484ae755893e3f58cae3e18f7e31a8fd20e78db27278fb672b8f1e7e39ffe56898ea61c90ca26e82d25fc83ce4188232449a22a8864f1f3e3989d12bc092111cfd65d440930258f8e2588092111893e12b8f7e7278fb672b8fd65719ffe0e9961226e889257e94fa859907e08c912a45188d619d89d512bcf8e12b44470258f8e25892ce3e380962588f1d024c0963e3896202483da11192cd024cf8e258893e0258fd63ce8f8672792d21119f8e36c9ffe02488924b192ca5679fd230a9ca6223886254b93737fc9c31024dc9e3e18f8e1ec89c661b956230b88a2024970d4b4c93e7278fd63e18f8e5ab8db255b889230e88a21ec89c602497154b3cc8286b893e3e28f8e7278fb62708fd686797bd4acd5fe76344470258f8e2588f1e11152a382b83993c7cf8e3e18c8286b87b224f8f8a3f59c9e7238fb6270878686797b1111c3a232b809624f8f8e2588f863df9c9e1118fb68a9a0c63f59cae94c90624199c8e449914a1e188d627596a219d92cd111c93e3e18f8e7278fd65468c3a228889259987b202489c5025cf8e2588f863208c6a8a584465c6a1ae54592a294ca60a02580423c792b28b589764b3cfd695d96814acc96e3e3898625e92b23f5956d4acc93e32b82d20e783ce41a905231a8f8e837937230797be223988e570a17e94fa2653c7c34a25e84af3f5961d0d2cfd65714097320a2965c6a1ae0258f8e626897a3c740971118f8e025897a3f492b28378c16627409732b8f8e3e192a294c82d25458c828a5971a86b84463d4883e25b893e2588f7e31a92ce22d84f23f496b225d83a28629686812906a41d84be442928270c887a02a8bde0d284ae025830a42b8ee202190961fd8fae5379a6d4b3cfd254752a35458c828a5971a86b844624f8f8e2589b7e4b382da4a892b25478fce54652b325e8fd255c52a325b8f8e31a8c2a0108b8e4a8898625e953e4ac95c14a8c96e3e3950a4a8897657095014b3cc828a5971a86b951625b8f8e31a956a56c897656a95c64b38fce2e38c2a57252cf320a1ae4b392d257095ca3f395c5570e6de943556b3e3898625ea57657a5517320a2965c6a1ae111893e3e389620c495166df8fd60ba82e653e5517570a2a6545897a55a62a70b69b7d5c6c96e8a5971a0d48c82106844686fc27e10d5e8f3658a49586d6da10a55c3586897a57056db32083525b684195c6c44610a56db3d4a1bd111e29624f8f8e2588f8631a84460e096da5c690ca3c89bf27a3a2573f58fd263a5e8f3f582ea5d4589b3f495c95d4cfd2595571b224a2955b6c8923bd8eee3e1838231a90ca3f598e93c7cfd258844478a5893e3e389623e18c6a11188923f4888a5c696da72c8f223c7a4ea35290ca7039ca60e1851666f56db3b8989a30b90ca815a5325d44447320a29686b893e3e389623e18c6a25e844694c88924328f225b69cb1432cc2e432444725e8c828a5a1ae0d08f5225b893e3e389623e18c7231a887a22288920d09c8e111a2a672c8f229548f1e93a8d4a3558c2e4329e8e0bd9c0e7299caa21a86be89586e61ba84ce144a6518a9cee25b6a26630b9f0e81562978a58f8e258893e3e187b225ba2a62b88fd68c3cfd261c62973e3896224f8f861ec896e8a98ae225da2968c3a1823f597b1010c04200789e20c2a4998c3cfd65a862a78a58f8e8a9a2d73f596ad8a9e2a625f8f8e3f597be8608fd262762b309e84358a9cf8e8a162972608f8e25ea2873f5984589fcf863e3a209819df0e359901d053cf6e89e87ce112a065024c4f23ce8c727278fb672b814e71c86ce70c9ff27298f6e877a266024a6857fccdaa14284fe3de99be4f69c0d053c4f219a873a89f9c321be86e245d9b0e7148d920539ff2729627f140850613d99be)) (q (ReplayFast.packedGroup 6 0x30298cd460d8c6317cfce6324b8b31a8f8e3e180922cf8c5a258918239a8b8a3b8a0568838ee2899888a7c34b8b0248b3e3168f8e258930e6338cba32b89360e88c6a3e190ca0b483ce41d928241882323df8c824608fae4a18b8a95d97da317992a86b9ca240d96ca2aba2164d6d8b62d094c94c3ccae24d83a231a8f8643282d20f38e6a41d92824188f7e3e391823bb8fce3eba5765f592862e2a20e08c83a23208f7e64a993286b9ca240d96c62aba21672f8b4253152873e18c6a8839cb1460c7b246089368d88f2278892863f3981e1e198594a1d8221e1985d460c7b224d90ca39a91821e1838272351836168f333f3985d39ad8223f3981d317cc6a3e1a20d316c0923e38c5a6228fce6214c5b0248f8e62180923e393ae3e193aa7f48f3a60089622cf8cae3e28c7231a91826208c2a2b88f7a3458c5a0b482da926956627b88a289f9712819a03e72e838e39a8da229091d661d987e69680ea0aa94ad316cf8e02493ae3e193aa7f48c6a2cf9802460988230a8f8a3ce8ae23458f7a3b8a01a254896232b8c5a61e8f3252b928631791de81b8c122d198754a1ce3638ea5c63b04f333e3987a3ce8f7a06483ca41991de46d8096559987628e8e6a3cc9b7d316cf8e02493ae3e193aa31a8b3e60091826208c2a3ce8ae2806943625b895232b8b422ce8b2a52b987661f809631091da47796aa465906686083ce5ee8c5a07c9275460cef6460527b30a8ae1088c9e60c393ba0888e7e2c94e6b3ce8c7228e9cb92b8cae23c28f792cfc0922cf8c4f58e8fce58d4b3f02496023e3961624a8c4e53c92f64bb89623e18f8a31c8c6a3ce8c3a39a95d289f9fd2847889258387867868b3e3f191763378f2621a9d128c79da121ac4fe1449d7a77786ce21a517734591763599d7a13f9d112cfd60e5748f8e5858fb639d8e822cf95ed39ac09231388a253c4c4f0d792860248e6a3e3896249e961624a8f864c387b2229960e1e1882a58c9ffe56d843630a92ee3e292f63758f3a313530f4a18e6a0d792d32238f8e25880923e28c8210a843626f83525b6958e1069e9e098a6c209e8016948a5614a1ce6a024927a3208f8e3e18962585892a4a1a1ae56d83227f8963230a888e57492f64bb8f3a31c9fd295d9ca621a93714a1d61658387b28464c4f3de8f0a860a01a1de8c4e57b527b024960139ace6a0249635485c2e658c4e6b0248fce58e4c4f7879dde19d868e76e4ae33538d4a815476339a80973259215024c0922b880963f58fd25e9a18260f40970248fd65a58fd63e3809202587622b88c4e2d996063f48fd63e38f861ec8f7e32b97fe7a2907e08c927245197a64e3938a60f8e8230ea11e7f48ee22758fae1c792852b8cfd23f58f8e02480962b8866a3138b662588f7e31c980658197fe60f88a20e88c3a79797061289d863ed89c63c7dd961289d8683e9c3245183fe449a22a6d04c4f0258f8e0248b662588f863e28c823df8c723c7866a49e8c4e3f58fd2581955a4e3938a60f9fd232b83263ce8cda60e8c2a99388a63b88f0a806a07650d89c686784360fe877a2fe8ca62cd8ec228e98362d082a238d8e5a60b983215b8fae18a926e465930d49ec092025901d3c7c0960248f1e407cfd65ff4f1f3e3809231a8f7e0258c4e2d989623e18fd63f49606556938e4e297a660fa1823a09fd232b832610a96963369ca672ba1ba7f0983a2298d7641f82d230a84f2407927271b8b8d313cfd66014ae325d897e5fd47635a2a58e5a3409702580923f4829f3f5983d025c0963e380922b8876295d829d2b8c0963e380922248c8225b958e3f5980625d97a51d8c98625d968d0a7d67225e9799025c0960a78892320842a0d483f786f84190a7c09626f889210a40973e380922d989623208f7e86b80963ed89ba2249cae3f5955a60196965e983220e99ffa41f912a23586a685440973e3896272740933e3896202580923138f1e3ce893e0a792d222983f61d88fd610aa02e3e39436320841a4aa9dbe49e9d8610d950a19b97b22b897bd49ecc820f5841a10a47633e3896202580923138f1e1d88435407cd1e3818db69168e61329dfaa4d947631d88fd63ed8f8e25880960248c4e3c792d22298f3a24f8f863df8c6a37c93ba1de8ec20a88b422d18e3685ea32615ba0761169ef63698bd63de8ee240782d21fd910a49e8fae32b8ca659147630fd8f8e25880960248c4e3c792d2229829e3ce8c7214a8b362d191c230a8f720c487cd0fdcf8e25880960248c4e3c792d22298f3a3e18f8a2f78bf20fd8fb60fe842227189de09f87620a882968898dd63de935a14a86e286d535b15b8da683243f72f78f8e25880960248c4e3c792d222984f20a78f3a3d6893e785842a10d83f60d1823a6d5950a4d69d86150853e14a8f7a78c9a2274887d20159be21539f5278b550b1de9de54d6c4f23ce8f8631a8df23d68f7a78c9f8253785c23468d2a3c9935a74854df02b8d7a19f8bc94b4c29e3e3896202580923138f1e) (ReplayFast.packedGroup 6 0x1e98edd547ccb230aa055545cc9641491e281b531f4c7950b5998fd6597531f0f6931e542974a3f4972d542c3da4c794ff3f38fd65cc531f4c793735c38fd65c2531f4c793724e5d5da3f595d14dcccae4dc97165cb89367f082d23cea5c22278c6a54b92424e597454dcd3720cb898e24d8c9e0b48fd63cea5c22278c6a5498b525ca939730aa2054e3d7164dccfd65c4531f010931d4c3ca1a2e652d33e3a601176da8a7419db21769ac54b3e15e25049174b3893a24596214b3d60a24698094b2d4fe5c143bb16d8e2e16c83ba32152bf59d9b2a4af898a26596a94afe63e5a752b34ac92be73985ea6a552bf18385de6ad52b36b99d3a1769dd54a1cbe6735527b30c8f3a5d3526726d9c2d2c5c6f602d8b1609d9175479cd3201989f545dc16208a513730c88a62068f79442cd2a1459e65432c8621374f435f597be5ec97ee553885e57e46f311486f27bf4f2b30a8bf9365c5d209186724b08d2f7be874d318cf863e28e928bd4c5b72a8f9a72c4c4368d8f9a68b4bcb3e18f8a4b24b3f875800e8bb4ae34188bae9bf486b05d9bdd1fbc78609e44d3003a08909ec98a1288d2d053dd0a02540930e89fbe8854043134827a0108c3a3ce8f8e2588b3e31689360e88cae0248f863e28c7231a814e37988921ec985a4e687ee231985649e8d1621a982a2289cba0dda1de230a03d21ad69e3ce8f8e3df8d962908d8e28e94366148f7a613896e2718ee23048c4281b94a6477a61a49c8f291fbcc7230e8f3a0ce8bfa37988924e68f8e3e187b23208c6a228a0328479fd27d1970a5eb88c21fb9436365926623198551fbcf8a3e38c723ed87ee2b887d221a9be6763838613e9a292b8dd3273386b21a69b329b09ce121ac7d214584fe6ee838667c47ef786886a744414f134827a0108c3a3ce8f8e2588b3e31689360248f863e28f7e31c883e1e187b22b88f420ce814e25b8fb627089027878ca644b9d7a442a1624da88a28479fd25ba8ee278684fe1fb414f31c8c3a0ce8f423e38f8620f87b21e18f5a3e28c8231aa07e50d9e16106898a0f59d7a22883820e392ce0539a1a2309e1a02a850a7448d7a34a8bc92b8cb3e31689363e3883e25884d21e1804209e80927ff8f8e3e187b230e8f3a3e28c7231a93264ca88a28479fd25979e1a45d8e7650d886a74488c320da065134c092010827a3ce8f8e2588b3e316893631c981e1348ae25fe88c225b8c625a4842e271832e32782d272e8f8e3e187b24e0938630e8c6a2289fd2847876a5be9f46819838e4754c635fe8f8e3e187b24e0938630e8f3a31c8c6a0ce89c25e78ca62289fd284796fa0e0838e128a0662c8d2b267c48c3024827a010981e4e0938630e8f3a3208c7231a943639788c20ce841a2fe81da2c88a263659f06605a07685f981a4798b05230c0922cf8c5a09e804224d8f8e25884d22b897fa3e187b23ce83a23df8c725a4a1ba263907e785912a2358572228a02e5be979e87388c12b8c27a2248041134c4d222497f9134c83e3e38f861ec93824e18c3a3ce8c6a2289fd284796fa7299ff270c9f4660a83760dfa06666f851670340430248ae201097fa555827a3e389622cf8c5a24d8c620c4981a0b784d1318c0420248ae25fe93824e1827a3ce8f8e2588b3e31689363e18c6a30a927a7f4a01a50d948a223886210a96fa2bddc327fc9ca5010cae209e8f8e2588b3e31689360e880923e1804255795862318af65608c2a4b492ba4af8f3a7f4a01a729943622388624dc95252bdc092010958609e8f3a2cf8c5a0e88c6a231927a56048c7300a185010cae209e8f3a3e389622cf8c5a24d83a20248c6a0b6922e010906a7faa19a49e831261584d34b49b7d010c0922cf8c5a24d8f8e2588ae20b688c631a83a209e80423ce8c6261692d20e8922e41882323e18f8a34582da24d8cae3e38c8231e8f7e64a99326dfa1ae40da5325b18db20c883de859896e5f58e921349cae21e8af693c98bd318cb3e5e38c59010d3f20108c1686193e1231c45611493969829bc26df9bd2231842a26f9be12b8cc5a2b887863e38f8620f87b209e8f3a2588b3e24d83a20248f8a723842a10d8c624fc93ea56182da48ba66e229906a2ff8dd64428f7a3b89ff5318c78624d996265983a232b8f7e8b1a032550898a2409e1644d8fb60ff8c627878b366d48af655f4ae33e38f8620f87b209e8f3a2cf8c5a24d83a232b80923df8c6a55593864e0832660790ca6068c2a2b8a11e7f4a01a3b89436229896e4a1906644a92720f488d63eb8e3617a8ec21dc83614a1c0922cf955660791de46d50cb5219c693bbc2ea0b695812e2c0127fb427b2cf80922e2827a39a82da561836b3f3958909ec0922cf8c5a2e28e6a09e98ce5e3958909ecb3e32b8c5a24d83a20f3906a414910a3e389620248c823bb8fce561836a964999a0c796c61fd985a86b89be522841a11684364aa826209ea5612e2c0922cf8c5a4a18f863e38c6a4328c2e94c8b894a1e36239a91828da8c02))) (q (q (ReplayFast.packedGroup 6 0x566977a51ac91a24e968d153ccc2229946a1538b7755480423cea5c2229a1d239d8e8255a8b763dc89622da831255682ea6449b7e4d984360ff9bba1de9af63f59bca19f954d2ddc9622da83128ae9559153ccc22ea8cc20108f3a97088a637ca1d239c8e8255a82de30388a613c8b6a0c48ca225890026df9be63b884360ff877a6bd9bca3489bba82a853e99c86fe1f39b9e6698022015a24215385be4248b767d59bc151acb6a0c48f3a80d842a51a959b0ba82de541546b1608f1f2529b7d160cf3a80d88ba010a1d23a08e7e55a88de2389b7264384f225a85c21dc9b761609aea08b8b422c74cc33c788860f68f3a528a5c22528f7e2268cc227196763f18b5239f9469330cf3a80b896e2d48fd60e78cc23288b4e558943a7a2907e2cd90062d0959a2a69595528cf3a9999cc28208e7e25b889a3ea894a51acfd6553956254b959a505c72e70e4f1f3c78886505422327a8221505d4a2448894a51a4f1f600894a3c752575d98ec13d0cfbe320840d3c7c89a55c9c024488f423b88f0e3c0881a3dc8b0a4008fd655392c6558956e54b897680683a23e084a23c7500330390013d0d27a3368fd63d0523f3de8bde0fd840d3d0d54e558956e50e952e0e88f8283e914a2d095965be8b365664cdb3f5a26e2da8f42336970e611a15a6184cdb0b783264958cda5c551bf1e08279400c2de48f94160e891be400a2768a15c034ee8fd64a6557325295716f8c3265d655733cea0365289fa6448946b2269469528cc02303951951acfd62da951a55c96820b796a2495e276845a0f9448cf3a860a02e3f59be254651033f5933928bc39e28b4baf8e3a1a528bdf5e2b8925512ae07687440df22780dd0ccc0427e141e351a94a26de94a9037c9c255a40b30cc84aa07880de28b80b1232c84619b88c92eac93a5d347f31e19e7a1fc91022eb8baa4485bf3813a13e83e5553246893a554548730c8f792c7ccb62c743cf0c8839e0b78ca252183cd6fbe15e9235be323389ba5ab885e5a85bdf246a15d485c93a4855bd3064a6f56d4cc5e63a5b2b89591816b1c3a224683d16abc9b626b5a136b1986d636c00e9c158af0e8a6052f2cbca98052cf9aba1d11d8d2ce68487614b3d8da1d898ae24d9ac60e88c5e8608fd631788a25f4972a2278f821fb9aad1d0c7424b358af636876262b9a132248c5d62bc8ba3178f3a970889e010492744989011d8c76262b8e823179436860896e5639a111d8c76224998d96c8c9be2f29f85249cc5e2218925684cfd65b0492762b88ba0c480426ab9f8624982da10a977b2589b7d3b2d77a9bb47636368b1a3179ac662ba2c66ab9a126ca8b4253084363f58f823b29b221d883613b2d12e4148eca22697291d8ce5224d8f8226283260e88c962358762206927a2a198a11d8d3de3168f0e3c0a01a72b8b3a19d86a61d898a16cacfd65f45b2326285756b1cfd661558db6369ac56b2d1168435ac73f596316adc89e68dc04287458db68d98da6ad5abb3909b216adcc5e3f5a7025b058db6369ab67308c5d6adcc5e224a70e999896e3978e7e3f5839e61597d262ea15607fa3416abcfd66065aa71cb90896a8cb260c35a8f3948ec16a2c322261a1ed241c56e2048905163c95a163a6d9636d8da10a9a369c08c5d696e6ba9b658db6368bb268d58db62b9a366368c5f3f58c5d68dcfd662058db9c3896e3f5963256396c162bcfd65604b1b2c698ad2eccbb28254be33e38be1600c9be4a1c88655a4be30ec89b680d92867a84b1b3f598d9059c16e23d40cb0328be23218b1a059535387f936d34bc44a115883a34b93514b8d8024b8894a4ea580324789364bb574f2d9974d5b8e28a19496e1556cfd655654ef022a68534bc45611287cd160c67234b8581485c94a53b4eef3bb921653c574f600893658045d75d384f613e85d5680da0268d85ee17c9ae168ddaca77e5a0374d9d0e17e9aa5659c5c677459630e5811d64cc7ea778592b90aa41e0ab587f0a59c0d1d5c75610f58330038022074582f02a8d7a8b345d768285d66804d233488f5e537580b773868e6d245cb60185ca17585ee71245cb70185ca70058077039c521719c715e3c51e179dfda5e385e617285fe73b45e774185e6737578f7f6a292182a4d55b6d6da14755735bc95725e357f705685b95eecdce34550ff43f851d5e6cf6e37f578f5d196665768faa54b57533269d7d5d3d74e75485c6758574f17b85d6753571b3a1830e3a456fb32fa5695b6daa25b696fa1739e815bed6da77285fa6ae56db17f86021749ab15acc03200581d15a2c67e7545623006803e0c5561b009800e0c54413085841143fd61a43f9c1a17c9a7d586dc0697c9a69176da8a176560b2f6a055176c5da582860e8e1560b6a385de6ab55ff89e8dfd57ac03200581c101ec07a0c255cb0e9a18e86e55c327ca1c91ecc7b21eb8d0200c85b956cc58e147558f0c88c164cc557359989965c3556b3ce80423ef55573378cf28bd553f31e8fb62c947a7) (ReplayFast.packedGroup 6 0x452910383e9101443d7f21cb9101105c416612897e5f0474320183f60788ca27048caa270830e3a08fd680ca0f61eb941e5388b1e3d3a4b2320a07e1d0875e44088961218746973838e68347433f5989e0e8894a1d0851d440c8965d24b1f61c8972627480725283f60788f8e26d83b288c834e201895a2258fd640598727259749201e23226d8f8e0eca4d20fd833a8339eba0788b6a3f596f6405851e820890e9ae98722f98f463d38e7e9b6854e25f8b1e2cf88066ae92b1217cfd6538441b3d489be0d48fbe320a1ae8ac84190fdc1e221783f607891027e98fd662792425b751030fd81e244096a65d6510344098710fdc1e20fd885f3f595a10fdc1e20fd89b626f885d0fdd10e0d49f869cc8c820fd510f078910e217cfd6627885e61c510f2eca1be1c6510344396dd43fc4369cc507b16d80121244e977e188ad105c97625c97b5104c9c2105a2da0c38411105c9c23a5821e2fd84153d0cbda2f78f41407db7e7288b6e72c4f1f3f08d2f3e2a6c12d7d53e3ee4abb256a6d928bdb4e81a9da9243c9b67a847af3f18fc22fda6e11c6e03626d8bf6833454f26d83b2243422301d8a9207141e315388a230e8f3a2da889e010a1d20788cee34396220888f261148f7a3a68eaa25890021c642232da889e5888d0e33b88922288c3a3288f26010a1d23ce8f7a3aa8e9a34384521128cee39d8e8239f956a25b82220e7871a400865a24481760f4906208c9e8a109939e07f93611c6c452112896a1798d2d078c54e227804287488a239f8e7630e8f3a078831a3de8eae2ea89623a08e72010a5421c68cda9249e9a004a4fd1c6c5b2444a1a50c6c8920c38c3a3ce8dee3db9fd28478b623ea87ad078c54e224889e55a896e2288c3a3ce907a3de8ee22d781e21c7894a28b89d645182327a2901d078c54e2278f3a010a5422d7839e153889e010a1d239f8c3a3ce88a241e8f7a3b8a0362248e7639c8e8255a896e2da894a28b871a955a4fe4448d6694f93da921a69e3c7842e0e6831e0c6983689c81e11c6c54e22780428748e822248c3a3ce88a241e8f7a2d7894a0e78ee280d956a1c6896e3288b6a2ae842e43f9102237865a05d91b29bda35e1d181e1440cf7a3b886662bd817644051b325291030e78a2e8d797052aec71a39d8e723a08e7e2d18aba43f910223788e24855103336910219950ff25a851e43f9ac21794abb0e382964758aba19688de1994abb25a8ab92d7c54e22780428748eae2d74b7707ca5b12d7c54e2278f3a010a542153889e010a1d239f8c3a3ce88a241e8f7a2d78d669a793da94f9f0e55a8e8239d871a80d8b7639c8b6a46c8f1e8b7842e0e64b5f15388a22278f3a80d80428748e7e30e907a3de945e55a871a39d8e82475838e51a8b5e658946271f9c0613f9c2951ac54e0df838e228889e3cea036010a1d239f8c3a5178e763a091b28c08b462fe94626484b77517894a25a91122dd91d62d7838e658946271c545f3f5966546ccf3a80d854e22780428748e7e30e88a241e8f7a25288ba55a871a39d8e723a08b6a2dd91b223788e2485a55693f9f0e35993da003a4869a78a4a72e8f1e517946271e9c8269a925a71254631cb8746518545f517965a598a259485c30e010865a485842e08b9c922b08ad68248c86346991a6489936642994653752170c38b420a5828e06d81ae32d8aa68238c868e4839946cc5c280d8cda46c866693f8d664f6800e921a69e2929cba7299b0e70c9c7266f9a6e0929f8146cc8f2010910210b9c9264b91232b08ad632151032d082960a381b632d81668e4a4c52ddc94a25a91122dda1a541ec042874956a39f830e3768f6e3a68eaa84788da23a9002123978d400c65653b865d3eac0260cda1e93c7c30e2d08cb60598cda238a0922a9801206b84961964cdb195a5561974b771479ac25cd45db195978d160c5da7ac42233cea66680d9cc239c82224408d15153cb6a153823a10d85820c4804255aa1d225b8e7e3a08b760f68faa08b955a0ba9aea54495492ddc0428748e8239f8b6a0c4823a10d8b767e9a73208b8f1e51a82de5de4b77010a1d23a08e7e2da831208e84363ce8cda2dda03608b8f1f54195020ba95126ba4cdb08e88a62da831210d8cda2ea82de2da831208e84365de4cdb0b780428748e7e3a0823a3cea03608b9aea3c782de25a87726dd873609191b259c458322185821538f3a528889a400894a336a02e25b8fd6558952e41e9e89400cc0e0b79242443a12e5459845160c54e448957222185822528cdb226823a10d8cda20688223dc8f6e7038b0a7298cc213f9c31336c23a10d927a33689663f5823a04e954e564952e1cd80ea5d5864266e4cdb08e813a66f8cc203a8fd65644cc33f5952d160c89a252957244890023b8927a336454f2da8cc20c4956a25b854e0f6842a3ea92161609fa655682ea5de458322983da0108f3a970842a2da831255482ea1609b7d554d56a25b8faa556454f330956a2da83121539fa626f842a)) (q (ReplayFast.packedGroup 6 0x12bd4c23f5986e567832e7a2925242084ae2c64bab2e38fd63c48c2a4ce933e3ce8af683c89252e3cfd65b54b7730493312bdcc2a3c28dda3de4a3738c8aa231997722e3493b30a8f7922fdf464754763037876230a893a22f82eb2249fa655a9a3639f8e823ce8fd62588baa10a888e25b82ea0e78a362188b76306872e2bd8eaa71c4c1b36c8cc12ddcdb25534a375c197a681698350bad51a5a596665a096ae0b6872e32b82e922fc93a28d88be3f5839e68d8e82228956a25b8e7e2528b765c397b281698692ddc8a268d8e7e3979e8a421823282891462d08b7683e97425cf821a2d197392ddce8239797e65f8821a2d197dd22fca36228893a55a896e68d93ba2528fd6211ce8230a96a2599933a5a0a0fa128914644588461e088be8474a3724e9a3639d8e7e4ee8f3a30a8b5a9938efe3c2a01a00a803e0d68bfa2d18a4924ed3ba3ce8c2a2d68f122218f7a83c889e376892600a803e0d68b364ed492781d93b2970491792d87ef5c6a6591d8c0de02487623f5894a5b5983a0e79a3655a8e8239f896e5fb98e236c8c1a567823222891469be97451d8c0de02488863f5876268496d60cb9e8a42090521fb48d312186591fbc89e567889a2d1931e23498d11d8dcc23f596d661b97ee7a2894a08c914683e891515de0527a4411f25c89d60ba91463118925037e70215d8fd6047894a1d887ee24e889e01080de60088a287498465ff97b20cc8e5e39f83a232b89769bd89d60ba986a06491460b481f26199196840a726618493b252843628d90fe8608b7625d89392ddd0fe5ec4a3743f98451fbc762252811e86087ee228889e0cc804255aa1d225b8e5e39f89d645190da4498a3620f8f8271189024b297a62dd983528dd7be5c58b7662447ef20f894a10d87ee25c893b24e8a362dfc04284d830d24eccae0e88f3a30a8f122268f7a0cc89d69bd914a064906686282d28188b7e06047ef20f894a4f0956e5ef83261cd897e2758a364538f12414927a827988d1d8c11e1d8980252a476304794b23e083a2252883e86094961d888a2227948289a82791d8d4b225c883e3e083a24a5929a2528c2a28d8f12226a11e46f948115de7023f58092252989615d98026844577024811e53087ee32b83a225c87626f485751fbc73686097ed1d8c0923e083a222788a2860983a5d187ee5fb45770248b1a1d8832625c80923ce811e530a0325fb8736275914e12bd0528278b3a63442c73b6905247891b5047cb4212b85763f58b5a3cea18280d8c2a600956a010a1d239d936625b8b362ea89624ee8a360ce88a2107811e0e682c60b49c8e24e92ca0c68af528dcc2a9938f0a28d457730a93ba600a1823cea0363c4889e226927a3de8dda5dd8c6a8748e723a68eaa3f58b0a49e894a15da11e00a801a4e8937a4d292c65008136128872e03b99ed15dc7fa1ff8bad12bc092600a1823cea03632b8b1a684857655a896e3f5894a60e98965fb87863e083a212b827a0b69746228959d15dcfd615d4ca347a91b515dcf3a80d98022278092684894a4eea182504989656797ee3e083a225c857614787763288dc22f58c3263490263e18fb62cd9fd26388ec232f8a9a5d98da62269746907a0fa1cb80ee45198ee40d502786097ee8748b3639798e2086889a46a9746456a0f9370d7ee504889a5d18b0a128872e09e9d621e0881a8474ca33ce8fbe2f28c823c38dda48f4b7f5f89866128973d298ca062e64a37010a1d230aa64e3bfa01a4e292c64ef93a21e182da12b493b4ef93a24d2937a32b9bf1245c89a5d147631d8959d15dc57641c98ad232ce5214747f73018a611fcccbe28d46bb50397f1105d71a27aa2460c343f71839a6d0f2c77214743331d187365bc42eb2469bed034cbfa7ea80d1080d02608041e392390624459126232409310580420788ca20cc91b20f2a57a0fd829e0ba893a75590167e9809244043f710580427e183cb10581e22458fd60cc91b20788416010a0f640587360a7893a0ba8b6a3c88ca261c897e3bd89d61fc914a44090664418dc26ab89b60f287f61ae8b7e8e79d9e063819212892d90ccc41607883f60cc9d560a79fa67e391010ccc4160cc43f710581e20fd8917755839e0a79b7a23198710fdc3f60789eba1058962245841e2da8f2272c8fd63bd983d105c3f6220841546cc1e221751033f5989d250c39e7a29fba25044173f581e261c84165b79e8a41f906632892426279ac62468232451898246c83f63e095ca44085725b7839e419875e4ac98de85396fa5388b3663952b305d8e5219688121975243078987210596de7a2823245183f6252921788c910146ccfd610581e261c91b25b7510344097f146cc1e2328839e1479e8a41f906625094e297788072d098dd1d0dbd2637441725283f60788ca220187421058fd6405987262783a23e0910e46c885e485974a83ea6f6454819240b98de5d28b2a2ce98e664780ea635521722583f546cc1e262783a20fd8b422cd98de63996fa) (ReplayFast.packedGroup 6 0x1080ca16180de3f5989e0e8891a048809263a8c2e2d6811e3d49d6e0e6a57a85398de32ca0628409b462e4a1da3b48b2a2af8faa2928b1a321802226f83bd161c0ca0378fd66278f8202498ea048830260f8cae0b4a04e418912612b80420e644af03280de3f5989e61c8b1e240439b418823203280de3f5989e0e8811e95e97f29399f86755429f2588b020a741a37c48785047c0de53881a212b80de04880ca02498ea627811e0e696de5fc83a230b8b5a3d49d6e0108a262cd98e607fa1e112bc122220811d0e6d41e509841e26f9321047c0ca037989e5fc891a048987204796de7a28232451a0fa5d298727ff889660f411f03797f232b80de61c812202498ea30b80ca627839a60f89de0b4811d0e6c12210780ca037989e246809263a839a225912a5d2914a83e41a304888060379872037812202498ea032989e538891a70496de7a2907e49c912a419897a19a8c2e0d78cae3e084ae7ffa25e71195ca0b482b6017814a1e382ee40e904640f90c63fe901a06898de62b858690c8cce3be8fad068caaa81881a23b8a3a9201e57a2208041032dfa6032471f8bfa31e19640cb2528fd603780ca201987253896de260839e422a2321cd97f1032c8063f59aae07680de04888d21c79872538894a88c97f225f8736275915240b80ca84198dd032e1723e383b20ce8c2e2d68cb20328bfa3d1a251201cfd604880de61c9eba5b79e8a421a23282897f22cd98e620181fe92b8b46635471f3f58122037871e5b7888225298727a282324519215234c0de0249b511c7cfd61c747870ce841e80292a11c7c122037809263a94265078c2e0c089b67ae94e288c890e4b497f24438e5e39f8f16639a06284e98dd105ccea3428415048cfd6048420f2708e8208387ad106e4d22418de25ee412303781225b795a2252841a95d97f26a28232451898627580de56881225b7841a95d97f2037872e5d2898636c887e60f441b037894a56881225b7832261c9e8a420905210694e2494a09e6378b3a635441b037987204896de7a2823245189820249b2a25289d60e7842a106866a9c5872e5e5974a1c789c66279c9e2588cae3e08ba91c7c0de04896de568894a3e39e8a08c914626089d61c7907e419839e037941e5098cae36c83d260f817611d895a1998e4e391a0a6950441b03781225b7842a5fc8e82274a23262780de56898722609e8a420911e414966e60f823a41f90663e0a25e57285ce5e588b205285ce13c84761d3a3b29039c1d048c0de04896fe5fc841a1cd8786538441b037812225296fe5fc841a26f941e50980926ca88d2627897677989622599b223938f1677f8f9a78048d37e981211e1c0de0488cae5bf97f226f80926ca89ce7e99f866278f7e01083a22ea412303795a20249b2a61c83261e197f225f812210d94e22ec873662783a224689d6452914e4199052853a09e63798d6976a101048c0de22b80de61c89ea627891a1e197f225f8122275914644983a232b8f8223591465fc91962d08b462cd98de73198e62be84632a68a2a1a98afd084ce4e234412303787865fc8726147872e5d284761c787c227a989e24683a261c897e56883260249b2a32b8f822ea846207682120ff9e6a6398b064129062048a25e05d8b422d198de7318a9a28a9ece466919e44a900644788d62ed9c552c1cf820e891164499196235867619b88522f08b05118c0de3e08726147872e24683a225f95a20c9941e509941a5088bce418926e897846244ca0a22d098de2d18b3673198e60868a2a2a6868e2bf412303681220db8c1e731446305d8f8232b871e0e89c4623587821e3857215f867219d865a38d8e4e3eb8ee27f5a6125d99b3635c846234f92012f3d1164499196235867219d866e2148bc22cd8b066394bab1c9851e1cb974a11d871e50794262f28f163788e4e2d08b462cd8ec235b98de7319e6a6398e5e27b8a9a0868a2a466926a4018f9a66149eb2ec827e1c64787037830750794260249b2a2708e8283da30a1eb80420bec3060be82151dbc76e147439b50794264c8896e0cea00a30b83020e69c4682b878238a41e327989ea6a8411f1e1897624681e20474b1b0d0a1a221e49df0ce841e79c49273188e8d20bcf3a2bd8f123bf882d21be6464c3482f3ce804288d4763010a65512bc94a6a042eb197882e19640df03780921d884ae3f5886e30a88860ba486f221894a10b94c25b59a367e9a57639f89625fb822e07a9b0d12bc762037809224984ad211cf3a68d886e49e44af3f588460e784ae25288a268d956a3a0896e27783324228bce07a97b1277d4aa5259aa6520484712b894a3f596d64cf88a268d956a25b884512bc4ae2c68fd62ea93a22774bab0e79e8a41f90662ea89df30a8f3a68da64e277886d2ead2c648b93892c6c4ae3f58c2a4ce933e3ce9a36993886f2bd886d12bc94a12b8b8d249c0de1d88092227894a2ea84ae3f58f1230a8f3a49e89de2bda0f224992964b193a250083224d79e89))))) (q (q (ReplayFast.packedGroup 3 0x3280de3f5989e3e08cae0e8891a048809263a8c2e047829e0e698722c780b205e96de494894279d95ca637979641f85728188e521d790660ba81766b1417b02c80de3f5830502cc0de3f597f20378fd6047873604884ae63580ca0e68b1e6278cae61c829e1f0891a0249422506835e1aea04e6b1818a05e89d6451915644980b2711878a3b246bb0378fd6032989e047839a2c787366f744af0378fd6032839a2c7858632b989e0e8891a047809263aa1021d0439b0a78882048429f03280de3f5989e3e0891a047983e0e698722c784ae7ff829e44a96de270914a1ae439b) (ReplayFast.packedGroup 2 0x31a675014c08e01444af39d8e7239f830e345446f97885a10e6c50a11b430719f947d0beccae4cb42eb896969a09196ed0a7e10220c8a01062dec63a4a59d05ec75e8cc40933f48091048cf46970411f2708925037c9c23a0a30a0be87ad032d7ea5a181f25b440b31d7a595024c586)) (ReplayFast.packedGroup 0 0x7a701591091d0cab247946bb3e487a5168c25e4c54587)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,22859012653),(16,128692),(20,61180557),(30,12389946041481),(32,16313948932745),(36,33309),(37,47270105629),(44,8316385888651404),(50,4474830789428650511),(52,4439156312191880854),(53,8701967509033095),(55,7507627172775071),(62,23397948456),(65,7611459477776519),(71,15694124893343),(72,17212532944030),(73,8706509853774489),(78,13766483845257),(79,8670227179323015),(83,1749969175347739153),(87,17209452206731),(89,3970570573867480747),(91,27702433451),(94,8386962402400934),(95,31329689737),(96,16033151737894),(97,8707264019253396),(98,2236207380726452936354),(104,1995749427243638925457),(105,5857356555278881796),(115,27425579149),(117,25682597543),(120,62490254),(128,7297451941192012806),(131,45956753),(132,8069683101389964),(133,3500961729889246852),(134,22967089928777),(136,7191378387868297),(139,14179607584911),(140,211743),(147,9575444504648712),(153,6238580965450381),(156,1765056935134679604873),(158,1126334332071099257370),(167,14664815966901),(172,16797136160921),(174,12186476158605),(175,6414433838246534),(177,6673185126937),(178,16174088808091),(179,12252775786643),(186,6203463699599377),(190,19522379332113),(193,2001853407536631311),(195,105667),(196,28501422229),(198,2300825098616352883865),(204,6133638517514769),(207,8670227166728839),(210,21223455772),(211,4510297188409884314),(213,6838365632402564),(216,45121580),(217,1533938089839831048),(218,17062856785944),(220,16309915047562),(230,2003299475244469769),(235,11016496290955),(238,4511847916955588779),(240,2201632750865519133),(242,46486060),(243,5849216727577),(245,32125832847),(247,19657937923086),(248,19662099985430),(249,19662099985422),(250,19662099983374),(251,10066995192540174),(253,3392346054689053221),(260,12047693725316),(261,13632674808991),(262,158756473213214230296790805591176),(265,19662099986958),(271,20217631100425),(272,3842321375841801),(273,65045020),(279,1737206280162253232681),(280,6020720006661430827),(281,938299795181423119),(282,20075359784997),(283,1182384384255813952801924),(284,8596278272615957),(290,12392635386500),(291,15692245061797),(292,15691170269828),(293,15692244011652),(294,15692245060228),(298,8777294815528098),(299,32543459490),(300,10351220965264902),(301,3898512425235590278),(302,22348755948078),(304,4185544952321740935),(307,576366584977766626628279428),(308,24199113351),(311,12530342776454),(312,15829952975015),(313,15828877659782),(314,15829951401606),(315,15829952974470),(327,88108),(334,26487380109),(339,17205014647967),(340,8776950940794018),(349,7261060746520208),(350,1737170469836129591343),(352,16241463478412),(353,25679448719),(354,10492234943190538),(355,12874881522335),(360,23123008137),(361,4511989757319149231),(363,12805221734026),(364,16105367754923),(365,16103756617354),(366,16105367230090),(367,16105367754378),(370,6626779440693293),(373,1737170469835320349221),(374,16243075667108),(377,8316454741559341),(423,3876957330356753),(430,16937804199605),(439,1967304210646059524),(444,310080955790626680631388362378),(447,16449638321798),(454,49102478),(455,2180686582855100617861),(458,23098318353),(464,22279759104525),(469,969608712575065530377),(472,65366191),(475,23800914476),(481,1995748864086720455825),(484,16317982791825),(485,16310720352421),(486,674479280154202090513),(489,20080191621641),(491,31993708174),(492,6556824359491755),(493,16654588274322),(494,28368791731),(495,16655125669522),(499,8597929985124405),(503,3392910798193971749),(504,889431208429384354517533),(505,8385997507206191),(507,8672016297975458),(508,7444245411029359130),(509,2996110820121608),(514,16861685962389),(515,32939009701),(522,5849088813593),(523,17144088986786),(525,32927468181),(529,8775572927375522),(530,32122162831),(531,577218187818277337052182),(535,17061789073936),(537,1025597568283200200196),(538,8315629703550477),(539,2301023187322036889732),(540,27295046827),(541,65621655),(559,2143413593526634614825),(560,8636830850306213),(561,6677211658778),(562,62233132),(563,64583343),(573,7755020111804075),(575,13081982624938),(579,62486175),(581,4440142713309191842),(584,17273598334602),(585,15694128832162),(587,572496128179279692062239),(590,17144231350485),(617,8738874844077720),(618,25146769038),(619,13081841049742),(631,2291293791164639291537),(634,49102481),(637,11406618723912196),(638,5840366359381545476),(639,11406619798702596),(642,13080230441617),(645,16040145817797),(646,15695473642116),(647,31737091242),(648,15696548432516),(651,2198555455842092605487),(652,9999035523676692),(653,605617366651361624988160170),(655,8177644760814215),(658,15833181032070),(664,8600752596816532),(665,1090234499664212929544),(666,2291836020965730766998),(667,15833709498007),(669,11565176787588),(671,27432143497),(672,12186336434820),(673,3419216088935441),(676,13766481745545),(680,8812479994763946),(681,16108059989642),(685,2996110820144671),(686,12874880996511),(689,8812407777757850),(690,8812407777735821),(695,16796194523781),(696,19597012516381),(701,33484819157),(706,8775776530419879),(709,32122936969),(712,2143214871364120891942),(719,7259960962522765),(724,2994940296313369),(725,19257708261896),(727,8671738604387982),(729,12805998934580),(732,11970670340647492),(733,3417908944058902),(734,22279223282185),(735,65373876),(738,24199113355),(739,14589757522462),(741,16797136153241),(742,16796599290004),(743,8072368135432852),(744,1127001570016834108945),(747,2180937797416389265468),(748,49103007),(753,8316454204688524),(754,30652595362),(760,29581473439),(784,8601229854799880),(786,4512261660525477390),(787,65044508),(788,2182526809497419281),(789,1015996634262360830998),(790,16799277072444),(791,33341620820),(802,3418735060472345),(803,3681987592164810816),(807,1749582213826227220),(808,57604848153),(809,4439156313267195542),(810,27829026457),(817,8742729321386152),(818,25028546304044),(820,49152826414),(821,54353567),(822,2263984174132784092328),(840,4123793666625039),(843,17273598858895),(846,1108916345023677606404),(866,17065828178984),(869,3838469593898505),(876,4267729238553),(878,11442150190387240),(879,24755145314344),(882,8530729728574626),(884,8848419869525154),(885,4494115958587740834),(889,17133067337782),(890,3212344186721561108),(904,28395928587278),(907,27291900075),(917,1083159095152816523646084),(921,6597182617747481127),(922,33333215284),(923,1750639671412792332),(933,17213202448024),(947,3417908008730141),(949,17065809575982),(951,17212950832818),(955,14588946967061),(956,4263158245247005),(961,8813030684322482),(967,8386962267920015),(968,33350330548),(970,8777842284924054),(972,17066883317814),(973,8777913827689634),(976,29175136415),(981,8142461598002838),(984,13237654550507049),(1004,2033040360812197000342),(1015,3418938800881181),(1016,159786306414064146735172612),(1017,203559),(1018,7172055114212445188),(1019,7298155903778819076),(1020,16449638322343),(1021,7588219999861902358),(1023,850138490570293909512),(1024,2180919782605562664104),(1026,203529),(1027,207625),(1028,201485),(1029,65100846),(1031,4402422314018318908),(1032,2787442124183280833038),(1035,217873),(1036,221969),(1037,7444245549811274778),(1039,204565),(1040,28506688165),(1044,215833),(1046,21388012040712),(1047,1750498178957590033),(1049,213789),(1053,221981),(1054,4223403268374352037),(1059,44988414040),(1061,201509),(1062,203557),(1066,20493313791503),(1068,20287171644462),(1072,217897),(1073,199467),(1074,13148818067078),(1075,1913118077396995599),(1079,25091881586725),(1080,217903),(1081,14038809517709),(1086,25411275405),(1088,17067426218554),(1092,16860476166309),(1093,211767),(1094,7049264363806857),(1095,215863),(1096,17208108725389),(1097,211771),(1098,213819),(1101,2301059355822526124184),(1102,199487),(1103,204607),(1104,208751),(1111,1839195711235432463),(1112,16861685436581),(1113,201541),(1114,11442425605167148),(1115,11565311006345),(1116,207685),(1117,7259960828305030),(1118,7083676930625537058),(1119,4494256556348623492),(1120,33341614144),(1121,215881),(1122,17212682104501),(1124,31992922271),(1125,211791),(1128,65655527),(1129,4088545417140809),(1133,47270083097),(1134,2236207379969595496098),(1136,4439156316495236758),(1137,199535),(1138,208745),(1139,215929),(1140,201581),(1141,8174891275718697),(1147,16448427742887),(1149,22279762250253),(1150,13689750181400079),(1151,6556823552086183),(1153,4512269854551150759),(1155,203625),(1156,7261129466519695),(1159,25166254494254),(1162,208749),(1163,19523452548121),(1164,12186470390404),(1165,3419214215659033),(1169,3826100923738925065),(1170,16034633436815),(1171,6726064285694489),(1173,2236351638370001181346),(1174,7499699213837),(1175,1750639056296619025),(1177,25282045087),(1180,213885),(1181,22962927866382),(1182,65398985),(1185,65371319),(1186,4294053624159434799),(1191,8776878598490248),(1193,8385585190298159),(1194,32126883471),(1195,2198338930803937926692),(1197,10281332988987913),(1199,12806295993407),(1200,20493046666767),(1203,8777288895781035),(1205,1381111266239533025348100),(1206,2678969353654309),(1207,32944507524),(1208,48842301),(1209,10703685445507112),(1214,23130348169),(1220,16243075664012),(1222,1749582217047980564),(1223,12806294420520),(1228,3418939736209942),(1229,16934037442183),(1236,2960719208271909),(1237,10915272581729305),(1238,17058556313616),(1243,22276404709925),(1244,24471694376),(1245,32121888397),(1247,51207214),(1251,25008567336),(1252,14112771098769),(1253,44060700),(1257,7755018500404875),(1261,2301059779068608195718),(1262,99985),(1266,31853726349),(1270,64309897),(1279,31322889383),(1281,5849081983510),(1282,5849088801305),(1285,1425428596997771807),(1293,65395902),(1313,17144231350473),(1314,62484127),(1328,28491950096),(1331,6697077986373782),(1333,27418204176),(1339,16035841395341),(1343,33330086440),(1346,22590017566),(1351,17143954774724),(1352,3609013347925107209),(1354,6132957785691273),(1356,10386267629963785),(1357,26488166565),(1358,16796192172697),(1359,17276423732878),(1361,16861683075716),(1365,16386290711714),(1370,65371316),(1379,6674118883865),(1388,25144677932),(1392,6677217972756),(1394,2199942180328199199),(1399,11978432912009),(1402,23124058253),(1407,2291601656901175169174),(1410,17006517660356),(1414,28501420679),(1416,28501427861),(1424,28507685469),(1434,13766486208649),(1438,16174089332370),(1442,1737062235410834150415),(1452,27425580685),(1462,8316454742086796),(1464,3392911074172934184),(1465,5921439235773062),(1469,127171),(1470,14680278366460442),(1472,1736990112672209195556),(1478,16662251265698),(1485,8316454739974189),(1491,25011714612),(1492,23380213668425),(1493,16799269720072),(1494,6677205365270),(1495,13557101302916),(1496,51715725),(1497,8530935482505890),(1498,6678143839240),(1499,27425587853),(1503,6678151705096),(1504,19661164658193),(1505,33080048827),(1506,4205110286611468453),(1508,849867392365554577940),(1510,8636213729792168),(1514,11016497345166),(1523,3717098077903404559),(1529,32103242798),(1533,16105367230093),(1536,65367711),(1537,3392911073634973741),(1538,2198555242800705986090),(1545,16309646347919),(1546,17281662946454),(1547,970258039749507813892),(1548,27425577607),(1567,6625951445448740),(1574,17063653686300),(1590,27418237575),(1607,9575584365814280),(1610,1681830378493309952652),(1612,2253715536025596480021),(1625,2253895473235128244773),(1634,24607545515),(1638,19257708261908),(1639,4401293662086260232),(1642,8670227165942407),(1644,8316453934678061),(1645,31320001161),(1652,15691842407049),(1656,16312200418959),(1658,3699591022661129),(1661,13424099674761),(1664,4402140014942677037),(1677,65395892),(1684,2996029417668235790),(1686,25282042015),(1689,3392346048108444177),(1692,16796192158356),(1693,15146924716692),(1694,17139789556377),(1697,48053902),(1699,16386427805869),(1702,2473829706062095981060),(1703,4185967232828887085),(1704,16382399448718),(1707,25140469902),(1709,65395865),(1710,8530935485400226),(1712,16447354001037),(1714,28393105550886),(1735,4293419617457036814),(1736,15694126990495),(1738,65120340),(1745,4476100113207472788),(1754,23380884757065),(1766,31991873166),(1769,38154827293),(1771,8812473800799374),(1784,6677212183065),(1796,23529861777),(1800,17143154705570),(1806,1425428596998037023),(1808,17143679248041),(1809,21586252686365),(1811,46473772),(1814,14458119876249),(1815,2199420568770440624173),(1816,8316454204688544),(1825,4261094912966170),(1828,8319482164502672),(1837,33339512896),(1838,16933228987033),(1840,65369775),(1841,17069305270337),(1850,4185967233640484909),(1854,4258096021861596205),(1855,2180253249584195723309),(1863,33481393314),(1877,17063668122142),(1881,65663678),(1896,32927468164),(1899,3681070253720017546),(1921,12252776573075),(1923,2254760801819425822765),(1943,7614279934628007),(1944,14038809516682),(1945,10280714513697284),(1947,25682068111),(1951,4259468213046563980),(1953,13081841319574),(1955,16451656322694),(1957,7261129063866511),(1958,16448965138058),(1960,62487739),(1961,17209454072986),(1962,11687544348772364),(1963,28367202957),(1964,8315629300946988),(1965,181077),(1966,25140474513),(1967,4758337853920645636),(1968,1792762621681473227908),(1969,8847113526539938),(1970,17271987721866),(1972,33619040945),(1973,10527631930857516),(1974,1006502200585045155844),(1975,27295045803),(1976,20218437193225),(1977,26486067365),(1978,203589),(1979,166669),(1980,16448428265094),(1981,27432946341),(1984,10383794401466408),(1986,13665638520768556),(1987,26488164517),(1988,23932512403),(1989,199463),(1990,24753123380773),(1991,156453),(1992,4263158245243404),(1993,15828877659791),(1994,8315423142519433),(1995,31320001156),(1996,22280833894933),(1997,22962928651278),(1998,8283473964521114),(1999,16037317791366),(2000,6838640511356036),(2001,26757124263),(2002,17075365308565),(2003,55413413),(2006,8811239545853579),(2007,9998210895723034),(2008,10492577332614666),(2009,151333),(2010,16104159270543),(2011,32931145362),(2012,23128252557),(2013,31858448013),(2014,7048716754164361),(2015,923491852253352173572),(2016,3697732239499279),(2018,24336730668),(2020,17142473384610),(2021,11842739051140),(2022,2236207379967984883362),(2023,12814753951930405),(2024,14041897835146),(2025,95927),(2026,15903245291158),(2027,30783392300),(2028,13078217174155),(2029,4185966121084811273),(2033,1173121465285885465),(2034,122067),(2035,19657938711054),(2036,17143691576482),(2037,64087730),(2039,20562049552942),(2041,11839114382980),(2042,215893),(2047,7933291039),(2048,11839114384521),(2049,15828877396617),(2050,11016496292491),(2051,11839786261130),(2052,13013127299116),(2055,3697732239498765),(2056,16868813678772),(2057,16448965138055),(2058,4494221511301360290),(2059,64584879),(2060,64577183),(2061,64583327),(2062,25412061740),(2063,6626916073285685),(2064,4512260422085913614),(2065,146201),(2066,1659437721558722568),(2068,14179604701327),(2071,4293630999377502255),(2072,16796599294612),(2076,13833995626641),(2077,17279518606498),(2078,11422951961),(2080,64584891),(2081,31324447364),(2084,1107159247597303021520026),(2085,25140739734),(2086,4313511271136319141),(2088,217935),(2089,17005177570466),(2090,32128192165),(2091,3500503712831706249),(2092,16447350317199),(2093,17067841499285),(2094,4263158238950425),(2095,15212555105970),(2096,8670227179318409),(2099,13081841052814),(2100,6732608645453995),(2101,3843905110712587398),(2102,7572182309449),(2103,6054435633689),(2104,4186777297999651369),(2105,10915477798539807),(2106,5480285985354817551),(2107,12804953034383),(2108,33484295896),(2109,65625759),(2111,11548799724179985),(2112,28642218644),(2114,50152079),(2115,21314999447078),(2116,1750181518664540686),(2119,8777705244419234),(2120,13696690890888),(2121,444752479405727277667357),(2122,2143215221273492738599),(2124,17144231342185),(2125,65663695),(2128,7982882241049),(2129,16847687922198),(2130,38545963033),(2131,9997661133616145),(2137,19661701529113),(2138,13012452847765),(2139,7047339143139972),(2140,25140739737),(2141,31991873695),(2144,65363615),(2145,6058736368154),(2146,38133316116),(2148,2143214869714853450252),(2149,8847524772546700),(2153,8316454741559356),(2154,15695473642125),(2156,6626779710703756),(2157,12942928595084),(2158,38401764895),(2160,3418941756815889),(2161,15594727956),(2164,65663726),(2165,11839114910340),(2166,33350340276),(2169,13766481484425),(2172,8807101040194590),(2173,13245351814262297),(2174,16313948932740),(2176,10068163423644689),(2180,4294052922707957263),(2183,8671741699261602),(2184,9859944751049745),(2187,92324437),(2188,95919),(2190,12185801661065),(2191,16103756617357),(2194,11841933744778),(2195,7047339142091398),(2199,38133316108),(2200,31855302285),(2201,8597929985130549),(2206,16042699105430),(2208,7223261002009732),(2210,6626779440683053),(2211,33199056530),(2214,9859949053882897),(2215,19662099986969),(2216,31736291503),(2218,12528158519831),(2219,1984368425354149402),(2221,4457802929753377442),(2223,22967089928718),(2224,14038137640073),(2226,185097),(2228,969608712437626052612),(2230,25543392915),(2231,15969947823752),(2232,13081841319566),(2233,185125),(2234,2003297547340237325),(2235,7259957204163206),(2236,3500750621911618697),(2237,8389991567293602),(2238,2180902050222632630281),(2241,3898511326529268870),(2243,17066883056182),(2244,27832972975),(2246,19661703626254),(2250,16248989376655),(2251,4259574868225368207),(2253,27417975433),(2255,16385888058530),(2256,19737279241742),(2259,27425327757),(2261,16448965138603),(2262,16448965925035),(2264,17070931634752),(2265,3068228997557279244),(2267,16448427479207),(2270,33213237383),(2271,31854764173),(2272,3392910653373043239),(2274,16861284100275),(2275,2180937797416389269156),(2276,28367202948),(2280,17144229513944),(2281,16860746704530),(2283,32123213455),(2285,10280714513697293),(2286,10316525698324524),(2287,10280714513697289),(2288,496772189428932916024329),(2289,16103487917711),(2290,8775843361131652),(2293,6555846686560285),(2294,92324440),(2296,7258857692535430),(2297,10351839440555526),(2298,20218434833935),(2299,12674015933009960),(2301,8209522932124804),(2303,10351839440555529),(2305,7472843820673088),(2306,1996037798770669589126),(2309,5478632319866641933),(2310,16035036089990),(2311,12530342776457),(2312,15828877659785),(2313,12814753958238252),(2314,12530342776463),(2315,16448428265639),(2316,10492439491008010),(2317,4474615962535234112),(2319,4438240076619926678),(2320,8385998717784711),(2321,16036109831814),(2322,16448426692230),(2323,17144231342257),(2324,665327331016819347974),(2325,5279627789579062276),(2327,31317904009),(2328,16036111405223),(2331,16034767653517),(2332,12805221734029),(2333,6556273527836837),(2334,10317281478887464),(2335,15897598187146),(2336,5922471102452356),(2337,14179607584389),(2338,25684689560),(2340,2180937797416389270180),(2341,33471426201),(2346,65111649),(2347,22962928652814),(2349,32812922549),(2351,2254040297070268808252),(2352,17074032578728),(2354,3500891359399975558),(2358,17279912333986),(2359,2784865534361105),(2360,11978433175173),(2363,7048441742037636),(2365,6363379435918087194),(2366,8671741968487078),(2367,16860475116164),(2368,7189454645172868),(2369,16310720088708),(2370,16311526185131),(2371,62487735),(2372,10068163423646225),(2373,16864779537037),(2374,5921439236297348),(2375,33350342324),(2377,12942929381004),(2378,16311525660298),(2381,6132957785692806),(2382,12805221734031),(2383,30645766805),(2384,65662189),(2385,7082935832089734),(2387,3898511325723962502),(2389,16860475116173),(2390,8635931589694604),(2391,4312736524929407112),(2395,12118160657550),(2396,65658039),(2397,93871),(2401,54359735),(2402,7189385120389764),(2406,8671808534978198),(2408,6133578140294794),(2411,9997661137811994),(2413,389289453778537003492952519695),(2414,10066998415078414),(2415,28642218677),(2416,17212935597214),(2419,15829951401615),(2420,62486191),(2427,188199),(2430,10281334062729737),(2435,308843015779010921547768611992),(2436,8601441397204130),(2437,19661164658205),(2440,47270113357),(2443,185157),(2444,2319361879430590976674),(2448,3419216096809497),(2449,17143954774676),(2450,3717099727169273359),(2453,65663663),(2454,33080047279),(2455,7984500730393),(2456,4512261660525485599),(2457,65395899),(2458,16866929109171),(2464,11407241090701833),(2466,64609467),(2468,16379843008138),(2469,33616919735),(2471,32943220404),(2472,7444245754626742810),(2473,1659510224232135193),(2474,2236315609435543001762),(2475,17273598859435),(2478,25143891615),(2481,16863704746637),(2482,8178677567555720),(2483,13150431831698),(2484,11016496293518),(2485,7259957204163209),(2486,25282040991),(2490,20081801185813),(2492,2180107296821870860808),(2496,65369759),(2498,17139791915668),(2499,65371323),(2503,8777708197201049),(2505,22967089926670),(2506,8813166785040552),(2508,48054431),(2509,6239131256561290),(2514,27418237485),(2516,3392699276957342220),(2517,3392699266219923981),(2519,8316453933619245),(2521,6626366317419021),(2522,2165429058339360262)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30740,get4 s30740 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30740 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4098aaa4c48ad20b99cf677c9df677a8d362169dee2968ef9216c2e64c490262b08ad677d8aaa73d9df238188422429b4e2b49dea2768d36015843a2169d62360a3ea21990ae1f0916645e89fe3b18ee62daa02277e485b0b9931244ca1a64c490262b08ad60b999562aa9cf677c9df638188421708a52364890a2678ad277a815a57aa00e6f2885a42891727cc9dfa35291423f04a531b888f691c485b97ea6ea1f087d277e9dde216a3a5279deca3f0499f2799aa1242c5c277c8e06655a1a64c4815a09a910a758914a7b2a47232188f624283b2938484334da3ba4ad42e740993122b58ac22b48aaa0b9899e147884240e8a5274a9d263a49b31294c5f64229e4e3a49e45267d3122b58ac22b48aaa17081ba38a9e5274c9e4a266ca5a4b642e740993122b58ac22b48aaa441851e40e88420b99d2e6cc8e06091868e2669cce36090b27b8499b2d091510b9c51e4c48ad22aa805617d908a79180a60918d422669d927b8886642b90ba1f0916640389fe03c8b6a0d782e60c49be9266d31214785f645182464544907273944d210c51e40ea1a64c4815a09a88426509d2e4428e06733914a2418af22cf4843147903a8699312056805617d997665e99727918d424429d927b8890642b8af245989f62948a562cf9ee242d913e1a081da147931205686ee4529cfa3808a9e27385ba49d88ba467899e266832e2108ff5442e0ee8f191560ec9f39441d0264c48ad62b08ad22aaa1a605685c206e8e2a7969d3234d92b642490a64259f1648a90ee3328e3e380914e765910a44191531509441453d97e02a84b2453866a78e88f616f510b454a1a538ac5c28699312056910a6509d2e7498e0634c8e3e486922a7c590f67b88e2a4b99cce6cc915a748510b170a1a64c4815a01592d642490a64259f1648a90ee7b88e2a4b9910a7e799767649e36456d1561b988f621cc40221c4e932968e91409d0263b051571b9a5a1409d0264c45153150924942fc05245590bd40ede5a17d9d31409d02640e90be436514b360866a42ca3fd450c4527b1892142fd14a14785f6454490714789067969ee21a090be4508cd1241c5f674c8e06241503b02a805286985c24559cf677d80564b590927c5a3ea8f99b4e1ab9de640e9c71455c5c2456915646c9b6674c867e44380567c792d546cdee242b9f1642590ea4ad8e2a6cc515b7969d2e7b880567d992d5455d15674c8e063609ee21a090b1455c5c286980564b590924259f1643b9ee24539e3a40e9cad453c9ce19e8749411d0467335027409914e454d87e073514f40990da14785f6452c1ce451c29672a51330a59c71436d76e71c508b6d385f66d8504775885f676450271709026411908a436510701592d6429922a442824677a9df24419df5442db5a6d99b62441cd4290950db7589cce7649d966d092b67c78e29422c5c2014a1a61148d92436866a1b8908a73d9d2e7499b32443805a43c900a3e69ebe74d8a4e3529799422c66a01591064b5909643b910e4428d4a422510f091874d442c66a77a9df611a90924718cd22bc830e24951076d69b4e6d99b5643fc46a7c792e5436e1a6918815a9a4508b77c90733e69df9411c5c2869924a7589cce7649d964ad909643b92e67619c3240ec6ee09a815a0ff9dad409c5c21509d627339d9276592b642590ee38a92e66d09d8670c826a0ff842d406c24677c9c723e69dfa947889610d500718586ca38990793eac6ca3898fa936ecdba2de4ffb02392313eac61e88f4dc302d8dc1151c0be1518e8d3e5d2aa7e983d53becb7a98ba3ed3b6d16a2de4ed30e384353b2ca7a7bd40037d880027994e930168d267afa2ca8fb44b729d813229c8a8a12d4e8f01d828e8fd4e6709aa32d241dee297b890538ac24683a41a701981a627d41ab01986022ac87427bb81a9370c27604c4d3f3478ab28f04d3b356a1a9333d44253a80e6575419b051823e0664cc361697d6128972d32fcdf62894c6339fa665311c9c23a087ad307cb6e4914c1b01da5192d7ce7e2d74beb57b944e07c962d2f3d43255d80ea5494bc352480ee51c4bab2ea97ce07a81fe52f4bab51996be07c967d2e4cb6651481fe5114b6707a81ee57d4b1f7d685bd0b2c2ca3214b1b58e8eea58c4b0729b943121cc65692488727ce4b03347a7692bfc00a72a4afb17c9c0d0fddcaa0fd9c0d2afc1966b6490b070815a05589092aec092063819652e4a6f29b947a03b94b529bc0e6038971d26fdcae1a69c510d4c35226f8f5290f43ab0d183aa5334a2711d877215b4a0311d8772394865927ec1ea07b97e5275c75e6a34987682823e6d3498338380aa360869a25fd0b212c49771fea6ba153494b1fe9f11250cee23d843330cc94961cd872e520421b92b86a6086441b3e3a036243871a7e989b60ec8aba3d18e720f58b16106463f18f851d246c08e5d749073608e6501bc06e34e45a73e585a5240c93e2d948d3347a42520ccd2627e48072fa8a6d105c9e6105454f3e3854d) (ReplayFast.packedGroup 6 0x88cab23b29de9012c2220129df23638ec1370c03a4ee81c5363cf6e41c404b3b08d8e2ce82220128d521569df29ca804220890712d9d5aa2d99445363c2220128ec23b29dea3709df23639abe2ac964a3f49629370c04a1568ec1363c08a35fdda241c4d332678c1f53f972d25fcd8225f4223088804a1128ec22ca830e708804a3b082222d0855a3988c4e1d1899d132cf8e3e2a0768bd84ca13189c503dc04e03d42230888ec12c1e07695c49bb26ea50d27dcbd62f6873b369a21d133c89e04e42230128222133855e01f8a8e37081e266d8d52301844a1ce8b3605b9c22012855e01f8a8e37081e2354844a37f8d922738d8e4058bca46889ba31a8c7232088b20e5837e3ec473b2a38dc204c813a030889e2a38cc60788e2a2d244cf01284ce2d193ba35f844a708804a3548dfe3648c4e468899e010873a7e289f5273cec6765867e6d944cf34c8dee2d28d3235f804a0888dee354844a7bd8f6e3dd8f6a94f8b9a3078c423db8f762e694c21338f6a2c189ce92f901e38f81e27084e3f2c49cba2684b072c192929c74c1f3549ef694f843a2c48c1d34ccd7e0128d520888c061128e3e2d28a4e29e874234c8e63516944e3f6945534cce6210e47436639a2e68c8b6e68987423818ab234c9169398c30e0929a6e7a58bc9307cc4209299066b49a6e6959ae272e8c1d38fcd521128b2e37f8cc633e8d8e38acbca3ee8b5e9a286ee34b4d7f1568049334d98e68b8ab2689443b10e998e0909995301c65e5b64b6f9bc998d10ec2460929a45088cec210e828e10e804a1578a8e088433f04c813a30e833d10ec43a3b04a6768185d268b443b10e804a8d3804a022826a079855a29989f61c395cd299d3ba2d1804a354844a3648a577088dfd10ec04a022a58a10e81c6054870e0798ec227d855a5734a53146850276349f713c89f627fdda231049f713c850276489e776889db3e69d99268c3fe10c499f3f48fd65d244cf660996a2db991110ec04a022843a07381c6008803200e81523b084f2364a4461398862133490709199bd217cfd22174753532868f3f394c510ec04a022a58a071802205481e610e95ce3b09f3e1c4443b14a80490cade3e3e69e350adda0668b92c266541e7602867619c9b65077ddc668a9e4e3659b5d012c04a13c81de079843a0ca9d628e09dee2a382b604e443b07981de29593110cac1e602f931201d81de01284f204a82b70e39c71079c1de4c4913201281de73d82b6170a1a668284fa758851677b899e13c931205681e607042b70ad8aaa0779df68699cf60129a0a13e9d621459dee267805677c8e061b787c20108fc10adc1de68281de4c49132077a1a673d804a13e9d621459dee26784f24c4815a07181e7003a50e91141df0778e2a07941ef17d9e4d079c1e62d081de869804a0b98af226784f236485c24c4815a07089e6003a57613a41e7077804a3be850e4c4987e9d241df01293120ad81de27f8ec2147931206e84f22a3813a3fd8ee5077c51e4c482b606e804a13ca1a60b98af249281de6779b32091899e2419d21077c4f24928daa2aa843a1439a2e68c98f66658e0634d8e3e1a3899e4869222489922a2b49a2244e91c67ba90f668989ce4db89da01c8cd2398875227d81e607781ee35f8c063fb89a20ca8a650ade1a64c4815a0ad8a51403c28670344b702f80760a384b53fdc38e1f74a530128a5274c850e68c4af32bc99de1469d292bcc5121439a29294ca5201282e686984523b08ff674b99de6cc82461a3899e74889ce1d490ea4718cd22bc8f9a0c39d363528bc93fdd3123b0804a0b984f2869815a1438ff6071829666f4ff7364800e911a5761394a5301282e613ca1a64928ec10b9d70214384f667c404b0b9804a6828a5238ac5c24c492fa8694a570a19c71294d3120b9804a682807677c9df63819cf6869815a0a381c621ccd362aa8ad238f90de77a41d74b99d85012c2e60129a320758ec1216d3122168ec1012d3120b9a1a601285c221c92fa6774873170931286985f64be9a2d0bccd4201c89f698b9f19012d3120128ad62b08ad22aa82e6869815a14781ba0bc994274b99de7498e0634c8e3e486922a7c590f64b99d2223d88726cca3ea73389ff1518ec121cc6ee21c95290bcc04a0b98aaa4c48ad20bc8ec22ce85462168ec62958e2a3609f9e242921a11a9f168fa9b59216c56a87942f368b9a264379f9d012c2e68699312056804a68c82b701d828e07141d72a38a5272b404b0b9931201282960a399bd012c2e686993120568ff617081c6012808601d808e6779a2e6699a264b58e0634d909242790a642591c640f922a47290ee7e792e6688885a67c81d668687d20ad82f227ca3ee27f9a293fdc51e94080763bed9de17d9a2d3b9c38e7034ec71a0868e6d04e2b6d89e462a7e3ea7d98469295d9f22a39c32294c56a0e3966927fc0521519a2611a909643b92e6688899f1b893fd242ce0642491c6398486776290fe761485b360868239842e7)) (q (ReplayFast.packedGroup 6 0x50b45df42a9b31110d11268c439b44f9146110839a2969a2d110c44217799dd069c1a679152236919b426d78b226cc521b2c88d7a44c998d485d0163d6a76934acd1e34a9d2d44fd13e79352077039c3213f9ca5480d9de68b85df1779a0547bc2922bf51eb7949dc61a99b5d479cc7288ea41e90880be3d5c1320d08a8a3d551e313884de337800e12451cb6b79aaa1a69ab13fdc07e80180be8f28ff5471c1aa1a4c69279b89bd17ade466b485ea770447f471847d167d1fe13784e2167a68a337a379470cd7644c447f11f85b24708b2335e8d2a36da2e68ed44fb13e8b21471c5b213f91c379486b26d74f1f7a88f1d46fe66634ba1d146cdb62691860e6cc517b7489e3645cc60e6b3516b13784e2008a47d456c47e16c860e79686b26d851577a8a6ae3f0515379b83f5453e6664b3514b1549d911b3c9ba1b3955613a51470669d9144fdd2a1779dc513ec4fa13f850a677439b7969e4e74b9dca68b9d9234a839944edb626cc85de6d2513334a851691e87a5444da0642a9995442da0668c86a66654f2b1a699f113edd2a68a84fa7634d3f2d68f2926fc9be70c46934428d3e7658692773510b76f9e3a1a69d852d7d1061139fca2d7a5723d4835654f8bd60344b5f7d184e23d38b5d441dfca9438fc62f69e5d433e1e642bcb2e9b54fdb90a948a9cd4d3f1ab86a27544bc72c9929e2d24b6728e86632908b4916cdd321ac9b31154daaa1839ccd11fdade1ac9a45100c6622f141ab06a9d9675486a66d041ab06aa2121a69b6506addce1ac9b49069dd261779dc1066dcce1779d51051c08a8d381ce0719daa170815238290ce6d3404b0128e8211181aa77c8c4e0128e7239f8e760c385522d9819a1009abe301814635a809a7c384ae768847d051c1aa77b84460128e7e3ce9df277a885e0698e622ce9b4e0519a0a01f813a30e917d100d01e41c419b2d981aa77c84460128e722fa855277b8d1e3d684f2228889a1ea804255aa70214a85567589a0a35e8db648284024049abe301804e16c92aa170819a6d34403655808a3f6857a42b81521008bd344881c52d9c1aa111804a1549dee108a7027e987aa228a42e758a3824e547ab10a9c71154c4460128e723138e7e0c38dda37c85521ea8bd22d98c052f4ce7639f830e3768df239c901e2f494ed1eacc4e39d8e7e0c38dda81d8f3a39ca1a61ea9311051c14608f8d3d069c04a39f830e1118f3a39d8e7206a9df277b8d1e3139c923988a4e49e90b26d3a02a444809a05185c277a8ab206950ff13e9a09261c9866af50af3f6826a15e50a76308fd66394fb34c48edf0a3856d313c44a114a1a52d8d2aa3f684391eac15a3db86f111fc7fe7f544238698e262eb41ab0128e8206a8422111804a2fa847e1ea885e301826a38fa42e82a9285217c44a4ee8e7e3ce8e723138fb62c7885e2d84bd31ffa6112c7cd662bd8f7a2f48b1d2d8d3ba3138fb61128e7e39c84ae1258b620048b1e3bf8fb1313c44a55aa70e8268bc91eac44a4ee8e723768bca1ea8b6742b90791eac44a4ee8e76376a0767f48e72301901e53ba46e984918a92d87aa90b89c6932820a38f4b1f2d08cb62c7447f10893ba0128e7206a823a111a1a64c48bae0569ac29c39fa617093923fc847e0a5826a428447f39f816e9c388f23e3845239d8e723769fd23eca0923bf8cb506ac04a3a084221118b362d08b4637c804a2fa8e7221d9ef6226956a14a81aa301826a38f41ab15580422288df208e8fda11f842a66f9ca672a9a6e7288a5a06a447f3f685561128e763ce8e729c0a35616f92aa11f802200c82ae12b8a4a9b383fa2d88ede3dc8bf92c7c16e0598b1d21dcf3a86993122eb816e0a5828e9c38f8e15b887664b88f64708c2a32d4423108804a3a08bea31387361cb9441108c04a3a08b661118df20128f3a2288e7e10d889a55a852a1558bea43f8c061088e628d5843a42950ff14a804239f830e112808a3f68e3e875815282ca05211f81c69c084029b3a6129a791212fad5ee3f595f92d9c04a3a0a1a60128e261118bae108cf3a2288e7e9c08e621089b0e2d98bea1cd90f73f59455313d5ee574873251344471118c4d437d0de13d850674a50df733851276350bb17085b142dc38210c50b3768927942bce7e0c3844a3768bca39da0763db8fb2984803216687fe9b350a717090a37299c327e09b0d427d85a607a07a631509755e8fd656550933f59439422cc323fd809a30ca6ca01f8ff540ede426d69f8276250272ea9b0d407c44a80aa5553fddda283c4cdb80a8cd93f6c6266b04fb339f830e39d8e7282986f22f2499f2679015217c7fe208a6111d4c85e1d44f8b66291ed3d2ce7e0c38e7639c84ae829a0762d892053b9c30e112a3ae8ad8e6308ba0364aa42433b182423984ec76b585066aa4e636d785066d04e3f38f9b4a19b9b4138fc6725a2487b21e8f4a5c649072419b0d307dcce6cc9d2a3489d35267cc1e1cb899d307c7521cc8c1d38ac07e92048c320888c1) (ReplayFast.packedGroup 6 0x147899e27682ba16849db3ab802e1dc851e1d9899e13c854a34a499f159802d22dd11279b9ca9217c29272a46cb015a4564ad460f5238092511450711a9a2513eda6e08f9b0d0cade6e66f42434808faa68c413f04f80aa090915245e413f677860e66340bb02e99a900bc13e1418ec213e832a00b804a0248e7e3a097265ba86ca0a38c0621793111b2c09251e8ed207c9c3271c9b0e19b867a2c586c915ece3e15e47df01fa4fd1d0d48251d942a46d83a23e0a4f5185ce3e714861676f46db35c9131142ddf27589a0a77b80aa2c0432b04f802e1428e5e01280925cb8e7e5c9832a51e8b462d0971e83697210cac02e04f804a024850a13e8e825ba8e7e5c98e7639c93465cb8e5e313869e07c965e600a7025c29712108898a1b1872a2d88e3e336832a0ff8c591b2dc528429dbd1b1dc726d3a10a77946af77c9a0a77b9dea1a4cd1e296805a60b46178ca9211164df0210f450b141813e3b0417f7589d92411817e73345073a9813e00b84fa313804a024934670845034c48b4242f44fb00b8d31133ddf234d9df62d0826a0749b4e17095328fa424338186ae25f417f0159ed904dc5c2070409b84a85061409a2900bc17e00b809a0a89c31026c13e00b9d62764817e67c82e629484fa354a53e04f804a024809a6aa813676682427c3a36269c88b5090dd627648602147804a02484822d0a0861b141373549c32654882222d837a0e48b4657f409b764808a279402f05f813e0268242141802e0a89ca500bc09a13393da01f813e31399b61ff850a37b8f76227813600ba11d142c4ce02699b61ffa45e354a53e4f6813e05f824204f8c4e5bda6120a382762d18c06273a72a4058c8295d859222c84f7781a0ad133c13e05f809a09084f64039311090c2a271c409b05f813e1028242012809213385023109da2026808a2d08cd272d44cf0129df241c8092768809a0228b4277a86926af417f05f84ce67c8ed270c44cf04f817e7589d921858a5213384fb3db89d9133cd5204f9d6231396f6267811e10b9c3105fc61604f817e09084fa14184ce79393da3e69e5513ec4fa09044cf66d8dee133424309085061409a2a3db8c41090ddf2682850a3639ded088c43666f417f185813e08886ca30186da05f8ec22c582421d4417f01f8d522a3813233180ba030817e60aa7291b2c13e18582221b687421b28ec11d0c13e91b8ea63a38626910899d1b6c4fa088c04a1b68222141850263e9a2a3548ea666f84360de839257f8a4e29e8741088c0926559df26829abe1429dee3549c7210d837a0e495fe2ce822272d46db02286da14089fd1b6c08a35f9df11b2ce82267461704f86167589cce0b98ed21f7461704f840a185840a3b49c0d185c4f613eced271c440b0b990fe73d40f702a80f5087cc2a30c904106acc6a865413f04f81aa08786167b9840a1da8b4266286ca13e8d311b2c6161daa4763e393ba1148f3a4539f929c38e264018e7e2c744fb11184fa0249d926aa86c776286932ac9cb5102c51e1df86c21b186ca1eb943610b87526998445087c1aa04f821e34c9396024840a1da8776147914e8d6a3ae39fa70246ca64a542440b06a84520878d324e580924d19f923d6813e51e840a5c886da47ba1d299985c21d78b2a34b80fa1a497251b6d47a1148d324d19f923ce8f5a1b28e7e1df80fa3989726170869307c9221102c09251e8f5a0649ada6aa9a926b59a6e38e8ed2486421f06a845204f821e1da87764ee998a147914a13e9f9210244fb40584a211180923cc8cc1102c2a613e421f3af840906ac13e08787762d0851e1da86923ab828206a46932fa80925f28e3a2af44173f398b5087ceae105821e04f84021a4875e112937e4059f921b64aef01f90b20cf441704f821e1d7840211284164df90167e48eae1b6c44a68d87fe121882227da11d105ceae06a421f1df813e100844a147923210592521b6821e2bb807e94682160e3a2d92bbc402112851e48c84167b9a0f680c811e31a8c7a2f68bee3548aee2a58b49494c51e48c8c461df523310ba75d04fc29a04f815a1878faa89281c201d8ebe13e91ef1df86c244f413f04f863a14791ee04f863a481c08a48c8dbb147877e311842e2bf45a30738aaa168a1d613e92020238db904fceae04f51c700681c5102c4fa3b4920504fd25204f439b5f5809257e413f471839a3af9a368748f3a99994367f28c8249b8b3a2cb8c3249e88863c489c6227a51604f84368bb96e68b7840949bda3649b84ce13e526f03e81aa84289bd49ad36a3f59379494c2921dd9c61471c39a47190150e6c75e1da866a1478ebe0738b3a2b481a67de8399491c42e66c4f1f366a36e13980227e99e991addd963c79d861ad9b41490c28a01da4ed451d14e405513f50d8d3144ed952650996a65b82f329682f13cada063ca9a3134ad13a44f914606a80ae34a921536ed13e45181a634a8d7a2968db948fcfd273152277929d8a1ac9b59444de5a76486ae78d4bc35488bc2))) (q (q (ReplayFast.packedGroup 6 0x764813e758804a024802e13c817e30193126aa860206d9d8e051a4161d69b4209299f270c8b1684281d67654147347814505fc17e06d81c200b41b700b8df201c414743c90ee48391d236f8db629381b6332407304f802e0518072155931101cc14600b8072070c28e155855101cc14601d8006764813e758804a024802e13c855e3788df6733904634d851e070823a06e9f7e286807276241c304f800600b81461579046147a1a6056807676481c63a982b9051c006764813e758804a024802e13c99f2051856e763817e6aa824a180875a43c9eea9a09d8a1d48b422d19ef505fc13e00b814615b808a0019d927638d1e67c9d6213c817e75485d23828d966d0815209a97620719d8a2aa8ed905fe34e2d080a9051c13e00b817e05141b72aa8ab27bd9d8905fc00667c813e758804a024802e13c855a733817e41182466d09c328428ea6014886676541af10e8985035cbf603540f70108fb902ac15a189a249013e4da3ee400704f804a00b84f20018c064c481b62d1804e3d68df23b08b427bd855608e80921ab81c2077827e8eb85c21d690f24839eea40280aa03da2fa06b9e4235e8d1e36d41af9a09ca502ada2a6898d7a3498db5013c13e001931200b855600b81b62d1823a04f80064c4845a301804a02484f206b8ec22d09ef61ab81c2077a3ae4aa85c211d875a43c9eea40282f202a804e03c835e7e988ad0bcc09268b8cd268991f662d8ef260441df0708092077903a1d6806643c90ee40290120bc80f62969e4e6a69b5d0bcda2a8079995077cb6e18081967939b62791867e67a41c36b59ada66386926b441b704f80064c4802e155813e0018c0606b8ec23899312012802e06d8b2a07088a2223889a10d82c671c81de24141c32ca8c063b08e264c4849a2ca8c063b08e264c49a0a6af875208f81de6d341b706b813e00b80063018ec2389931201284f206d847607082f2228888e7248b2e10f82c702494c652794320b194a50bcc02e04f800606b81c24c48c063b08e260bc8b2e126c75210fc1de10e42f304f9c91077c6f63b941c36af81c2228843671c41c3682804e77b9df2347804a02484f27248a4e60b819272d41b7024851e8eb8aba6919abe6b5998e10e867e1d541af04f800600b81471569311007c0aa25f400704f804a024802e13c800608e8b4600785c206e81461899ef606b8e660a3857a1ab81de1429f8266541af051855a00b4147001813e00b8fb2001801e00b813e06d81ae170828e13c8ea6051419b14199dd051c14614082f1051dcf61339a09007c006007808a051828e2d0826a8d38499051c01e00181462d0a34d051c01e02280060518b42074414700b8df204f815215e90160ad870d007c00604f802e3ec800604fa1a64ee815a313802e2d096b2007a2f214784f20668502436401f3a09ac1001c13e00b84f2007855207085c21898556022804a024800605181525d881c62aa859210f866a19e866e185443f02a874a43c90ee3f991d210f84b23329e4d164ddf276a9dee77a8d1e3828ed9051c08a001857a1429df26d39daa77b814634791fa3829f09142c592077414777c814635e9ded070c01e154808a00b81c2875815a155849b04f857a1478ec200b84f216580aa0ad8f5a226850a12681de346a769165ca66682455304f8ec200ba1a615b815a8b08b163b48b2a01280923a084221c69025007c02e156801d0c1cfba2a8a0a50adce8240540076829a2e681866e1d290f243a90ee3f990c647482b690c815200181c612c8aaa332401f00b8df604f804a02484f2869815a00780768b081c21708ea621682ba6d89df20c19e590aec02e37c96f604f8c4e93685c28698df637884f22168fba8298e02165901627388724ab401f00b813e8698df23788c4e00782ba1bd92aa5bd8bca39f89b608b42bb007802e04f8df23788c4e0ae96f64058bca84292890aee1a637c8de231386ee5bd8925007cea604f802e00782ba090842e37c8de231381e231190162f2871a273896e2eb901a1b1401f00b813e00785c213c9a0a0bcda2e6778ea60149a326898682360890a11a42bb37c8751007e1a60568df23788c4e07381c200787522f28b2a0ae86ee2cf42bb090842e6968c4691c42432419c71066cefa682413f04f9d9200b8772147819a1528551066c02e1dc87661de813e65481ce0668e2e3eaa4722b5914623d86b5066c02e1dc851e04f9d92152819904fc02e1de802e1d9877209082ba04f82f28eb88b645142f31529b626b6877214787661589a2e08f860e3ab915904fc02e1dc82ba09082f2152813d0cac32a688413f8eb851e13c9c5e158813d0bcc24200b854a0bc45a31aca7690bcc77214784f23ab91b202b9c5e4568e0625f42bb090802e1528401090c02e1dc851e1d9899e13c81ce2aa82ba91c8e2e3ea815a2a0a24a02380762b58b2a2cf91460bc824268b42f348985b244e85a20bc9b5d168c6aa1ac88f678e42430909a2a66586b234780ae48542bb00b8772) (ReplayFast.packedGroup 6 0x357851e124873e01f9d623ac8099077c21e47285ce0ae40c307781b686d80c20aa8df23b742bb754868277342ab03081b686d826a09c42a711180924fa8fce4fd427315e870e405423f829873904bddaa77d898268240c306da1b6077800609c8df287488a215b8ada01d82a603090ae85b40c331e8f3a7f2800615e81e208f80c230ca0c1030c12e2d280c22c942a701d870e860a4420a0c152951a16d09cc1b6001828209c8e5240587521ca821d09cc28206da1b60778006405857a8cd82710a0c1b686d80062b681de06da1b61c3a33600196f60a08e4e391815215b91c6013e0a6013428305481ca01d82733ac856d091c89a68d423f3ce8bde2fca3a2369926a81d41e79d99a6d077c1b6077823e5b881e603e857a09889bd079c00603e913e34c857a087a1d29998f7e3ac8ada0918e4e0798fd60cc41e725b81e60ff92a5091c51e1ca872651e423f06d8006088ceb2080421f7589daa1a69df5077c1b61c381de5b8826a06d81de5b8870a25b800634ca232270a1d23ce8f7e8df8e523938eb20798fd64d394824d2973e5c5966612aa4de3698a425d041e73ce972e4d097224d1947a5c4965e12a8ba23698a425c941df06d870a1c381e60778272097a1b1080d0de758a38277b41df06d81de19481e61c38006394a335079c40a0b99d61077c1b61c3851e8a281de054a1e601d8b3a07241df10285d673341d73f5948106dceba00140730988071000c6761d290f243a909a4318001069d14e1b8943503cc1e628b407303183fe94d4057367a5cd012caf273d9a0a1459ded001c006077852a0698e8200182023e285c201c81b63e581d62d08b4608e8e7239f81de13c8d9a01280924c484220a5828e1c69fa613b80a221d9312015a1aa9b18d1a31080f21d690f2426a3be74b8f9a74d40f377c9cf61ea835e1b24057070875a43c909a402819a087835e03c805a0159d25087c8ae1f09caa97e9c0d070dcf66829dea070a451075c1a63a08e7e01c8006366804a024821e3e581d66a1871a80984ed087c1a639f830e3a081de01c8006366804a024844e8698c0614b808a4dd81d66a184ee008802e6368e5611d8b3a2b08ad681d8bca3d29ea60fc82421d488a20b142030778072001852a86941df01c80060698d9a01280922128e7e3a084e61388f1e6a18f528698c060758b462d098320778486010a0aa3ef41df3668e82139802239f8e722a9802621284e26a19fa60ef8f52003830e1138496345a0763d2879e7a98f0632d41d710b9025070ddea2969ded06dcea6069c0720018ec20698c064c4853235481b5069c00601c8ec215081c201c8ec200181a606d8d4a0a58c59070c00601c8ec215081a600180723b08546113924a0789d1e1d4824210b8c466a1a46106dd24a0788d92113a0762f2a5721b8a461069c00601c8ec2364844e869853235481a64ee8b4629541a701c8ec2001a1a614c808a35481a60c38b2a37041a7364844e81d830695c98da911407301c853600140733ab81a601c81c200186be06d84e6008a69106dc1a60708006136807200186be06d41c300180721af859d069c00601c86be051d98a45a413f01f80be3d58e2901cceae04f87761d7814600180721008ebe65d852606981c268b41a702f8e2a01f81a604c413f3ab851e01c800610085267b985ea0519dca3af9e4e796813e07582a62d1828268b9b6229686a65f1809257c41d7001807210085261df813f0519dca7968e0e147800601c84023af9e4e6b6814a19a876a1b4923204f9b620f69a2e48780a608f820248e41473ab814505fe3ca45f4147051877614782aa2bf4147051817e3af800601c8402149875e070c1c21d7800601c8402149858644141c3100800607881c28748f3a68d8c7a320848205c8b5e45f90b208781aa2d241c300187524419fca13e886210d8392797414705f800601c8402149875e05180be38a807e04ca0069078c360d08a72367982a95c414705f875e1708ebe0018072100852668a998e070a42a051889208841470519015070da32110910a435860e48a8bea06488d105fc51e01c800610085261df92321b48c4504fc52611380be67d99d233786ce908407304f885e001853604f80723ab875e18e9d2e17099760019e5a3af9e4e35d817e68ba23a49081a7908a41e0d08a8a7ea417f14591323d68d3101cc02e001807236686d6139852605f407304f8ebe0018072149920505fc13e3af800601c86d605f407379381ce2aa851e796853a2ce81a601c817f14d877d01cddca383866a1d9924201c9a2d04fceae04f4147681814668c413f00185360a6800604f86d20548fd9051c6a20ca413f3af829a001813e18e875e051a41e01d91e695c4147170814606d98da2aa8ad22ce81c205f9e5274c9e4a1458999070cbc26ad901506dc006432910505fce0606d86a66d7817e6cc41b77389dc605fc51621041476819a2a1109a324428e0a7f7413f0a68db901cc4ba2de402f0039fe5001c0723d68006)) (q (ReplayFast.packedGroup 6 0x34c40cf00880063a8801e00480a604b9106999a1d2320886213789c6033826504bc76a008c00600480a64f280f6008a26203c812e0a3804a03e412f00880f64ee8012007844e0018d923518b069184023001801202993ca04b80220a3804a34c402303d93ba0298012007844e0018d92351a57681da4463ee800e0088f465d99aba074412f03d93ba001801202993ca007844e88c8c4695d9c220a3804a4c740a70018eba03d8012007800604b8b420298152051a1b5054cd5e4788e5a385a571029c12e03d8012007910605480a686d4153007800639380f6078844e391a0a63eea076368812e00491067f28b4618a80f203e90163fd82ae72e88622fa809232b95425f197ae99097d504bc0f60788012007844e001a57604b81522f286e286d849200384ea2d08cf239641533378d5e13aa1b600882a904be576001801e11380f607880123938e462f2a0a61b88fba86d8c6a31e8c823e1a07605c84d694f88c201087fe12080460b39e062f7a0f222c4117045851a04b998d050dd326cc86a673840a7218859d018c0be30ea409016ce1a18a8d5e41e401300785360078006004805a0a58062898a2327dd406777e996674d4063147852a601405b004851e03d801e2d18b4214a823a001a28a386805a3568e59016c006007852a147a28a38685426a7853e13c805a01880663968d566808f5e066920a404916606982aa05080a620c9a0a17c99dd029c066029809248f89f206740a790d9cb5018dabe691998e3a49add016c1ca6b4401303d801e1508b462d0853e14a84f208e8006170801218c8d3a03c815202940130018e4639380f60078b462d0852a4ee844e86d805a28680122f2a0a69a286e216f405b007853e0ab80063918e4e17080f61508b4614a93ba13c823a11382462f2a0a67f28fba81d84ca368841e0fe8bfa1118c3e0248b6a018805a43c875a77d9abe77b9cf66828a5a8ba424703d82450b9de4a7499e424709a25070da0617199dd00edd2600e9de9066cd2636f8db62968d7668c40636b49d26790806277a415343c90ea42690c6054846a7929b5a42a9dc1054dd321779ce1029c74e6d39a0a02981c1016d09a7ba819a05487a6749805a20c4063018a2d10b1cbd62fba3a109cc52a00740af02b9301080c25e9b541df2288429075d8ce0249655065d5ea0ef417f3ce9485054dd2a11a9e41045ddc61739ad503dce9e001401f0018e9e00740af02493e9020c3469b4403b1719dc1007c01e001803a18a8d5e06d8e1a08882aa3968012056a5061248b4222681961d4403b007800600e81620888e4e0aa403b00e84f2001801e06d8e1a11481e2020856e03d8b422d1828e0a8811608ea1fa02b85c207740af1478e5a02b9a9d03dc1b6001801e1148e1a078808215b81523938e528298fba03da075054c45238681e202084f214782aa0569a9e05480af35580ae3d79a01054c08215b8e5a8298b3a3ee821e2258041020cd46013403b001801e06d845200e85c218c8e4e08881e209c8f5a708820202080fa273847e7584083001803a393801e08881e21148e1a8298fba81d81b618c8e5207582727088b463d685c2080922235c823a19a81520a88081054c202054817e443915e43c9cce763909a1e9422308896f646f86ee50d42233868452829a33e9a299e1075c00600e8e52393801e06d8e1a11481e28298fba81d82727088b6608f403b001801e06d8e1a114851e0aa803a0568162075822234c8f5a70880ae1e442ab0dca23294a41d700181b6075a66609c41d7078851e001801e06d8e1a11485ba7dd82723d69c2208080ae3968b3a2a481ae075947909cc22234c419715581ad02bda9e3468d56680819609c9d6277d9b4e02b85a109cc5f2307421f008a24d020c082077d0a27589cf677d9b4e2a79de9072ddea17c9d25065dabe6aa8d22691417f67799f24869a29054c2027589cf64869ded03dcda629c8661030d94265585f2641409b01f817d007c0c2026807e0078006357844a3ce80f64ee9c2227d855645f40f73ce9fca1558aed026c1b600780c200182ba0268246357844a8748c6a3e19396024934612a89f6230a0f1026c09a758809a03d412f1739a0503dca5267c401f06d80060308d5e112819613c821e05493ba07282762d0801e11d8e4682980f5007c27204b851e39681de1738e027549dce0079a0509cdade6aa9ab2260998d072c15209a821d04bc12e758415308780060308d5e11281525bd87522f28eb2072851e111a10a69941cb357844a3948e46829823e3ee8b1281d8a3a2d24153022864e0548ada072421f06d8271065c1b603082720aa8196405821e0b1826e4a942c706d800606590160878d323ca8eb2294419700180c206d82720aa8196391827626e82aa00196f6357844a0ae823e09fa53e84888b10aeceb2001419703081b600182aa34c93ca357851e124807e11180923aca1922d0819672d42ab0018d324f287520aa8e52111809272d81926af8eb23b142ab) (ReplayFast.packedGroup 6 0x28294c632b93f24fa866a0f4a14e05d98b224982b683d8e522758d4e06a42233f393f24fa80dd06bc18e0d8895a62196360e8805e56193f24fa891282e80de631419b066a189017c18e3f4851e3f3a57688c8e824fb93e65b19886616963608881ae0d78cae0cb898e3e0a23295d866a1f08912572a1ba41f9082419912a49c911e897a18a711805e052878a0908246225931d091cf2e1298851090cfee3fa90d240fa4320bb8eea3eb41af3e0963661696c61d78912561842a86e81ae421904a418a0a22d5a25e03681762d08b360ab98b262f8b46076a4ae629422358d96c60e7a576616a23262189121d4a1ba41f906685398b22ca98be3148b3a62941cf0248445072e0f60478e821d9a631063c18e11141af26383a608c9116449a31a96d801d063c5c20248cae25981ae07298ce07396ca7ae94ca6ab818e076a23224397da3978e7e1ca98c20948e6e40a8ba638841cf02485c225981ae22081ca617839e244a2325f6a61641f906696b82fa4d641cb17089660728fce02496c606b8092170896688c97d6220985a9859082447a0e62258d31070c30206741af02481ae07096ca170897625941c302481ae17089667e9985e02498ce5628c1688c8fde5f641af3f385c2259809206b81c25b181cb1708975070c092244839e7e9a23261697d6985907e419a5ae06dcb4262c41af02495863e388ba10d94c687c80920e782fa418906a08c90528a79fce944896e27e98be2cba696629a29a61641a73098a61067ccb22e7419b811999905cc0a681e94e5054e356455414707c8b564129056445919640b801e8af868209541433e083a240d412f04b8cce03a94f504fcb3658b412f0d780e233341171fc918e7aa40f70c989721e640f31fc91ad029cb8e5b0407352b80925124067519809250f40635ad809256e405b11c9c9a1fa9c09012d9ba71f8516701403b8eba2e1008c2de32b83a2501a04a0c980e6613401f3cb9355004e01262240073268ffd000c1b600780120018002008803a0128276433806686d40572cb8139012df2690a884a7f2827604f403b007801200086fa95d805680b40230078012000884a008803a90a4023001801200786fa00880024f2884a44f8eb201240230078012000884a26e8006004801e1b9a1b635786fa000844e9738cfa249400301880220078012031844e0018272016806686da5368bb96f639f8b2e2ca948a34e84ee3378cf28cf8e5a01c85c213c84460249c0e7149c7272b9ca23508001016c272004801e001805a019d8263938f960884063007853e008801e00480c6001852a228888e0f584ee3378cf233d8d723688d9e0198062898a5362b6a2ee3968b2e1708d3a02980f234f840650d40f337c8f5a0b9888e228889a13c8f2603ca66671080f666f9fb60459dee44c9cf5045c73689997a103dc0f67ed984e6289876603882a55d40f768a99de6829a0668c8d2600040f301f94c227c94d5029c9a250d406300780120f580c613b8cde0188005019c0060078012008852a22383d603184ee337826a018c22286d4023007853e00780121be87021b9844e0018062150852a5bd8fc62498bda2fb8d5a3558e4e2a5851e73a8022019923e3d798a9026d6f62f2406300780121be870250d405b09aa1b5004c0063ae801100ec8624414013016803a004801e018a4229078d9a368809a40580f27f2a69245b9c5a2a4409b007805a00e80629088d9e36680be906a41e004889202696e645ba69286d4063007853e016c0063ae805a03d806200e800602981ae89893ca3ac80f20128d89029c0121d4805b0018eba03d81e2018803a007844e0019c2201681ae04ba26203c80f9016c0f6007844e0788006004803a0189c22441896e999860e03c857201691fe01288921d09441018c01e14d806101fd4d23f594b5018c03a001806289880f603c901600e8006018a26203d80f20788012007844e3cea1d250da68a7f28c7a3858f863758ada223860e27182420fe8ca62f58c3234e8bc5018c01206b82461d4403b06d82ba007800600e806201f93ca34c804a02984b501fc01e113801200e8752018866a06b80be5bd82b695d9fca13a8cde3678bca3ee86e231e8c8286d817238a807e011a4ee0cd8c3695340a78389955018c01e00e8c4614f80121d4842e090403b0ae801200780a600e811602f9fca26e94363ce86e2026a1b601896e5045c0be1baa44a22496e638aa1b500ec0a60ae800604593ca012a232311a5764c740230089cea2968039045c0f602982ba0078116012a1b61b8913d045c2ba02980f60788012007844e0018d5e88c8c4695d943699584aa7d186e254f908a2d28e524c7842e147811671c412f06b93ca01240a7007853e02940cf39381cd029c2ba00784c603d80a6001844e0048ada078a65612a8c7a35682c62f140a703d9436001801e11384c603d81e21b8a1b635784a9008c1c26824013001801202993ca008828a04ba2623ad8ea2033901605091ea4428516)))) (q (q (q (ReplayFast.packedGroup 6 0x5f6827a1e384a20ce88ba0d893fa4fda46206694ca1cc81820e4838e01b8f4e5d98ebe75d8f9a75c406f0078022225973220688161f08ebe6ec994e75d99ee89e80ea29a806e75a419b5f6833a4fe93f610787762cda00a09081ae63098aa93098ca2d085be62d8a1627c83c275a867675640f35cc83624fe93f63a0875e32a9c1203c819a3d39255066c9c20ce8fbe31c8c82103838e22f9cb903cc3622708e824fe93f680c8f4e5d9811e1eba0f63778d4e0858b4a06f81a9037cc0290140973ce87ee3c08915004c01e0638011013c456114854e4ea4023013801e6338886008404f008801e01388867e99889013c022007804e2219589013c022221801e324802201396ca95d92365f6404f00793fa4fd88ba25980f2008c04e0378096008819905fcdd2206817d066d6c6561891258d83ce05098c5008c09603780229c09885008c096561804e0378f3a244814208198c606694c60089635066d72e62980ee616832662998c658d8b420b7836662c40970378f3a013819a55794f205082065608c02025950e06da2323f7954106dd4f20cb8c020729565025d5823008b4e55d8c9253c8cba3ce891280da18255995423e083a22628096425a1c250c8b3655f83c22a696fa849919a118409755d952653c8b4250c809603a91f240c8b2a647957d066c0de3ce804e3248142081819a58395d29909625066c1f63248f3a24481b607e821a820896e06698562d4969d066dbe2066421b5aa83ce62041fb5c4965e5ca924e82041f73248c163cea0368608966170821a58992ea4bc960e574963257b80ee0c98a865138b3658b8b4258a80071fd836600181fa07d82e20b58fe1086cf3a80d8c9206d9876610a6425c441b732489120e881b6086985661382de5e4421b32483265018199081cdee44d41b75ca940a5c241433ce8f1230a8af649ea16a1fe8141067cf1224e419b99098a1050e70a2e689e2286801a84740df22c804f21f804d017dec2011820610d9fb1013c04e007889a633404f226801e063958a61783621118326256988a5019b2a01396ca263958d013c01e0638362256988a3e084761dc8c92111985e4fe93f624480de01390163b8898a0178e363eb8ca249f405f0e88f8246d91da477912641988d621aa25d013c01e617801e0638362256988a4fd93fa0379016262844611d877220587fa0138e4e378819e0698ec272d98aa3978e7e83690a5013dfd64fe93f6984804e47691b5013c3a23e087720c98c1632493fa4fd8912445912623585720138ec2394976a72d80da870856e532849e2cd88524298bb69a8404f373a4da37d804e5d98fba2f68a35007cf5a073801e220805d03cd48a3ab83525229a866c893763e58211017c21a3d68fce6168f2e017818e0d880f2531963625698865f58cc25cb873206d98c63ba8c0a05098a636b80ea0668f61050c91226281422ce98b1050cb4e0e88f8232ba14e418906a41d91167fa92822148b723eb8bbe2ab814106dcf5a3f380f2531805e5f5873206383622569886262801e3e096362448c2e0c082226298dae03a81b614898b2430a0624988941088cfce0178f5a5f5818e0d8895a621898a3cb80f253196360e88f8232b89120a79cb6853906244588522ee87f22cb98bd086c89600741b70e8a14e064906241b912640b88d60968672093419b49890c214840f30078fce3d6818e0d8805e1dd80f222097d625698865b189923e096364fc93ea244985a271a1ba5728bca41f857208490666e940f33d68fce063836258d895a62183a23e08cae4fc93ea06b82422cd98c62d098a662f8b4e72d80f26da401f3f38f5a063836258d895a62183a23e0805e5f58912561801e5b18992859832241f9082419912a414a25e235817615c819a531a14e88898b2280972d066c95a6218f825f596c626496360e88912859907e44a88d615c9066897817642090520c88c224fc93ea1dd82122f289c621f972e0db80ee2d198a5007cf5a3f39586063836258d895a62183a23e0805e5f5891200794c610da7326168f2e262832606698a68a6904a4139116449906621488d6897a14e330857205d8a0262c419b61683265f5895a621898a3cb8f5a58d83a2244a0ba631829e72da14e418906a44590522148b561278cc20368cbd007cb360888f5a3f3818e0d8963625698860e88912561a0ba6318f8201797d6616898a06682d22d198a606d8cc25cb801e03b905906dd8a662f877658d895a62183a25f593f24fa847606d8a2a3cb898a24483262138782091912e467821a23542470c98f2e3089186414911e2d58852036849e15b8daa378a4da2068a5e98489ee3ee8bda2e64243205a071088e73209f9a8506bcc2e0c0894a1e1405f3d681ae01741cb263933106bcfd23d68fce27081ae28294c632a98be063836216398863e096360e88cae4fc93ea19a82226318b4e090906241a87f246198b20ad81ca2ce913e83f98a5090cf5a3f3818e0d8963616398860e8891227081ae) (ReplayFast.packedGroup 6 0x3a8aa600088e22e18c8500fc2ba0b193f60b78dee3db8f6a2288c3a00f801a01783760c580eb0ae82c64fd8c3a00a8b5a0a793b5017c2ba4f182c64fd938202b801a33b886e4f78ef603a8b4201793cd03ad3c64d0844a006845600a928e04c80ea6679a1d0b7c2ba0b193f6228934230e8d0e112844e33b91d60df8f3a3de8f2634f8a720ae82c64fd8cfe00a82d70a78a490b3c2ba02b804e4bb42c73f380ad0aecfd602b42b73ae84010acc452112a52686c42ab57980925e741e31e5848a0228c05025d81e0249605008d6f64ee802202582aa0c38d0a3448cea2ca84ae07894362688fd632342ab2cb830d025c0961f08b7d0a7c04284d40970c3a496278829e4a4939a4bd938669e93e20088c020258b2a4f44097013932a3448cea870905e02593ad0a7cfd60084097025937d09fc9d2000427b73c9d0e1f69b95084db060849c7509dd102622427311491b909bc26e182860669f426f6978612706426709985ee1829c81099dc0617f9c19097da6a69b85ee697425b5cd9f9617941e79d9a366079425732c82b1094c39e96e424f5909769086e1862b89f5d071c036006844a114a5260718e5219541c33e79c89012c04a07099ae1469c15085c4e29189e5e3378f3e9a78f79084c6aa70a41f32658b75070c04a144850e67141a7199865e1219f99017e22e7ad9751013cfce09381f2024821a017833a8259fa688c89b692a82120138bca80d8f46069825208e890e39f85761ed854e0709cb66ab917639781da4058c2e630a112836873262a8d322818dde28f41c30e09b45069c24e2438e7e08681f292a8212024804e26d8bca094823a01783020708f160698b4907cc21a0848092094823a09383b201389b66ab8f8e7e9a23280d890e0d38f4639f84ae15d81f21ed926615391769ae80b6186862222a8de215b41f33f3821a093890e39f8092017800688c82522258d323178c02405800232598c207c8f9e0854253086805e0939eba1d4424f08682120248fce622421b017a702086424303a991d086c89e027421322e821202741f307c873239b42170f1a1c5084c00624d8001082d2a681741f73829ed6162405f01780423a5805e3cea036027c14200089525d3405f07d805e10da7322ec825602484360018002072809e0938f12226927a29b820704e8f9e673409f001800208581ca0c982de090821a394809e3b8a1c5027c00600081ca0248436226927a29b809d072c092081409f04e9755017c1f609482120729b2a09593ba001809222e89b6499a6da80d871a2ec859a01387a22fd820a098826e2f2805e8358486284809d095c0060008fce083c09224d9889072cb4208387764ee80060008b6a32d8be207292e26c89be2085425308480060008c969c0888608583262d0821a090824e3c4889a49e82469908221093c09224d9881091c0928f542430b795c2088a14649e4223024893661d421b024893661e421702489366104213024836a0018002024a702081c93655941fb1c8902107dc0920d8800601a41cb0018ce21218e4e92441bf3e7a14100ed19200ea6d906dc4fe2c84197055819506bc28e43341ab0019e7d066c9ba9a4418f0978c19061c0060614183001883905fc00625a41430018961045c00625740f70019ead03ccdc60c640d338986f101be28a94a973501ac95600040234c280924fc401f616809258440135b18092571400700780220048006024806a244961e9c0a2329999fa657195fa39f96121c99c3a593406b587895a57840070078022004809224493024c2889e53e8006571889a25e95da7f1872e1d195fa515a65695d8b422cd817e01a9646593963e2ad9651001c0120248022007889e53e88ba25985c24c192fe3ce8912860888657e806a58496520c98c0e22695da081872e58f80f603b94562cd8b425938006591406b2268141008cfd6004401f0738013008801e004889e63340130088882008889e007963a00483a20078f8222e8c92063836261780222448896204881a5cc806a5b2a1ba263907e42095ca447857201b97da128a10e3f7406f41983d205d93fa4fd875e084865a3948e4662da0a6853a5c25328c6a2cd8b9663096fa632406b1fe881a7f5801e00888965cc881620480120e88f82324818e0d8985e24487c20ce9f1203c97da128898a01b81165328732060861a190819a62d806a2f6a0622ca98ca63081f288b91f240c8b3a09580ea62a406b61797325f684a226294ca06681aa06b80d26ff9b6e7099c3e01a857e1b741af30d839662a80ea5d541ab61797325f684a226294ca06698b60e4838e03481aa03a8b3a62a41ab67e8f9a67f419b0e8a14e8709aca41840d390b9fca03441830609c2a9078049060c3920e391d679784e265698f21b6993d045c7fa2059f120ce88965cc88124fe93f610787762cda00a09081ae630a0ae62a98ca2d091d62d398b664a89f205d811501bc01e6178012244802222597323e083a20638812205881a1fe9fd67c480f2)) (q (ReplayFast.packedGroup 6 0x9888ba67cd4173013814a07f8ed605095b207689b2157414b3f396c901ec88e01e843e359842280e88a23db81de177800600f809605088ba0d3831205c8eee0529b7105cc09602481f205c95ad052db866e29a4e347814a49681f66e08aaa288407b2288f6e001888e01e802600c80161d883ca1778ec20019ef215b83027a688de55a43037ac84ba8a0a2c101ec3ca3db85de3b08f663dc888e22881de001803e8e9807a15b8d9a0d683121348efe3c2830213b435b3db83ca07788a22238f723d985de3b080068e9807a15b809615f933622380068e988a207783ca3db85de3b08f723d9807a15b86fe55a407b025800601e857e02e835a2fe8a729669e8d185db1e1a586b27194047177800600f83122e284d220282c22e184ea01145f37849db61a69d7517add5e1a09dd9179c8da05045df3a783ae0f4800600f82d69a28141175c2d69a245d322a88ae0e1856d173c4f2475838622945c708b82e9170c35222b45bb3dc8b823c845b79c0814116bcbaa07c8fd600445871619af909ec27a16b9bc61f59bcd16bc7d264c45a316b85a103ec0fa16385b2024965e5c28ece5c7405b0168dea6e345b356981f257440c7031a30514dc5361c445af16b9d3e1f69d1516bc7ea1f49e25168dbd66e887d66fd459f1c08879166d62e07c95bd165c2d6996459307c9635163d66607c972d162d6ce07c98bd161daea1f49b0915fd91664387d2649457b7369b921f69cc915cd99e676455f3a083ce1c441f307c88ba0504537218870d07cc1f23f5853507ccfd607c9fa600741f30738fd602481f2594800601080962448142730a07a0e694fa84d88a2593941657641f30018042759803e30a855e050409700181f2025455f23685530d3831d0d4dfa605041f315780063f581f26068c023f39822050804e1548fd600187627e9979e3f797f907ccfd600181f23f3982107cc55e01385520508fd60019fa65fe832e00f87620d4979e07c980d157cfd60019601154c0065a58fd65a441cb07294f1151ce260f0453b6218537024961d14cd09e561452f14b9636247961d14ac95614a43bf38983bd14bc09224d988514ac94624c9615149e2a24054523129a6d9147c5c25fd41e317081e101bc5c201b4023008851d096c5c209641c7071851d00ec5c200e4153170815102cc0b2147451b170a001145c5c245545131709f7100bc5c200b450f170914d065c5c2065450b1709169141c5c23fe4503170a00d0d9c5c20d944fb289851d13dc9d6147417b05e851d13ac71e14743570d5851d0dcc5c20dc44e7400851d138c5c260c44df170a2490eec5c20ee44db17095e9133c5c21ec44cb170a47106ac1aa14744c71708b3d12edf2a14744b7170a5290cac32a14744b3170976d12ac5c254d44a7170a6b9126c5c22484497170a6ad0c0c3021474493170a539123c5c238b448b4e4851d121e55a1474483170a50911fc5c294042f30bc851d11ec5c291b4477170a35511cc5c2834446f1709f6911ac5c27e844631709ee5117c5c27b744431709ec910fc47a147443b18d851d108c64a147441f189851d106c62e147440f18e851d102c646147440718c851d0ffc61e14743fb186851d06cc1b214743f7170848d0fcc5c21df43db17085ad0f4ce4614743cf1d7851d0f1c5c239641d317081d10f0c5c216e43bf17085b50ebce4e147417f170817d0e9c59a14741bb06e851d069c1a614743a30eb80450e4c81e2088b990dbda6a17f9a7d099c26672a9c0e17d9c7109cce260b240230088271069c02206941a300881a108fc02208f430700883050dac022407436700891410d8c02212a411f008811d0d5c022106435300888450d3c02220b418b00881890d1c02298443430089ab90cdc0223cd40d300880d10ccc0222f2432b00897650c7c022847431b0089c210c3c02211b4303008a6a90bec02237242f3008a4c90bbc0220d542e70089f410b8c02280a42df0089fd10b5c02282942cf008a0750b2c0223454047008804507bc2ca74a81ee77b42cb0b285ee1829e090b2dd4617f9d010b1dd3675285fe743426f008838613d4117355a66903ac7ba0b2409f09b83f5017c022983803f02b82ba00f92ba30593824bb804e837932500fc05e00f82ba0b193f6228934237993823ce809e0b381162cb80e9045c44a115875e233851e4ea811611740eb4f593261128036113845600a936a08d84a207f9b266cf87d26bc409f0ae809e4f382c64fd8f3a30e8cfe00a93c60b593d629282de34f831e0ce80ea4c942df0ae82c64fd93823438cee4f78f263bda13246942d70ae82c60a793f5027c2ba0b193f602b805e00f8c3a3798c92027a1020b393260cb8b2a4f193d64978b424a340eb0ae82c64fd92ee0a79a361d8956a0e793d6397936a25b8c55017c03e0ae82c64fd8c3a33f802a0dd8f3a017809e2ce82d634f409f0ae82c64fd8f3a3438cee3c9a44d017c3760ae82c64fd8f3a4e08d0600680364bb96228e4829e55a8042254809e) (ReplayFast.packedGroup 6 0x2cc17e713404722485f6001804617ea389019cbd27ac4047050800617d80b235988a20fd85de55187de45890fa01188929c0842e01982ea05ea4e102cc0fa05f85de04480b2050411304485b6011817e10b80fa17d8f6e22488a230e80063d682260a78b0a08b8baa68f9afe6c581b66be411316d8892271845d03ec5f63db817e177863e3b08e5e16d81120118f6622488a2025806603e804a16385b254280921a78e7e5c940fb30e83860df807603e411305080469c0842d03ec57e830833d011c142730814203e804622885f6551800e0018d669a7916243e8f669a280fe72e8b0e2d19e8d03fe68a0aba55e0b4404703e8c3a001803e01181a22248c3a2288b0a05f85f63db80fe71391d503fc00655a896e17d88a200f8096244950a16c81f20e7821a0d3972903ec142001803e01185f622887de04480fe0b99e0609b817e17782f20e99c4e160404717d804622888363db8f662248c3a050817e2c2a0360019c4e2d185ce03e457b15e86021fa87d276046036ef87d66ed45f705085f617ec8da9c345f7001803e30e831d117e70e050a70e00092e250d85f61178e767598e1e17e82e255a45fb3ce943680ba70e17e85063aa9c4e0f2927a3de8c3a04e843601f92863d092be67045fb11283327eb956917ddd663e194369c38142117814200092e239d8329117c0029c385290efc45e0ef4183060803d178c5f618085fa1789c49180e75671c45f79d49a690dbc36e72a9c8217e9a7d0dbc5f6184836d17ddc721809a6d0b1c2c678340eb11780ea14742c70b1860a17d9df918ac2ae0ba8065185c66e6bf4593164801117ada4e6e2925a6e045bb68e9a4a1f69a41169daee6cb87da6ce459f15883f115cc5721679e2a1f49bf9167c7ea1f59bd915cdd4a6ea87da746454353c804e561434b0d68cc201383490b0c0060b08537236a28e3ef44eb050822646044bf17a867619b9da5019c06602544a315c999e68787ea668402300888e67f5406701981f204b448702481f262643ab05298cd0d2d60e12895ed0bfcfd275542ef62d8092592422702481f2111a7020d2417b3dba2a1011c0467308141011c82616e803e3c88b860bf83ce22ba0b612f81421348b8a05f89a617795b205e84ea01187063a1830a0bb83aa167822609a84850bfc8263c881420bf853615092de05f85de02c4537050817e17795b23a08535150c3ce19a817e177852514dc82614d826a15045370f38ec23db8535150c3ce4398ec2169882600f8d4a165453714d870e15088a9183d72e02495d90fcc3ce0fc44b725ba6964af443f1128452176418706081861ef42db0b6812e527944e07d842e01c94663e3868e532889a9999cc284da42e183822e18d9afd0b6c61604bd4a61f0944e07d895251994c610b8fce7ff94ca52b843e0b6812e18a443f53181f6519944e4c6896e55a412f85c8f8e5299cc284d88a29999d665238baa08b947a3fc9a5103bc64e0aa407f04b843e18a807e02480ee33343cf12d80023a083ce9748529195c45202642cf3198c6a46882ce28782d63ee465330c8f7a93e82e1193c94e000449b126864e184860a6a5464f45c9d21192c42e027460710d809d0d6c35a5cb44b705f83cd030c4b603085fa181993d141c506191ce2638485d9183d4a651e84a218346431b09f763b0463b24f8ba918dcbaa0248b9101cc93601c463324a8952585462f3ab9a3518ad09250c462305f862a18880aa002993918acada9d244b718a80c1120c4a612084b60588c4518ad90217b98fd189c1821f382a9188d93a645860a64b45173f29786125449b74e9ae61819e350efc49a321415314581523ef83be2f993a5187c48e23d86190adc2b686d43c73868d5e0f1461b12384967d683d9185c09600042ab18582aa5a49602013981d0aac616580861a185981e01087620a79a3675982aa6058e5e25b81fe8d08425186ce6a185c0923f596050f8cd0e0f8455f1278615154cc2a15445078e385d909cc45209c43570f2835503cc03e03c423b14183fd032c0ca536946e07f9499069c32a0f381a504bc23a10f809204b44bb04e822e2ea999210fca6e2f34417105993e65285fe650441710585ee182995d105d97617d99550f8c2e21ae43df0f884160f799d5105c5f617f99dd0f8da1667985ee68b43df1829a09097c3de09785fa2be43df0979c721819c050d6c04e574430358e804e63342d37ae88ce9214273361827100ec9b600e4233616804e58341f7531804e513417335295fd052c14207d9fa6052960e05c985107dc142052a5863cc414b20f8fce07d814258e804e05c814a630839e0cba3da47682320f8a61625ba3123b541f73f38c1262a883e58e81722cb98c105cc1723cc809607d8ed6013814a0e788c624489960cb8fce9858c9e63282d207784168408ece62a41df08c91da421a0a207741f7025804e052839e231814200189123cc832e3f383de632907e4218232233906682891da3d18a3248b82d25629b4662d81df))) (q (q (ReplayFast.packedGroup 6 0x136805a9d284ca123844223e8ad62ca84c626b842e1888c85005c00610093120f38016126805e11d83da124849605a9bae12d405f0018402129864900ccbaa3f480c9005c0064c484020f380160f689b6192401700193120f38402058801600c84766e6864900cc006005840205889aa192401700180324c483ce100809601780064c483ce10090ba005926642d8006027405f00184024c483ce058816a00585aa271860601797a9025c8ea59e90b9005c0064c483f218984020f38016181864a0ce88962228472133a0ce11b8ce200186561004017001801610093120f38eae14340170058eae68d889a0fc40530018265005c00600585da0868d6e056843e14084da189805a0cc40170018ebe00580523dd85da5478b9a0569e61021c0060058df211e8f760a680522d085da2e6815a11a407b0018001005cebe005402300199b1005c00637c847a37b85da056802214683de005889201f40170018df211e85da056801618980221368dda9d28dc60d9841601188fa448405b21588ea011c7be34083c1008c00637c847a1768dc6376815a0d9843e3da80220348319008c00637c847a176815a2cd80161898dc637683661058f6a3dd802209a8b4232d84e205b93b6321880623e871613240230018df211e85da0568dc63768f6a191827215183e200180ed005c0060218df211e85da056825a2d08469001c00605f85dd001c09a001814201682a22ec40070088012164800601180a225b8255001c02200481f2164839e02c8006005809a66d8ec239781421499fa639f801e162832e26581fe0fb8c5642198a62cea0a28af9cb5008c17e008804601e402305f802201ec486052402305f842a001809a02587620a780222d08b3a050813a08b911a16b822601ea6463bb9ae9008c17e028842a00180160268422008803e0258a7e05088ba23682261548eee0c485ea6dc409b03180920268fd6164409b16d8099031c09a02880f60268006028896e0a787623ce804603180fa095801103ec17e005842202680463ce80061d8829e028896e010a1d239780c610a80b203e810608b82ea519410702680060a780461d880a225b80428748e5e3ce80c603e96be2d18b42018a0da5ae40fb3258096244839e9a9954255f81fe8d083e5031c006010963656d95ee16694f207f8c16312409b050809a27a8059026c0b2026817e0509fa614982263b08e7e09b801610880c62d18b420449cb5031c0b2025842e171812d026c0060268f220058d52008800600f804246880fa37f80c63a982cd03ec55a005409b005817e1168096244809a11184ea3bc8175026c016001809a2b79f2d026c0163548022001803e050809a23683469a282ce3b2960903dc9b605040c700580063098df65e240b302c801606d8439017c38210d401705f80160d483ca031401705f85de0178022001858200580f60d480c622b84f20dd838a0e0844605080922eca23240581062da82f605d81ba09281b203e9f4a72d8b422ea822e6c493526be424b05f805e00885de1608016050a232001835222b838a0e1837603180f62ce8df62d1856e636a30506ee2320088b2a2cd8e7e636a30608241b305d90161118092021800603e9cb62d081b2246824905dc44602483a9041c05e05f80221778582005814288c901600180420b08446024835222b838a0dd80c603d803e3c8961a8d8a3061748de20d184be17c40676c186166c0401701781ce06e801610b8142016c022001a036243854e26da23209e40170ab800601081ba008817e177858205d805e02589120d480c605084460ea9f2213a8b5a30b8106016803200583b6019405b88c8bb202580060af853601642bf008817e177858206ea536017901602580068769f6e13b85860828e7e16b42af001805e17041bb001805e170802205f85de16081ba01781420899cb62cda2327e99eba4058b46044c3aa03ecfce004801e16298a63cb899624b405f05f81420018042874802217780fa7ac845e3ce80460259fa69c088da031842a01e805a7f5831213480f630a893a0af805e37e8bfa3a29e8d03ec17e03e811216d807903ecf3a0ab8046001831224e856603e42af01180060ab876e03e42af11780460258436179805909ee28e39f857509bc3ce8a84257024809636c9585092c30a0958315049c71a0f5890d031c006229804622a4023001817e050802223780a23c88b5a56ca03a177841a0fe8446405809a0899fa68209ea23398d4a3588bda2fd8e5e39f88ae22a82ae0499b4672489de0528012007858a629839e8ab4023008817e80e40237e98021026c00600f8099028c00655a402305f88e623780060fe841a56c826e22a80a23738de200840a300188ae0d788aa13c85de02590168208bda2fd8be60ab85a215c827a1a1867a15e853e8c180c612880a216e85a609286c90abc00622b83820e185d22ec80c618a426f001956a2378141086cad2023847d06dc54a0fc417b1ae82c9044c00601180fb0d488a5) (ReplayFast.packedGroup 6 0x8e828a1de82e63ef850a035402f0278086118802e2b4814900bc09e02184620308ae63568e4200b8121027c2562b981b1021c08639c8e420308c8231f8e3203d8b3a3408cf22d0804e065809d03dc0863908e720308c8231f8e323408cf23388c7631b88fa23d818a03d410310a8051021c0c23208c7631b81123928d6a3588d4e283808603e80020b983ba04084c1044c0f2030802e0448ad205d41130308c820b58fba12b833223b9fd600b8ae6048882212a402f3208c7631b83ba05a8e8200b40c305881120309f4e2b140c305881122b480c23a8814d058c1d612a81622d0889a077807907acfb60cc41df14a800b0028445075c1622b4814a1de821a05fc07a0318529058cad21188b422b383f2052414f7f28ac5030c14a0308ac5044c07a3e38529039c0620398205034ccee1128d0e3c680d103bc1ce03b83025b240ef04490a603b97da07f814e532963a2d18b4207580620bb8c96304908e92b411305394ca0448b3201841130c096ca03b97da58e81d63048fde6179fa6044414f03b97da0c096ca58e81d60538b2e03b97da0c096ca07a81d658e90a61a781622ce82ee84481de1a28425058c0ee5f6963a0c096ca075814f0188c120538fde09d9fa661740ef88c80ee58e8113083807903bcfd6075404f05f816201384460588c9203b8232044812e01881529908541058c16222e81b5044c16222e811205888ba01e852e013889a11140ef05880ee01e41db0d0a74903bc0ee22e852e0138445058c24614e826609189b6058817e80d9ea226d8bf67a184366ab81f60e681da05b80623978e7e15d98be8a3a72622591aa04b9032090416305880c656c426727a853a091c04e0918fd65854247013a702111422312c805105fc17e085cfd606dc52e01e417f9c081cd018c1b601840ef221800d018c22208597c605f80ee0189fa661389963f3824662a426310a84b9091c0ee018817e58981525639575088e232085d626088807906dcfd605fc266629412f04b8fd6183412f04b952634c8153227800d04bcd32054807a39fa66604b4153183835a59795d2325839e5c9815251e958e25b817e5c78b425c8a0da397943505fc35a59795d21838c960e781522d19479054c322852a20104bd38e091891e574411714f88b103fc42a07c40f314a8079037c2620164087052851e03e404329184d6369403f0528086000400f55a9a360a7862e0ac8f3a00f800e3de831e37c8e9a21588a603c88ea03e81b605f400f01e82aa00f834e0af956a1d8829e18b8f3a017a702045800e0c48152010822e18e9b0a1f29ae9010c05e0aa8b4624f82ae0378531003c8a200f82b20aa829e1d8805e9c0862e55a834e04582b62d082be0858f6e0108f3a03f837a0e3800e4759372542893e0cba64a5c8a0425c9400f68d829e0ac8f3a45f8d660038b469a79e8e2fe40ff0aa803e0ac829e1d8805e9c0862e55a834e04582b668d8e7239d8f3a04b917e0da93da03f412f00f82b20aa829e1d8805e9c0862e55a834e04582b6085896e04b85ce4dc860e542893e2d1832e037933257442b710b82b5045c8ea203811603e42bf7e981110adc22e18e9b0a1f287c66ba88366be42b30ac827b09e82a90accc3a30a8bfe3ce82aa0449fa69c08f8e730a13601e82af14c8f8e0ab98ba5f4a6625b042af25494f23bda65d0a8e6660a6d27a09fce7639c82e109ec93e01e42738c3985909acf5214540a7563969e0c9958e5d680a5099c09258f425f013852d054e48a0174113017807903dc11203d8f8e054400700182b5096c0060b14257001843d092c00614140c300180c108ac00610542270018645086c00619241f3001825d054c00605441ef00183dd069c00606941e70018489071c00607141e3001827d06ec00607b41b700181e106cc0060ac406f001806d060c006096403b001803905fc00613941770018c0505bc0064994163001a6d9057c0061f8414b0019311050c00673f412f001a03d048c00686d4113001a0bd041c00610040fb00185d903dc00623f40ef629804e58940eb0a48021034c45606040cb3e1812102cc00610f8ec20be8b4902ac0b645b8229025c54a0fc840d022c47a107402f16583c1002c0c63e3842e02ca74a14486220028aea2b28e4a390815e0b583321379ed223c8095002c00602c802e13680c610b8f8e00289b20f3830e0228045002c0069d2802e024a5362ca8baa6c39b1a002860a02a9af902cc006031842e02c864a06d836d02cc0c610b80b23e3a5423d18f4e3ae809d02cc00607981b6178409f001842e02c809e0db83420f140c7001852102cc006112845207940a302490f5027c00610b825d01ac00601a92ed026c296014409710b805901fc432016405f5d3890218c405b00185c9000c0060059246000a6da14a4047001842e09940170018016056851a01683ce0f784161408626136a74a2b58b3a0178c8223e804603a887e220807d017cad605683be3e39121016c006005815a1408626)) (q (ReplayFast.packedGroup 6 0x33ca27a2909faa08f401b00380ee01e803e907822e00d401785c825d001c00200380063a08016158859e3a888b245b9fa67a681aa041844a20884ae07a9189005c00e0018e824058e76000802600580720068d3222c80aa90887329cc8049006c00600085563a78149001c00e00080260058006006856a15885563b081b2048803a0878002009800e005801a1588556048853e001901604391761f9401b003800640588b245b80aa85da50e218819a00c9b1d001c00200383ce95da23206c811602188b209b85560018e1a00a8b3a0068ce607c80b100ac21e2d2806e232401739f802a045808622c856215581b22cb8ec2048821e386803a88c8cd601b80ca0eb8016069403b38685be0dc83ae175402b21f8055009c432009a57621f9a865228e7e02a402710c800201c80da00388b2158855606c814a048848238683560eb88ca047833240585be25b821e2cb821672d802600e985a561814662f4027003803a633401b29c823d000c01a13c856a158855614f8026011889610d800e01e800288c8bb240595de1f98e7e00c80668988fa26c6400300080760148406013805a3a0a4420a08029016c00e40595de4af89c6012806619f9c35014c26e0928ec1013c0021f0800e01e840601389ca0789c767019c2a71289c21199016019820a39f8201013c0da00381b600ec07a3e98fce617977e5624003000803a7dd805900ee23200ea26201f40470aa800e01e89521114027006807a7e9887e017401b003807a009801a22a9fa601740270038d3201c88b204e96e6063a5766a180be2cb901610c80321cc804a6bf83f202583fe1579afa3aa84fe6c5401b01d8a760038d320e58386220838e00680b602f810a00980460fc80a20ff800e405807a3ab855e3e89c3d011c07200390161cc804685c804b6c187e639f8031011c00e405821201389c5009c0be02d80260f38e8288ca4427f2871619080ba05c808a061401b0e388820e5801a01d8a7604c80460f38e8288c84122cb9fca8f8a54e1c387162a38641011c07604ca41e06b80822cb8035010cfce5b14037003803203b84460249afe00bcfce330402b0f3a56d006c076003802a00d96e604c8386034a5be8b04017290823d003c15201e801a03d80c210a800e00a844e00d844a11492e202b80163188fd64da82364f5932607f8065003c15200680c210a80f63ce807a00b81e2003a68a3f5852d003c00e39c8e760b881c100bc01a0038886030815200ba2320a88062010950e561955e53c8ece55040433ce800e00ba66639c8e760118af6221807a010985a63181be58d40433ce800e00ba66639c8e760118af60a880620068886030889a04b845e25b80a658c8c8a583402f054800e221801a030889a04b845e25b8f3a01e852e03281ca0b78b420678b46590806299080a6583401b003889a04b8886054845e25b8f3a01e8072010801a00b804a14b852a03289c607282de3a080e206784f6029a2aa093404b003a2320a88c62098401b010815210d8072003889a04b807a00a801a4b8806a4ae812a99981c63e880e23a899c9010c2ba024815210d8072003889a01e8fd614b94fa99982a209f80e500bc00e860809e013401703e812200b8042005808d010ce4a033401700381220148016227833601184363718e7a0108049023c00e048802e03e80f223298da22784363ac804b226812e5b98049014c51207140470b8833605e402f04880fa0a5828e3ac807a011800e226802d011c0ee00fe232008cfce14b401703e8cf23418d020ca812200880de0054023089871226c80f1005c0fa0488d023418cf207683d1000c14a03e800207b815a0148519000c0fa052815a000808e060802207440030118002005804601e813600f8b4604f401701180fa005804601e825a030810254e89562518b19011c046035809a05240d703e814a056a74a1408cb2035404701e8136011814a2d18b3a9d2404701e852a08a80fa052815a0188a5a06e814205391220ec8b42011414f352807a14a8f920d98dc63c64143088814904fc06229681b9014c286014413705085fe05085ee75041139a289c63f140f7044877a04b80f60f39c4e04d807a14a814e25595ee583832e265813e0fa8996420908644790e283981fa03b8e5e999413f07f813d053c95656d4137713894601e41137139fa603c40f705f9c4d008c02207940eb62f809259340d769d843601440b30eb80b1020c33a02040a30fc8409020c0820e84073028944e035807201e40d77e982d9030cb46013409f37b927a3ce8c322c2829a3c3865233c8361021c56a22c402f012812d008c02e008844a11480c2041808602740c3008802e0308c823a8a1d20a9402300b80c232080223568e420b59ed1008c02e0f380c23208c7631b80223ab8fc2187810635a8305027c0ea0fc40870308156023808600b40230308156023802e00880871de8135008c02e0fc82921188022023802e0f380c23208c7631b8faa2a0861a187826a) (ReplayFast.packedGroup 4 0x88c90167e980263f4985a265832e3cb807a3e780220018072000978242091ce44788521278446002895200488960aa402700380ed008c0220038d32006a2324059fa603b8446024801e0e79c863f38271008c00601c800e006a2324058d321cc9fa622a807a243816e04981ce0d288023e78eae75d401f00380425b24013616802622b4007000800e01e80ee111809200180c2006a232405802200780123cb832e2658f9e25489560aa8b3603a81fe0949082473911e214849e3308896009c4fa87d9585008c00e005cfce03b400700380ee01e9fa60084003003807a0009fa600540030038026000800600a802e00c855622580f60488e1a06c80c203f83ae0b58e9e044403300b800203d802a06c800e001802601e8d3222ca41e0e1838e11180c2255815e0f483ae20887fe0b58346044402f00080f600a81b20038006009807a05d814a20887fe20785567f588b20e581a211189562cd8b4229f9fae0e4833212b8cb62719fca059402b0a38001009e232006c00e01e801700880ed001c8aa04688ad000c0460008072003807a0018396225838e0df888203b8446024801600680269078b2a72d819200b9a61009ce7e7f283ce88c81b214a80ca0698cde))))) (q (ReplayFast.packedGroup 1 0x38016008801a003807a000800609e82fe2518355001c022006a232001801e243816e26da0360318e7e15d83568a34003003801a) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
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
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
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
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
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
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  intro h16 h62 h64 h78 h92 h96 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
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
  have good : Claims4 f s30740 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z764,(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),Z764,Z764⟩,⟨(R u92 Z1337 92),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z173,(zb 25 0 (by decide)),Z173,Z173⟩,⟨Z995,(zp true [11,14,22] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1514,(zp false [5,23] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk113.1.2.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z321,(zb 48 5 (by decide)),Z321,Z321⟩,⟨Z1111,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1111,Z1111⟩,⟨Z1768,(zp false [3,20,23] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2681,(zp false [23,30,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z501,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),Z501,Z501⟩,⟨Z1193,(zp true [19,25,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z2020 u40 40),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1378,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1378,Z1378⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z194,(m.conC 5 (by decide)),Z194,Z194⟩,⟨(R u92 Z1024 92),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1533,(zp false [17,29] [40] 1 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z356,(m.conC 9 (by decide)),Z356,Z356⟩,⟨Z1136,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1136,Z1136⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,6,24] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2763 120),(zp false [29,33,51] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1215,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1215,Z1215⟩,⟨(R u120 (R u104 Z2091 104) 120),(zp false [6,18,29] [] 0 0 (by decide)),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z926,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z926,Z926⟩,⟨(R u92 Z1442 92),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z256,(zb 35 1 (by decide)),Z256,Z256⟩,⟨Z1063,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨Z1578,(zp false [29,57] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,24,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u104 Z389 104),(zb 61 5 (by decide)),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1155,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1155,Z1155⟩,⟨Z1877,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z1877,Z1877⟩,(R u127 (R u120 (zu 54 1 [55,62,22] (by decide)) 120) 127)⟩,⟨⟨(R u92 Z603 92),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1254,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1254,Z1254⟩,⟨Z2197,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 19 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z968,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z968,Z968⟩,⟨Z1471,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R Z294 u78 78),(zb 42 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R u127 Z1618 127),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R Z2654 u56 56),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1176,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨(R u104 Z1973 104),(zp false [5,23,51] [] 0 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨Z676,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z676,Z676⟩,⟨Z1307,(zp true [22,28,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z774 u111 111),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u92 Z1344 92),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z178,(zb 25 5 (by decide)),Z178,Z178⟩,⟨Z1002,(zp true [11,14,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1519,(zp false [9,29] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.1.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z335,(zb 51 4 (by decide)),Z335,Z335⟩,⟨Z1115,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1115,Z1115⟩,⟨Z1777,(zp false [3,23,51] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.2.2.1.2.1,(zp false [23,54,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(zp true [14,19] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1198,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1198,Z1198⟩,⟨(R u104 Z2029 104),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 11 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1385 u28 28),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 31 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1028,(zp true [11,25,28] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u62 Z1538 62),(zp false [18,29] [40] 1 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zb 57 5 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1142,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1142,Z1142⟩,⟨Z1841,(zp false [5,9,17] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2776 120),(zp false [29,51,54] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [21,25] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1225 u56 56),(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,24,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z932,(zp true [7,22,35] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u92 Z1449 92),(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩⟩,⟨⟨Z262,(zb 37 1 (by decide)),Z262,Z262⟩,⟨Z1071,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1071,Z1071⟩,⟨Z1586,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1586,Z1586⟩,⟨bk113.2.1.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z393,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z393,Z393⟩,⟨Z1159,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1159,Z1159⟩,⟨Z1883,(zp false [5,17,29] [] 0 0 (by decide)),Z1883,Z1883⟩,(R u127 (zu 54 1 [50,62,22] (by decide)) 127)⟩,⟨⟨(R u92 Z610 92),(zp true [26,28] [32] 0 1 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1270,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨Z2203,(zp false [9,17,18] [] 0 0 (by decide)),Z2203,Z2203⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z980,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨Z1489,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 44 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1099,Z1099⟩,⟨(R u64 Z1640 64),(zp false [3,17,18] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2662,(zp false [20,29,57] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z459,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z459,Z459⟩,⟨Z1180,(zp true [14,38,59] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u104 Z1982 104),(zp false [5,29,33] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z695 u16 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1315,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1315,Z1315⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 5 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u92 Z1348 92),(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z186,(zb 26 4 (by decide)),Z186,Z186⟩,⟨(R Z1014 u28 28),(zp true [11,19,22] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1524,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1524,Z1524⟩,⟨bk49.1.2.2.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z347,(zb 53 2 (by decide)),Z347,Z347⟩,⟨Z1126,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1782,(zp false [3,29,30] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1202,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1202,Z1202⟩,⟨Z2041,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 13 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z904,(zp true [7,14,22] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u92 Z1391 92),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2312 45),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1032 92),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(zp false [24,29] [40] 0 0 (by decide)),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk113.2.1.1.1.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z381,(zb 59 3 (by decide)),Z381,Z381⟩,⟨Z1146,(zp true [14,19,38] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨(R Z1859 u40 40),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56) u63 63)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [22,26] [16] 1 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1233,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1233,Z1233⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩⟩,⟨⟨⟨Z88,(zb 17 4 (by decide)),Z88,Z88⟩,⟨Z941,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z941,Z941⟩,⟨(R u92 Z1459 92),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z270,(zb 38 3 (by decide)),Z270,Z270⟩,⟨Z1082,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1082,Z1082⟩,⟨(R Z1597 u63 63),(zp false [3,9,24] [] 0 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,33,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u104 Z397 104),(zp true [11,14] [16] 1 0 (by decide)),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1163,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1163,Z1163⟩,⟨bk109.1.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1286,(zp true [22,25,35] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z158,(zb 22 3 (by decide)),Z158,Z158⟩,⟨Z984,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z984,Z984⟩,⟨Z1495,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1495,Z1495⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z306,(zb 47 2 (by decide)),Z306,Z306⟩,⟨Z1103,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,17,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2667 120),(zp false [23,24,57] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z474,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z474,Z474⟩,⟨Z1185,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1185,Z1185⟩,⟨Z1987,(zp false [5,29,57] [] 0 0 (by decide)),Z1987,Z1987⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1325,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 7 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z828 u96 96) u112 112),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1352,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1352,Z1352⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z190,(zb 28 3 (by decide)),Z190,Z190⟩,⟨Z1019,(zp true [11,21,26] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u62 Z1528 62),(R (zp false [15,29] [46] 0 0 (by decide)) u16 16),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z351,(zb 54 2 (by decide)),Z351,Z351⟩,⟨Z1131,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1131,Z1131⟩,⟨Z1807,(zp false [3,29,54] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2731,(zp false [29,30,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1207,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨(R u104 Z2082 104),(zp false [6,17,29] [] 0 0 (by decide)),(R u104 Z2082 104),(R u104 Z2082 104)⟩,bk43.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 13 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z908,(zp true [7,19,22] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1397,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1397,Z1397⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z244,(zb 33 4 (by decide)),Z244,Z244⟩,⟨Z1042,(zp true [11,28,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1573,(zp false [29,53] [40] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2575,(zp false [18,23,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z385,(zb 61 1 (by decide)),Z385,Z385⟩,⟨Z1151,(zp true [14,22,25] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u104 Z1870 104),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u127 (R u120 (zu 54 1 [55,52,62] (by decide)) 120) 127)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [22,35] [32] 0 1 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u120 Z1240 120),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2176,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩⟩,⟨⟨⟨Z113,(zb 18 2 (by decide)),Z113,Z113⟩,⟨Z959,(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),Z959,Z959⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z283,(zb 41 1 (by decide)),Z283,Z283⟩,⟨Z1090,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨(R u127 Z1613 127),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R Z2649 u56 56),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z406,(zp true [11,28] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1167,(zp true [14,28,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1962,(zp false [5,20,29] [] 0 0 (by decide)),Z1962,Z1962⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1302,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1302,Z1302⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩⟩,⟨⟨⟨Z162,(zb 23 2 (by decide)),Z162,Z162⟩,⟨Z989,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z989,Z989⟩,⟨Z1506,(zp false [3,23] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z310,(zb 47 5 (by decide)),Z310,Z310⟩,⟨Z1107,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1742,(zp false [3,18,29] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u120 Z2672 120),(zp false [23,29,53] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z484,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),Z484,Z484⟩,⟨Z1189,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z1996,(zp false [6,9,18] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z753,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z753,Z753⟩,⟨(R Z1330 u28 28),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 2 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z767,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z767,Z767⟩,⟨Z1338,(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),Z1338,Z1338⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z175,(zb 25 1 (by decide)),Z175,Z175⟩,⟨Z996,(zp true [11,14,25] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1515,(zp false [5,29] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 51 0 (by decide)),Z328,Z328⟩,⟨Z1112,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1112,Z1112⟩,⟨Z1771,(zp false [3,20,29] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z505,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),Z505,Z505⟩,⟨Z1195,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1195,Z1195⟩,⟨(R Z2021 u40 40),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(zu 57 1 [56,41,25] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 9 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1381 u28 28),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 31 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1025,(zp true [11,22,35] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u62 Z1534 62),(zp false [17,51] [40] 1 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk113.1.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z359,(zb 57 0 (by decide)),Z359,Z359⟩,⟨Z1137,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1137,Z1137⟩,⟨bk107.1.2.1.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 Z2764 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1218,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1218,Z1218⟩,⟨(R u120 (R u104 Z2094 104) 120),(zp false [6,18,54] [] 0 0 (by decide)),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 14 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z927,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z927,Z927⟩,⟨(R u92 Z1443 92),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z257,(zb 35 2 (by decide)),Z257,Z257⟩,⟨Z1065,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1065,Z1065⟩,⟨Z1580,(zp false [30,57] [40] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z390,(m.conC 6 (by decide)),Z390,Z390⟩,⟨Z1156,(zp true [14,22,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u104 Z1880 104),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨(R u92 Z605 92),(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1255,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1255,Z1255⟩,⟨Z2200,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 20 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z969,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z969,Z969⟩,⟨Z1477,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1477,Z1477⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z295 u78 78),(zb 42 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1096,Z1096⟩,⟨(R Z1619 u96 96),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u120 Z2659 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1177,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1177,Z1177⟩,⟨Z1975,(zp false [5,23,53] [] 0 0 (by decide)),Z1975,Z1975⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z688,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z688,Z688⟩,⟨Z1312,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1312,Z1312⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z775 u111 111),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u92 Z1345 92),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z179,(zb 26 0 (by decide)),Z179,Z179⟩,⟨Z1005,(zp true [11,14,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1520,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1520,Z1520⟩,⟨(R u113 Z2521 113),(zp false [17,24,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,(zb 51 5 (by decide)),Z340,Z340⟩,⟨Z1122,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1122,Z1122⟩,⟨Z1778,(zp false [3,23,53] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z510 u78 78),(zp true [14,22] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1199,(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),Z1199,Z1199⟩,⟨(R u104 Z2032 104),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1387 92),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 31 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1029 92),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u62 Z1539 62),(zp false [23,29] [40] 1 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(m.conC 2 (by decide)),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1143,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1143,Z1143⟩,⟨Z1852,(zp false [5,9,29] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨Z2779,(zp false [29,51,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1226 u56 56),(zp true [21,25,28] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [6,29,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z933,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z933,Z933⟩,⟨(R u92 Z1453 92),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z267,(zb 38 0 (by decide)),Z267,Z267⟩,⟨Z1072,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1589,(zp false [3,6,29] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u104 Z394 104),(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1160,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1160,Z1160⟩,⟨Z1887,(zp false [5,17,30] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u127 (zu 54 1 [62,38,22] (by decide)) 127)⟩,⟨⟨(R u92 Z611 92),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1278,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1278,Z1278⟩,⟨Z2204,(zp false [9,17,23] [] 0 0 (by decide)),Z2204,Z2204⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z139,(zb 20 5 (by decide)),Z139,Z139⟩,⟨Z981,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z981,Z981⟩,⟨Z1490,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 4 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1100,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨(R (R Z1646 u16 16) u28 28),(zp false [3,17,23] [] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2663,(zp false [20,30,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z463,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z463,Z463⟩,⟨Z1181,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1181,Z1181⟩,⟨(R u104 Z1984 104),(zp false [5,29,51] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z697 u16 16),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1316,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1316,Z1316⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,24,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 6 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z825 u78 78) u112 112),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u92 Z1349 92),(zp true [25,35,37] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 28 0 (by decide)),Z187,Z187⟩,⟨Z1016,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1016,Z1016⟩,⟨Z1525,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1525,Z1525⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z348,(zb 53 4 (by decide)),Z348,Z348⟩,⟨Z1127,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1127,Z1127⟩,⟨Z1784,(zp false [3,29,33] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,30,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1203,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨(R Z2048 u111 111),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 13 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z905,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z905,Z905⟩,⟨(R u92 Z1393 92),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1033 92),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp false [24,29] [46] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z382,(m.conC 0 (by decide)),Z382,Z382⟩,⟨Z1147,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1147,Z1147⟩,⟨(R Z1862 u40 40),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨(R Z587 u16 16),(zp true [22,26] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u120 Z1234 120),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u92 (zu 59 1 [58,57,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z944,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z944,Z944⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩⟩,⟨⟨Z272,(zb 38 4 (by decide)),Z272,Z272⟩,⟨Z1083,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1609,(zp false [3,9,29] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2626,(zp false [18,54,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u104 Z398 104),(zp true [11,14] [32] 0 1 (by decide)),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1164,(zp true [14,26,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1939,(zp false [5,17,57] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1287,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1287,Z1287⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,17,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 61 0 [63,45,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z159,(zb 22 4 (by decide)),Z159,Z159⟩,⟨Z985,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1497,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1497,Z1497⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z307,(zb 47 3 (by decide)),Z307,Z307⟩,⟨Z1104,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2668,(zp false [23,29,30] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z475,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨Z1186,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z1988,(zp false [5,30,53] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1326,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1326,Z1326⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 8 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(zp true [7,11,41] [] 0 0 (by decide)),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1353,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1353,Z1353⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z191,(zb 28 4 (by decide)),Z191,Z191⟩,⟨(R u92 Z1020 92),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u62 Z1529 62),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z352,(m.conC 3 (by decide)),Z352,Z352⟩,⟨Z1132,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),Z1132,Z1132⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2734,(zp false [29,30,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1209,(zp true [19,35,41] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R u120 (R u104 Z2085 104) 120),(zp false [6,17,54] [] 0 0 (by decide)),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 13 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z920,(zp true [7,19,28] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1403,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1403,Z1403⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 33 5 (by decide)),Z247,Z247⟩,⟨Z1044,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨Z1574,(zp false [29,53] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u104 Z386 104),(m.conC 7 (by decide)),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1152,(zp true [14,22,26] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1873,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,(R u127 (R u120 (zu 54 1 [55,50,62] (by decide)) 120) 127)⟩,⟨⟨(R u92 Z594 92),(zp true [22,37] [32] 0 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u120 Z1243 120),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2177,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z960,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z960,Z960⟩,⟨(R (R u92 Z1465 92) u96 96),(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z285,(zb 41 2 (by decide)),Z285,Z285⟩,⟨Z1091,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1091,Z1091⟩,⟨(R u127 Z1614 127),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2650 u56 56),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1168,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1168,Z1168⟩,⟨(R Z1964 u40 40),(zp false [5,20,30] [] 0 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1304,(zp true [22,26,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.2.1.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨Z164,(zb 23 5 (by decide)),Z164,Z164⟩,⟨Z990,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1507,(zp false [3,29] [40] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.2.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z316,(zb 48 0 (by decide)),Z316,Z316⟩,⟨Z1108,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1754,(zp false [3,18,51] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2673 120),(zp false [23,29,54] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z489,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z489,Z489⟩,⟨Z1190,(zp true [19,22,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2012,(zp false [6,9,29] [] 0 0 (by decide)),Z2012,Z2012⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨Z755,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z755,Z755⟩,⟨(R Z1333 u28 28),(zp true [25,26,28] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,30,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 3 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u111 111),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1339,(zp true [25,28,59] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 25 2 (by decide)),Z176,Z176⟩,⟨Z999,(zp true [11,14,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1516,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1516,Z1516⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zb 51 1 (by decide)),Z331,Z331⟩,⟨Z1113,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z1774,(zp false [3,23,29] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1196,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1196,Z1196⟩,⟨Z2022,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2022,Z2022⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 11 0 (by decide)),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1382 u28 28),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 31 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1026 92),(zp true [11,22,38] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u62 Z1535 62),(zp false [17,53] [40] 1 0 (by decide)),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z365,(zb 57 3 (by decide)),Z365,Z365⟩,⟨Z1138,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1833,(zp false [5,6,57] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2772 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1223 u56 56),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R u104 Z2097 104) u112 112),(zp false [6,20,29] [] 0 0 (by decide)),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 14 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z930,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z930,Z930⟩,⟨(R u92 Z1447 92),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z258,(zb 35 3 (by decide)),Z258,Z258⟩,⟨Z1067,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨Z1583,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1583,Z1583⟩,⟨bk113.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z391,(zp true [7,28] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1157,(zp true [14,25,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u104 Z1881 104),(zp false [5,17,20] [] 0 0 (by decide)),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨(R u92 Z607 92),(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1266,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1266,Z1266⟩,⟨Z2201,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z971,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨Z1487,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1487,Z1487⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z296,(zb 44 0 (by decide)),Z296,Z296⟩,⟨Z1097,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R u64 Z1629 64),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2660 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1178,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1178,Z1178⟩,⟨Z1979,(zp false [5,23,57] [] 0 0 (by decide)),Z1979,Z1979⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z692 u16 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1313,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,23,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 5 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z776 u111 111),(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1346 92),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z184,(zb 26 1 (by decide)),Z184,Z184⟩,⟨Z1008,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1008,Z1008⟩,⟨Z1522,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1522,Z1522⟩,⟨Z2522,(zp false [17,24,53] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z343,(zb 53 0 (by decide)),Z343,Z343⟩,⟨Z1123,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1123,Z1123⟩,⟨Z1780,(zp false [3,24,29] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.2.1.1.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z511 u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1200,(zp true [19,28,59] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2035,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2035,Z2035⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 11 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z883,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u92 Z1388 92),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 31 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1030 92),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1550,(zp false [23,51] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk113.1.2.2.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zb 59 2 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1144,(zp true [14,19,22] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1853,(zp false [5,9,33] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2785 u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z559,Z559⟩,⟨(R Z1227 u56 56),(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z934,(zp true [7,22,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u92 Z1454 92),(zp true [28,41,59] [] 0 0 (by decide)),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 38 1 (by decide)),Z268,Z268⟩,⟨Z1076,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1076,Z1076⟩,⟨(R Z1594 u63 63),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u104 Z395 104),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1161,(zp true [14,26,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z613,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨Z1279,(zp true [22,25,28] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2205,(zp false [9,17,24] [] 0 0 (by decide)),Z2205,Z2205⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z141,(zb 22 0 (by decide)),Z141,Z141⟩,⟨Z982,(zp true [7,38,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1493,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1493,Z1493⟩,⟨(R u49 Z2505 49),(zp false [17,18,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,(zb 47 0 (by decide)),Z300,Z300⟩,⟨Z1101,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1101,Z1101⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,17,24] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2665 120),(zp false [20,54,57] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z471,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1182,(zp true [14,41,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R u104 Z1985 104),(zp false [5,29,53] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z724,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z724,Z724⟩,⟨Z1317,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk107.2.1.1.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 7 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(zp true [7,11,19] [] 0 0 (by decide)),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1350,(zp true [25,35,41] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z188,(zb 28 1 (by decide)),Z188,Z188⟩,⟨(R u92 Z1017 92),(zp true [11,19,41] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u62 Z1526 62),(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk49.1.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z349,(zb 53 5 (by decide)),Z349,Z349⟩,⟨Z1128,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1128,Z1128⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1204,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1204,Z1204⟩,⟨(R u120 (R u104 Z2078 104) 120),(zp false [6,17,23] [] 0 0 (by decide)),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 13 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z906,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z906,Z906⟩,⟨(R u92 Z1394 92),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1035 92),(zp true [11,28,41] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp false [29,33] [40] 1 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk113.1.2.1.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u104 Z383 104),(m.conC 1 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1148,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1148,Z1148⟩,⟨Z1866,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u120 Z1237 120),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2155,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z953,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z953,Z953⟩,⟨(R (R u92 Z1461 92) u96 96),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z273,(zb 38 5 (by decide)),Z273,Z273⟩,⟨Z1088,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1088,Z1088⟩,⟨Z1610,(zp false [3,9,57] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2628,(zp false [20,23,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u104 Z399 104),(zp true [11,25] [32] 0 1 (by decide)),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1165,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨Z1943,(zp false [5,18,29] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1290,(zp true [22,26,28] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨bk43.2.1.1.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩⟩,⟨⟨⟨Z160,(zb 23 0 (by decide)),Z160,Z160⟩,⟨Z986,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1503,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1503,Z1503⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z308,(zb 47 4 (by decide)),Z308,Z308⟩,⟨Z1105,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2669,(zp false [23,29,33] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z478,(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),Z478,Z478⟩,⟨Z1187,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨Z1989,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1327,(zp true [22,38,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.2.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 9 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1358,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1358,Z1358⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z192,(zb 30 0 (by decide)),Z192,Z192⟩,⟨Z1021,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z1021,Z1021⟩,⟨Z1531,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1531,Z1531⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z353,(zb 54 4 (by decide)),Z353,Z353⟩,⟨Z1133,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1133,Z1133⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,6,9] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u62 Z2754 62),(zp false [29,30,54] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1212,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1212,Z1212⟩,⟨(R u120 (R u104 Z2087 104) 120),(zp false [6,17,57] [] 0 0 (by decide)),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 14 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z921,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z921,Z921⟩,⟨Z1412,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z249,(zb 34 4 (by decide)),Z249,Z249⟩,⟨Z1045,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1045,Z1045⟩,⟨Z1575,(zp false [29,53] [46] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z387,(zb 61 2 (by decide)),Z387,Z387⟩,⟨Z1153,(zp true [14,22,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u104 Z1875 104),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨(R u92 Z597 92),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u120 Z1246 120),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2178,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z962,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z962,Z962⟩,⟨Z1466,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z289,(zb 41 4 (by decide)),Z289,Z289⟩,⟨Z1093,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R u127 Z1616 127),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R Z2651 u56 56),(zp false [20,24,29] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z429,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z429,Z429⟩,⟨Z1173,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1173,Z1173⟩,⟨(R Z1965 u40 40),(zp false [5,20,53] [] 0 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u120 (R u104 (zu 55 1 [53,39,23] (by decide)) 104) 120)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1305,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1305,Z1305⟩,⟨bk43.1.2.2.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z165,(zb 24 0 (by decide)),Z165,Z165⟩,⟨Z992,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z992,Z992⟩,⟨Z1509,(zp false [3,29] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z319,(zb 48 1 (by decide)),Z319,Z319⟩,⟨Z1109,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1109,Z1109⟩,⟨Z1755,(zp false [3,18,53] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2674,(zp false [23,29,57] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z495,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z495,Z495⟩,⟨Z1191,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Z1191,Z1191⟩,⟨(R Z2017 u40 40),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z756,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z756,Z756⟩,⟨(R u92 Z1334 92),(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [9,53,57] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z773 u111 111),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1342,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z177,(zb 25 4 (by decide)),Z177,Z177⟩,⟨Z1001,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1001,Z1001⟩,⟨Z1518,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1518,Z1518⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z334,(zb 51 2 (by decide)),Z334,Z334⟩,⟨Z1114,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1776,(zp false [3,23,30] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk49.2.2.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1197,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1197,Z1197⟩,⟨(R u104 Z2028 104),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 11 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1383 u28 28),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 31 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1027,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1027,Z1027⟩,⟨(R u62 Z1537 62),(zp false [18,23] [40] 1 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zb 57 4 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1140,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1140,Z1140⟩,⟨Z1837,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,⟨(R u120 Z2773 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1224 u56 56),(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,23,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 14 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z931,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z931,Z931⟩,⟨(R u92 Z1448 92),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z261,(zb 37 0 (by decide)),Z261,Z261⟩,⟨Z1070,(zp true [11,35,41] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1584,(zp false [3,5,29] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u104 Z392 104),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1158,(zp true [14,25,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u104 Z1882 104),(zp false [5,17,23] [] 0 0 (by decide)),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u127 (zu 54 1 [52,62,22] (by decide)) 127)⟩,⟨⟨(R u92 Z608 92),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1267,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1267,Z1267⟩,⟨Z2202,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z979,(zp true [7,35,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1488,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1488,Z1488⟩,⟨bk49.1.1.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 44 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u64 Z1634 64),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2661 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z455,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1179,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1179,Z1179⟩,⟨(R u104 Z1981 104),(zp false [5,29,30] [] 0 0 (by decide)),(R u104 Z1981 104),(R u104 Z1981 104)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z694 u16 16),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1314,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1314,Z1314⟩,⟨(R u43 Z2225 43),(zp false [9,23,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z808,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z808,Z808⟩,⟨(R u92 Z1347 92),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z185,(zb 26 2 (by decide)),Z185,Z185⟩,⟨(R Z1010 u28 28),(zp true [11,14,59] [] 0 0 (by decide)),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u62 Z1523 62),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z346,(zb 53 1 (by decide)),Z346,Z346⟩,⟨Z1124,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1124,Z1124⟩,⟨Z1781,(zp false [3,24,57] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.2.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z512,(zp true [14,26] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1201,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z2038,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z894,(zp true [7,14,19] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u92 Z1390 92),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 11 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1031,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1031,Z1031⟩,⟨(R (R Z1567 u96 96) u126 126),(zp false [23,53] [40] 1 0 (by decide)),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z380,(m.conC 8 (by decide)),Z380,Z380⟩,⟨Z1145,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1145,Z1145⟩,⟨(R Z1858 u40 40),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2787,(zp false [29,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z565,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z565,Z565⟩,⟨(R u120 Z1231 120),(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,29,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨Z87,(zb 17 3 (by decide)),Z87,Z87⟩,⟨Z936,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨(R u92 Z1455 92),(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩⟩,⟨⟨Z269,(zb 38 2 (by decide)),Z269,Z269⟩,⟨Z1077,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1077,Z1077⟩,⟨(R Z1596 u63 63),(zp false [3,9,17] [] 0 0 (by decide)),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,30,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z396,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z396,Z396⟩,⟨Z1162,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1162,Z1162⟩,⟨bk45.1.2.1.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [26,38] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1284,(R (zp true [22,25,31] [] 0 0 (by decide)) u96 96),Z1284,Z1284⟩,⟨Z2206,(zp false [9,17,29] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩⟩,⟨⟨⟨Z148,(zb 22 2 (by decide)),Z148,Z148⟩,⟨Z983,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z983,Z983⟩,⟨Z1494,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1494,Z1494⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z304,(zb 47 1 (by decide)),Z304,Z304⟩,⟨Z1102,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,17,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u120 Z2666 120),(zp false [23,24,29] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z472,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z472,Z472⟩,⟨Z1183,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1183,Z1183⟩,⟨Z1986,(zp false [5,29,54] [] 0 0 (by decide)),Z1986,Z1986⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1324,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 7 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(zp true [7,11,22] [] 0 0 (by decide)),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1351,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z189,(zb 28 2 (by decide)),Z189,Z189⟩,⟨Z1018,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨Z1527,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1527,Z1527⟩,⟨bk49.1.2.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z350,(zb 54 0 (by decide)),Z350,Z350⟩,⟨Z1129,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1129,Z1129⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1206,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1206,Z1206⟩,⟨(R u120 (R u104 Z2081 104) 120),(zp false [6,17,24] [] 0 0 (by decide)),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 13 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z907,(zp true [7,14,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u92 Z1395 92),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1038,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z1038,Z1038⟩,⟨Z1572,(zp false [29,51] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨Z2574,(zp false [18,23,51] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z384,(zb 61 0 (by decide)),Z384,Z384⟩,⟨Z1149,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1149,Z1149⟩,⟨(R u104 Z1869 104),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1239,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1239,Z1239⟩,⟨Z2175,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z957,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z957,Z957⟩,⟨(R (R u92 Z1462 92) u96 96),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩⟩,⟨⟨Z276,(zb 41 0 (by decide)),Z276,Z276⟩,⟨Z1089,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨(R u127 Z1611 127),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2648,(zp false [20,23,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z400,(zp true [11,26] [32] 0 1 (by decide)),Z400,Z400⟩,⟨Z1166,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z1949,(zp false [5,20,23] [] 0 0 (by decide)),Z1949,Z1949⟩,(R u120 (R u104 (zu 55 1 [54,39,23] (by decide)) 104) 120)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1301,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1301,Z1301⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩⟩,⟨⟨⟨Z161,(zb 23 1 (by decide)),Z161,Z161⟩,⟨Z988,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1504,(zp false [3,23] [40] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z309,(m.conC 10 (by decide)),Z309,Z309⟩,⟨Z1106,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1106,Z1106⟩,⟨Z1731,(zp false [3,18,23] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2671 120),(zp false [23,29,51] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z483,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z483,Z483⟩,⟨Z1188,(zp true [19,22,35] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1994,(zp false [6,9,17] [] 0 0 (by decide)),Z1994,Z1994⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩,⟨⟨Z750,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),Z750,Z750⟩,⟨(R Z1329 u28 28),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,29,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 9 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1360,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨(R Z2294 u112 112),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z193,(zb 30 3 (by decide)),Z193,Z193⟩,⟨(R u92 Z1023 92),(zp true [11,22,28] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u62 Z1532 62),(zp false [17,23] [40] 1 0 (by decide)),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z354,(zb 54 5 (by decide)),Z354,Z354⟩,⟨Z1135,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1135,Z1135⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2757 u56 56),(zp false [29,30,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1213,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1213,Z1213⟩,⟨(R u104 Z2088 104),(zp false [6,18,24] [] 0 0 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 14 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z922,(zp true [7,19,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u92 Z1441 92),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z255,(zb 35 0 (by decide)),Z255,Z255⟩,⟨Z1057,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1057,Z1057⟩,⟨Z1577,(zp false [29,54] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk49.2.1.1.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R u104 Z388 104),(zb 61 4 (by decide)),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1154,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨(R u104 Z1876 104),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u127 (R u120 (zu 54 1 [55,62,38] (by decide)) 120) 127)⟩,⟨⟨(R u92 Z599 92),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1248 u96 96),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2180,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2180,Z2180⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z967,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z967,Z967⟩,⟨Z1467,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z292,(zb 41 5 (by decide)),Z292,Z292⟩,⟨Z1094,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨(R u127 Z1617 127),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2653 u56 56),(zp false [20,29,30] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1175,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1175,Z1175⟩,⟨(R u104 Z1970 104),(zp false [5,23,29] [] 0 0 (by decide)),(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u120 (R u104 (zu 55 1 [51,39,23] (by decide)) 104) 120)⟩,⟨⟨(R Z665 u78 78),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1306,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1306,Z1306⟩,⟨bk43.2.1.1.1.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z172,(zb 24 4 (by decide)),Z172,Z172⟩,⟨Z993,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1513,(zp false [5,17] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk113.1.1.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z320,(zb 48 4 (by decide)),Z320,Z320⟩,⟨Z1110,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z1756,(zp false [3,18,57] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2678,(zp false [23,30,53] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z500,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),Z500,Z500⟩,⟨Z1192,(zp true [19,25,37] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z2018 u40 40),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z758,(zp true [35,37] [32] 0 1 (by decide)),Z758,Z758⟩,⟨(R u92 Z1335 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2242,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(m.conC 10 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
