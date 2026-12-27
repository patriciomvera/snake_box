import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s26698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 11611218085) (lf 116560447045686) (lf 11611218085) (lf 11611218085)) (node (lf 44535120437257) (lf 129753110380604) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440)) (node (node (lf 110512261111943) (lf 16644595832) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723179) (lf 116009215361044) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071970524325265550) (lf 801731997163995174) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13724936101522781798484)) (node (node (lf 88520417992841) (lf 1008889885857529880) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920815357025861650) (lf 1098966279136378888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108004269683425430) (lf 1062957271447273532) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 137455464202430)) (node (node (lf 2080595987) (lf 7379535391378320605224) (lf 2080595987) (lf 2080595987)) (node (lf 68723839311931) (lf 7010564466812788293646) (lf 68723839311931) (lf 68723839311931)) (lf 843877) (lf 3277107))) (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 109964048269376) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 7010510435711887654948) (lf 119311039013001) (lf 119311039013001)) (lf 1925227)) (node (node (lf 13624270987) (lf 6862945479326081286160) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 1062965521542905892) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573325) (lf 7010555475006696325162) (lf 123709085573325) (lf 123709085573325)) (lf 2023543)) (node (node (lf 7674638256168252850312) (lf 9150503878454858579992) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544503578646) (lf 6494019600652427411464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272217) (lf 8707908152260916215888) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 1810581) (lf 100067101294636) (lf 1810581) (lf 1810581)) (node (lf 34638307647519) (lf 765693304540315668) (lf 34638307647519) (lf 34638307647519)) (lf 1925315) (lf 3227973))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 113263388508236) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 8707655926492527198244) (lf 59928820162629) (lf 59928820162629)) (lf 13429788191944845590604)) (node (node (lf 1679533) (lf 9150422809263519252496) (lf 1679533) (lf 1679533)) (node (lf 34637770711055) (lf 950357389721616432) (lf 34637770711055) (lf 34637770711055)) (node (lf 696403) (lf 8560172049193664806954) (lf 696403) (lf 696403)) (lf 16712114393)) (node (node (lf 14295408773) (lf 94568603549726) (lf 14295408773) (lf 14295408773)) (node (lf 12953510041) (lf 1044909887320457224) (lf 12953510041) (lf 12953510041)) (lf 1728667) (lf 3522841)) (node (node (lf 855771900802154638) (lf 837769590141796398) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1441187619047702576) (lf 1062939682751217700) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6778560549) (lf 3293521))) (node (node (node (lf 11208351879) (lf 1135014320964337722) (lf 11208351879) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 9298276029010826690656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100948774286038799349235726) (lf 8707745998485074772004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135037413527748780)) (node (node (lf 927820697673220230) (lf 9298275985030361579536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11215908654132681343016) (lf 1098994320709419076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 974937) (lf 8707746005082144538672) (lf 974937) (lf 974937)) (lf 8389500989)) (node (node (lf 6715326495144419672198) (lf 109961766567966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399027) (lf 747685508603494414) (lf 34638710399027) (lf 34638710399027)) (lf 16980353237) (lf 3309863)) (node (node (lf 123708011454609) (lf 13825065006) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 1044928582776586282) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 3539297)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 1062953976402378814) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136904835915977)) (node (node (lf 7379382255801213173892) (lf 16913031292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 116008409333780) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523155985) (lf 936839987327369254) (lf 44535523155985) (lf 44535523155985)) (lf 16712114419)) (node (node (lf 114909770817679) (lf 8264961083723387158552) (lf 114909770817679) (lf 114909770817679)) (node (lf 16308986035) (lf 738665109706276872) (lf 16308986035) (lf 16308986035)) (node (lf 5973385241) (lf 1071971067906097212) (lf 5973385241) (lf 5973385241)) (lf 8120967233)) (node (node (lf 1269907) (lf 109962437656616) (lf 1269907) (lf 1269907)) (node (lf 1423205656064114732) (lf 1044913185855340558) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 942187) (lf 3391803))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 8265096213702441074752) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 6494019616045590200356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235)) (node (node (lf 11611021451) (lf 9150341744470226436112) (lf 11611021451) (lf 11611021451)) (node (lf 34637904994343) (lf 1062965521677123622) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 8707655929791062081578) (lf 123709085573265) (lf 123709085573265)) (lf 2040055)) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 8560054936911655288840) (lf 12819292327) (lf 12819292327)) (lf 9150593986187708924056) (lf 3162383)) (node (node (lf 10551960982613777399830) (lf 7822320301741961707564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 855765297222090772) (lf 106115691372703) (lf 106115691372703)) (lf 1597603) (lf 3408201))) (node (node (node (lf 11074183301) (lf 107214866432046) (lf 11074183301) (lf 11074183301)) (node (lf 11879653541) (lf 138552156323916) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 882795691481989156) (lf 14027432139) (lf 14027432139)) (lf 139104127639757)) (node (node (lf 43432789811215) (lf 9150449830861283524624) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 1062965522348212272) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8707908131370195288106) (lf 1728659) (lf 1728659)) (lf 2072827)) (node (node (lf 3691192343) (lf 864777994169073694) (lf 3691192343) (lf 3691192343)) (node (lf 16711606425) (lf 7231979435594699227144) (lf 16711606425) (lf 16711606425)) (lf 1126020867216195738) (lf 3473695)) (node (node (lf 12953329823) (lf 864793387331960878) (lf 12953329823) (lf 12953329823)) (node (lf 12953460897) (lf 855775199403425830) (lf 12953460897) (lf 12953460897)) (lf 15638241445) (lf 3539285))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 950352988990685192) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 8707908128071660404772) (lf 131405666967755) (lf 131405666967755)) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 9297870665461944008728) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 1099008065611399276) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 1044932977064640562) (lf 581655) (lf 581655)) (lf 139105000128732)) (node (node (lf 10330573011789929414664) (lf 116558836432926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 1044923084010487822) (lf 34638576115755) (lf 34638576115755)) (lf 2072797) (lf 3195179)) (node (node (lf 352291) (lf 1135030259721961518) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 882802294725836848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 109963645616186) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 1044949473497514064) (lf 114912455614601) (lf 114912455614601)) (lf 128108474212521)) (node (node (lf 7379454317793767399556) (lf 83572547584016) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234469) (lf 116010289201200) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 1098969576328626214) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028053)) (node (node (lf 14026940553) (lf 7379535382582227583000) (lf 14026940553) (lf 14026940553)) (node (lf 2007219) (lf 8560027915313891016712) (lf 2007219) (lf 2007219)) (node (lf 5973286937) (lf 1099005860212703292) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 10671579275) (lf 9298113868637915480104) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244527) (lf 8707800029585975410702) (lf 35738356244527) (lf 35738356244527)) (lf 1990885) (lf 3277117))) (node (node (node (lf 2483101701) (lf 878301994170105896) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 136352327729216) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 7231889378995314442276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987)) (node (node (lf 1187973) (lf 864770297587679248) (lf 1187973) (lf 1187973)) (node (lf 61027123601455) (lf 116009885728810) (lf 61027123601455) (lf 61027123601455)) (node (lf 123709085524113) (lf 882798990016872490) (lf 123709085524113) (lf 123709085524113)) (lf 2023607)) (node (node (lf 10268876947) (lf 136349643374616) (lf 10268876947) (lf 10268876947)) (node (lf 16577388711) (lf 8560081958509419560968) (lf 16577388711) (lf 16577388711)) (lf 614427) (lf 3522833)) (node (node (lf 88521357582479) (lf 8265096202707324796972) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325111) (lf 1062930883168141332) (lf 12819325111) (lf 12819325111)) (lf 7852597349) (lf 3391821))) (node (node (node (lf 1006706695) (lf 878304194132918326) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 138552290541646) (lf 15637749925) (lf 15637749925)) (node (lf 14027432133) (lf 1071946878650122276) (lf 14027432133) (lf 14027432133)) (lf 139104127590573)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622121) (lf 1098994319501459506) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762089264516544363790356) (lf 882802288551755824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056435)) (node (node (lf 10671562903) (lf 100066161770526) (lf 10671562903) (lf 10671562903)) (node (lf 1384601) (lf 8707745983091911983112) (lf 1384601) (lf 1384601)) (lf 6241820749) (lf 3195173)) (node (node (lf 123708011454623) (lf 954868679756480558) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 1071947981517602854) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 1098994316682887176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 7231889380094826070054) (lf 131405666967695) (lf 131405666967695)) (lf 16040911055)) (node (node (lf 44533509398537) (lf 92369177608216) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995944616) (lf 7674512142180183867400) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023641) (lf 882809985133166652) (lf 2023641) (lf 2023641)) (lf 16846348527)) (node (node (lf 10805780631) (lf 94569274638376) (lf 10805780631) (lf 10805780631)) (node (lf 138001528610987) (lf 7010501416418004992014) (lf 138001528610987) (lf 138001528610987)) (lf 1843297) (lf 3457327)) (node (node (lf 1400995) (lf 7084387493895012302902) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 97867272781874) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 123157785346106) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 6272640672762163413028) (lf 114912455598217) (lf 114912455598217)) (lf 1049465172316979368)) (node (node (lf 1400971) (lf 86871082516496) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 134154579869812) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 8560226090190170095654) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712114389)) (node (node (lf 97317584773257) (lf 105563317338136) (lf 97317584773257) (lf 97317584773257)) (node (lf 2007189) (lf 747672308961034248) (lf 2007189) (lf 2007189)) (node (lf 16711885013) (lf 9003074061943710777406) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 1319067) (lf 138549740404776) (lf 1319067) (lf 1319067)) (node (lf 35738356146207) (lf 738671706776043540) (lf 35738356146207) (lf 35738356146207)) (lf 1990887) (lf 3506497))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 116561655005256) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 792723698397610020) (lf 15772278987) (lf 15772278987)) (lf 15772246187)) (node (node (lf 1679505) (lf 100065222246416) (lf 1679505) (lf 1679505)) (node (lf 61026049810471) (lf 1044951123436044330) (lf 61026049810471) (lf 61026049810471)) (node (lf 1008921229322190992) (lf 1071950177185005610) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905775554793)) (node (node (lf 1253525) (lf 92369580261406) (lf 1253525) (lf 1253525)) (node (lf 1499305) (lf 8560090965708674318344) (lf 1499305) (lf 1499305)) (lf 2056413) (lf 3375385)) (node (node (lf 105014031999119) (lf 9298167914032467279916) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 90170691387428) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3440975))) (node (node (node (lf 10134560903) (lf 878307492936286266) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 138552693194836) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 8560145024297365651492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930598572)) (node (node (lf 113810124972175) (lf 9150593946049359642640) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 129756532932668) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 1071953475719888944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 12282159251) (lf 102265185058846) (lf 12282159251) (lf 12282159251)) (node (lf 16711688345) (lf 9002947931467330224136) (lf 16711688345) (lf 16711688345)) (lf 15101305037) (lf 3326245)) (node (node (lf 12953329809) (lf 1135012667535654958) (lf 12953329809) (lf 12953329809)) (node (lf 97926681079912863791333380) (lf 93469226270762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 15033983072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 116008006680590) (lf 33538393350187) (lf 33538393350187)) (node (lf 1071971074416656582) (lf 7674638259462424887334) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9224480056519836713138)) (node (node (lf 9731956873) (lf 94568200896536) (lf 9731956873) (lf 9731956873)) (node (lf 864788446778294416) (lf 87970057519112) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728663) (lf 1071961172301299772) (lf 1728663) (lf 1728663)) (lf 16779231470)) (node (node (lf 119307817394313) (lf 1116985074618056744) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998078618) (lf 7010528438015769264142) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1013430876934635680) (lf 3326257)) (node (node (lf 10773348923201055662114) (lf 109963377180726) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893165191) (lf 104464342564924) (lf 13893165191) (lf 13893165191)) (lf 1908841) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 15369314469) (lf 9150539923744552026166) (lf 15369314469) (lf 15369314469)) (node (lf 57729259970569) (lf 130852622024764) (lf 57729259970569) (lf 57729259970569)) (lf 108807751456828358694338600)) (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 950350790772703252) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 8560090982201348735014) (lf 1712209) (lf 1712209)) (lf 13724936103172250566740)) (node (node (lf 97316511015049) (lf 10200924184) (lf 97316511015049) (lf 97316511015049)) (node (lf 12550856883) (lf 6125057697579801018376) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 1071964470836232252) (lf 6510288981) (lf 6510288981)) (lf 8389599329)) (node (node (lf 2080595979) (lf 102265856147496) (lf 2080595979) (lf 2080595979)) (node (lf 68723570860077) (lf 855761998687207438) (lf 68723570860077) (lf 68723570860077)) (lf 876645) (lf 3359031))) (node (node (node (lf 1335435) (lf 13087473688) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 9298059838636526469184) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 7231871364596804927524) (lf 128107132035209) (lf 128107132035209)) (lf 7449976939)) (node (node (lf 11476885643) (lf 7822176171160722800656) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994347) (lf 950352991003951142) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858316945) (lf 7231916403891613597738) (lf 114912858316945) (lf 114912858316945)) (lf 8121147447)) (node (node (lf 3422724115) (lf 113259898847256) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 765686707470549000) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885001) (lf 9003056057440805912656) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 120957017735316) (lf 7822257251347178405932) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405495) (lf 8707628896098669903892) (lf 106115691405495) (lf 106115691405495)) (lf 1925283) (lf 3260741))) (node (node (node (lf 1220741) (lf 11543273516) (lf 1220741) (lf 1220741)) (node (lf 11342766217) (lf 116561923440716) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114947140) (lf 801730897652367396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429788191944845590572)) (node (node (lf 918828891648376964) (lf 7600923328666862616592) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 61027123585063) (lf 116010288382000) (lf 61027123585063) (lf 61027123585063)) (node (lf 1745107) (lf 8707746001783609655338) (lf 1745107) (lf 1745107)) (lf 16712016089)) (node (node (lf 1237015) (lf 9297933719155262193694) (lf 1237015) (lf 1237015)) (node (lf 16711688375) (lf 1062924286098374664) (lf 16711688375) (lf 16711688375)) (lf 2056395) (lf 3359007)) (node (node (lf 855771350710796430) (lf 864791188308672558) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575601) (lf 792724804620124198) (lf 12953575601) (lf 12953575601)) (lf 15906709733) (lf 3375445))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 138555109113976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 8560226089090658467876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1957999)) (node (node (lf 927828394321764490) (lf 8264852997332330070040) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11215841098488869093392) (lf 1098994321514725456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 729111) (lf 8560226095687728234544) (lf 729111) (lf 729111)) (lf 68727329366077)) (node (node (lf 1253401) (lf 112160789856286) (lf 1253401) (lf 1253401)) (node (lf 34638710399019) (lf 765699907113009166) (lf 34638710399019) (lf 34638710399019)) (lf 1810645) (lf 3326247)) (node (node (lf 8265006124671624741008) (lf 14227767342) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167502018) (lf 1062942981286101034) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 9298276005921082507318) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1098982773421408318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835915945)) (node (node (lf 7379454313395251101828) (lf 6862873421732043227152) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390292645) (lf 1062965520469164052) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1044926379994873894) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576213)) (node (node (lf 114910844559503) (lf 100065759117336) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273685835922) (lf 7010501413119470108680) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288969) (lf 1098992666072973372) (lf 6510288969) (lf 6510288969)) (lf 211114555015232)) (node (node (lf 1269899) (lf 112161460944936) (lf 1269899) (lf 1269899)) (node (lf 1423205656265465900) (lf 1062927584633257998) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 106994141370981130044981282) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 6567806592340562624548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603)) (node (node (lf 13758505099) (lf 7379472327789397770256) (lf 13758505099) (lf 13758505099)) (node (lf 26941189316623) (lf 1098994318696153126) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 9002803834970951778346) (lf 123709085556937) (lf 123709085556937)) (lf 16712130791)) (node (node (lf 10182981044251920580612) (lf 123155503644696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819292311) (lf 8707628889501600137224) (lf 12819292311) (lf 12819292311)) (lf 761931) (lf 3375377)) (node (node (lf 10551960982613777399822) (lf 109962706092076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 882786895388966932) (lf 12953575607) (lf 12953575607)) (lf 8929278100447367282850) (lf 3424585))) (node (node (node (lf 13221666949) (lf 1335342) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 9298276018015710412876) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 936838887815741476) (lf 13758980293) (lf 13758980293)) (lf 139104127639725)) (node (node (lf 43433863553039) (lf 9298023783451228373008) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365801) (lf 1098994319367241776) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 9003074050948594499626) (lf 1744981) (lf 1744981)) (lf 16980599027)) (node (node (lf 3691241495) (lf 10603577374) (lf 3691241495) (lf 3691241495)) (node (lf 1581225) (lf 8560145008904202862600) (lf 1581225) (lf 1581225)) (lf 6510321749) (lf 3490079)) (node (node (lf 15100813471) (lf 12482723886) (lf 15100813471) (lf 15100813471)) (node (lf 106115624206496) (lf 936839992696242214) (lf 106115624206496) (lf 106115624206496)) (lf 16443613413) (lf 3424599))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 116007604027400) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858300559) (lf 6494019617145101828134) (lf 114912858300559) (lf 114912858300559)) (lf 1648378493627121710)) (node (node (lf 26939175854089) (lf 6862945483724127797272) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 639585917903945736) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038938879508502) (lf 1062947375842558002) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139105000063196)) (node (node (lf 1261056275853262856) (lf 123155906297886) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550600218) (lf 1071944681774759950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 794719) (lf 3244331)) (node (node (lf 417827) (lf 16643981358) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 936845490254381104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3342721) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 112162668904506) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 1062963872007028816) (lf 128106595147913) (lf 128106595147913)) (lf 136904835670185)) (node (node (lf 2885804043) (lf 9150269686876188377104) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 14161281084) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 9002866883166711824422) (lf 44535388905489) (lf 44535388905489)) (lf 16980582645)) (node (node (lf 11879587985) (lf 102264782405656) (lf 11879587985) (lf 11879587985)) (node (lf 16443138213) (lf 8707601867903835865096) (lf 16443138213) (lf 16443138213)) (node (lf 8120901657) (lf 1071986461069115452) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 12550660251) (lf 123156577386536) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 765699907515662356) (lf 35738356244511) (lf 35738356244511)) (lf 1876163) (lf 3326269))) (node (node (node (lf 4630585349) (lf 837761900606865448) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 138551351017536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302231115) (lf 7674611236765148987428) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 11611021445) (lf 927820693310390288) (lf 11611021445) (lf 11611021445)) (node (lf 61026184060943) (lf 950363986388828202) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322191048) (lf 936842186350624810) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2039929)) (node (node (lf 1220755) (lf 138548666662936) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 8707655911099364409352) (lf 105015642841255) (lf 105015642841255)) (lf 104576584825608356753915930) (lf 3178773)) (node (node (lf 105014166282391) (lf 116559775957036) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 765702107344224292) (lf 12819325087) (lf 12819325087)) (lf 7047258181) (lf 3457357))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 123159530176596) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 1098968476816998436) (lf 15906513101) (lf 15906513101)) (lf 130307497500845)) (node (node (lf 113809185431691) (lf 113259361976336) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189333009) (lf 116011630624828) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632852) (lf 936845484885508144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056427)) (node (node (lf 10268893319) (lf 9150404802561591132190) (lf 10268893319) (lf 10268893319)) (node (lf 2039977) (lf 8560226073697495678984) (lf 2039977) (lf 2039977)) (lf 8389369941) (lf 3227941)) (node (node (lf 10805780625) (lf 1008911876090232878) (lf 10805780625) (lf 10805780625)) (node (lf 1663171) (lf 1098969579281874982) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 14228676692) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 950340894765252622) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 8560054953404329705510) (lf 131405532717255) (lf 131405532717255)) (lf 131407344877774)) (node (node (lf 1225023080250851336) (lf 9297915701458217795608) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318323159184) (lf 738678308946083848) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777815) (lf 936853181466918972) (lf 1777815) (lf 1777815)) (lf 16846348479)) (node (node (lf 10268893321) (lf 864783491727212584) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 747675607495917582) (lf 138001260109995) (lf 138001260109995)) (lf 12986944728738600517712) (lf 3178801)) (node (node (lf 1466531) (lf 102266795671606) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 855781796473192498) (lf 15503794375) (lf 15503794375)) (lf 16577781927) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 9150593969139103825978) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 6494001601647080685604) (lf 128107668906181) (lf 128107668906181)) (lf 9150634525732254580904)) (node (node (lf 1663115) (lf 9150296708473952649232) (lf 1663115) (lf 1663115)) (node (lf 15906250925) (lf 950352990869733412) (lf 15906250925) (lf 15906250925)) (node (lf 12396644407632502259728) (lf 9002947947960004640806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16980549861)) (node (node (lf 114909770817673) (lf 7822320290746845429784) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443023509) (lf 7674593206973476683784) (lf 16443023509) (lf 16443023509)) (node (lf 14564368537) (lf 8560226106682844512324) (lf 14564368537) (lf 14564368537)) (lf 3293443)) (node (node (lf 1269909) (lf 837764092583591980) (lf 1269909) (lf 1269909)) (node (lf 34638576148527) (lf 7674584206371291693076) (lf 34638576148527) (lf 34638576148527)) (lf 1892547) (lf 3547567))) (node (node (node (lf 1122437) (lf 13087604776) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 123158724870216) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 7010555471708161441828) (lf 13893197963) (lf 13893197963)) (lf 9224444023324234301610)) (node (node (lf 13758734481) (lf 9150404794865009737744) (lf 13758734481) (lf 13758734481)) (node (lf 34637770743823) (lf 1062965521945559082) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229322158224) (lf 1098971775351881770) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130793)) (node (node (lf 14295441557) (lf 9150341752166807830558) (lf 14295441557) (lf 14295441557)) (node (lf 1499289) (lf 855758700152324104) (lf 1499289) (lf 1499289)) (lf 1810587) (lf 3408153)) (node (node (lf 720663361889681550) (lf 136350985551916) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362592317) (lf 855774099891798052) (lf 4362592317) (lf 4362592317)) (lf 7315693605) (lf 3457359))) (node (node (node (lf 11208302727) (lf 1008913531397734458) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 9298276022413756923988) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 8707718976887310499876) (lf 1695823) (lf 1695823)) (lf 1067481769849749676)) (node (node (lf 113810124955787) (lf 9298167898639304491024) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605713) (lf 130856044576828) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1098975073886765104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 10671546503) (lf 9150422816960100646942) (lf 10671546503) (lf 10671546503)) (node (lf 16711491737) (lf 8707908112678497615880) (lf 16711491737) (lf 16711491737)) (lf 16980386013) (lf 3162407)) (node (node (lf 15100813457) (lf 13422362670) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 855777398426681386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3473761))) (node (node (node (lf 79791760605869320014209030) (lf 1117015865977405536) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 950367283044712462) (lf 59926672416811) (lf 59926672416811)) (node (lf 936862535504150670) (lf 8560081975002093977638) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157)) (node (node (lf 10805715087) (lf 9150359763266782461976) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 882793497022201864) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 1098982770468175932) (lf 2023623) (lf 2023623)) (lf 16779231422)) (node (node (lf 14563942553) (lf 8264961092519480180776) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998013082) (lf 792711603769704462) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123709823844512) (lf 3162419)) (node (node (lf 88255274378863047984037892) (lf 112162400469046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 107762877497404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500509225) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 123157516910646) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 134151156957244) (lf 57729796874249) (lf 57729796874249)) (lf 13282196222757367775272)) (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 950352989795991572) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 855775192826740774) (lf 44535523156041) (lf 44535523156041)) (lf 139104933028083)) (node (node (lf 114908697059465) (lf 1116976278525034520) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 6272631650169745866760) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1044949469739221052) (lf 5973385289) (lf 5973385289)) (lf 8389599297)) (node (node (lf 3959676955) (lf 105564391079976) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311917) (lf 882783596854083598) (lf 68723839311917) (lf 68723839311917)) (lf 876647) (lf 3424567))) (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 112163071557696) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 7674593222366639472676) (lf 128107668906121) (lf 128107668906121)) (lf 7315742763)) (node (node (lf 13624500363) (lf 8264898028930557345808) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 116009617293350) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573321) (lf 7674638261661448142890) (lf 123709085573321) (lf 123709085573321)) (lf 7986798647)) (node (node (lf 10134659219) (lf 8265096191712208519192) (lf 10134659219) (lf 10134659219)) (node (lf 12819292339) (lf 7231889363602151653384) (lf 12819292339) (lf 12819292339)) (node (lf 14564270233) (lf 9003074071839315427408) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 792714902304587796) (lf 106115691405471) (lf 106115691405471)) (lf 1990851) (lf 3293509))) (node (node (node (lf 1351813) (lf 13087637548) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 123158993305676) (lf 15637749927) (lf 15637749927)) (node (lf 12249124504285802504266) (lf 7010564478907416199204) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 13429720636300764741676)) (node (node (lf 1171471) (lf 8265006115321614434320) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 950367285326413872) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728707) (lf 8560226092389193351210) (lf 1728707) (lf 1728707)) (lf 1121531563521933528)) (node (node (lf 2080579607) (lf 819741997224280094) (lf 2080579607) (lf 2080579607)) (node (lf 12282306713) (lf 1071931485487333384) (lf 12282306713) (lf 12282306713)) (lf 1663131) (lf 3408159)) (node (node (lf 10805829785) (lf 12214255662) (lf 10805829785) (lf 10805829785)) (node (lf 12953575585) (lf 801732003874881574) (lf 12953575585) (lf 12953575585)) (lf 16443580645) (lf 3391829))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 116009886015530) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 8707800041680603316260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1648378493627318350)) (node (node (lf 927828394321764486) (lf 86871619387416) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681342992) (lf 1062977069569114216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 680007) (lf 8707908134668730171440) (lf 680007) (lf 680007)) (lf 1139548161054703836)) (node (node (lf 1261021641035644936) (lf 9298077834343338311710) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064487979) (lf 792721504877281294) (lf 33539064487979) (lf 33539064487979)) (lf 16980353229) (lf 3424553)) (node (node (lf 303139) (lf 15033172014) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 1098971778305130538) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 7822284280641524072506) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 1044942876427747396) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593)) (node (node (lf 7379454317793297612932) (lf 7822104113566684741648) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686315) (lf 1098994317488193556) (lf 11879686315) (lf 11879686315)) (node (lf 44535523123217) (lf 1062940778772791334) (lf 44535523123217) (lf 44535523123217)) (lf 16980549875)) (node (node (lf 10805715081) (lf 9150404799263056248856) (lf 10805715081) (lf 10805715081)) (node (lf 1466533) (lf 7231862342004387381256) (lf 1466533) (lf 1466533)) (node (lf 8120967257) (lf 1062977062656868412) (lf 8120967257) (lf 8120967257)) (lf 211114554818624)) (node (node (lf 1532059) (lf 9150503887250951602216) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 1071934784022216718) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3178813))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 9298113881832055013440) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 765702100633337892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091)) (node (node (lf 1417355) (lf 8264916043329066860560) (lf 1417355) (lf 1417355)) (node (lf 61026184060967) (lf 950356289807319082) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724066449) (lf 8560090984400371990570) (lf 114912724066449) (lf 114912724066449)) (lf 2023667)) (node (node (lf 1243039678052057092) (lf 9150593950447406153752) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16577454263) (lf 792708305234821128) (lf 16577454263) (lf 16577454263)) (lf 761883) (lf 3440913)) (node (node (lf 10551960982613777367054) (lf 112161729380396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 936830091722719252) (lf 12953575583) (lf 12953575583)) (lf 1876069) (lf 3457353))) (node (node (node (lf 13221798021) (lf 1597486) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 123159127523406) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480331) (lf 1044925280483246116) (lf 15906480331) (lf 15906480331)) (lf 130307900154029)) (node (node (lf 43433863667727) (lf 7822320286348798918672) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 116010422599730) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 801737494722134064) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019)) (node (node (lf 3691175943) (lf 6863008537417445982238) (lf 3691175943) (lf 3691175943)) (node (lf 1581209) (lf 7674728314962298044424) (lf 1581209) (lf 1581209)) (lf 6510321741) (lf 3522847)) (node (node (lf 106113677910169) (lf 1116994970222805038) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 1044926383753330726) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 13826023502) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 950367282642059272) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967751) (lf 765703200144965670) (lf 131405666967751) (lf 131405666967751)) (lf 1648378493358686254)) (node (node (lf 44531361898505) (lf 7822176175558769311768) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 7674485120582419595272) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777875) (lf 8560145031993947045938) (lf 1777875) (lf 1777875)) (lf 1139548161054703836)) (node (node (lf 1261056275853246472) (lf 136350046027806) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911276715) (lf 6125057700878335901710) (lf 105015911276715) (lf 105015911276715)) (lf 778319) (lf 3309867)) (node (node (lf 1351843) (lf 16912449582) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1062946279820984368) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 107212047761424) (lf 1335429) (lf 1335429)) (node (lf 1035927981128999074) (lf 9150503897146556252218) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119311039013061) (lf 1099005863165591656) (lf 119311039013061) (lf 119311039013061)) (lf 1117020816129425608)) (node (node (lf 1171595) (lf 9297843639466133225488) (lf 1171595) (lf 1171595)) (node (lf 15906218155) (lf 116011631378500) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395921) (lf 7674728331454972461094) (lf 53331750395921) (lf 53331750395921)) (lf 136905641205973)) (node (node (lf 14027071633) (lf 9150422813661565763608) (lf 14027071633) (lf 14027071633)) (node (lf 1351829) (lf 6494001586253917896712) (lf 1351829) (lf 1351829)) (node (lf 15101272277) (lf 1099008059235991612) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 12550627475) (lf 9150593959243499175976) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211759) (lf 87970862825492) (lf 35738356211759) (lf 35738356211759)) (lf 1876131) (lf 3350935))) (node (node (node (lf 2483200005) (lf 878304193193394216) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 112163608428616) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 8560054952304818077732) (lf 13893214411) (lf 13893214411)) (lf 16040943787)) (node (node (lf 13758505093) (lf 9664053264) (lf 13758505093) (lf 13758505093)) (node (lf 34637770743847) (lf 950367284923760682) (lf 34637770743847) (lf 34637770743847)) (node (lf 8265082710607389065360) (lf 1044928579018129450) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131113)) (node (node (lf 14295408787) (lf 9298275989428408090648) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 801715504489578504) (lf 105015642742935) (lf 105015642742935)) (lf 1810643) (lf 3277077)) (node (node (lf 105014166282383) (lf 123156845821996) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292319) (lf 792723705108496420) (lf 12819292319) (lf 12819292319)) (lf 7047258149) (lf 3359055))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 11879653513) (lf 9150593983432754987092) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 7231979450987862016036) (lf 15906480325) (lf 15906480325)) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 116557896908816) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 116012436029500) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 1044931877553012784) (lf 134704470204565) (lf 134704470204565)) (lf 2056379)) (node (node (lf 12282175639) (lf 9297978755151535980574) (lf 12282175639) (lf 12282175639)) (node (lf 2039961) (lf 8707800026287440527368) (lf 2039961) (lf 2039961)) (lf 8389369933) (lf 3260709)) (node (node (lf 12953329817) (lf 12885426222) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 792727003643379754) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 1135023667417153620) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 950352989393338382) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 792724797909237798) (lf 131405532717199) (lf 131405532717199)) (lf 7852679219)) (node (node (lf 1225023082331250702) (lf 7822194189957278826520) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 105564995944592) (lf 765699906710355976) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728711) (lf 1044939574134423612) (lf 1728711) (lf 1728711)) (lf 16846282943)) (node (node (lf 10268876937) (lf 1008898681950552104) (lf 10268876937) (lf 10268876937)) (node (lf 855786745484361882) (lf 7010510423617259749390) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622460577) (lf 3211569)) (node (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 1044932980823097394) (lf 13490512007) (lf 13490512007)) (lf 15503777959) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 6567788577942053109796) (lf 128106595131529) (lf 128106595131529)) (lf 1117020816129196200)) (node (node (lf 10403045515) (lf 9297870661063897497616) (lf 10403045515) (lf 10403045515)) (node (lf 15906218149) (lf 950356289404665892) (lf 15906218149) (lf 15906218149)) (node (lf 12396644407632368042000) (lf 9003074048749571244070) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16980549845)) (node (node (lf 114910844559497) (lf 109961363914776) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152365310100) (lf 8560036922513145774088) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101272265) (lf 8707800059272789360708) (lf 15101272265) (lf 15101272265)) (lf 3318163)) (node (node (lf 1319061) (lf 11543101484) (lf 1319061) (lf 1319061)) (node (lf 34638576148511) (lf 747678906030800916) (lf 34638576148511) (lf 34638576148511)) (lf 1892515) (lf 3178821))) (node (node (node (lf 10000343173) (lf 837764099630121004) (lf 10000343173) (lf 10000343173)) (node (lf 11879653543) (lf 136352864600136) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 7674638258362913259556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613)) (node (node (lf 1417349) (lf 7379535378184181071888) (lf 1417349) (lf 1417349)) (node (lf 61027123585067) (lf 1071972721200316458) (lf 61027123585067) (lf 61027123585067)) (node (lf 1008921229187940496) (lf 8560145027595900534826) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905641238745)) (node (node (lf 1220741) (lf 9297915704756752678942) (lf 1220741) (lf 1220741)) (node (lf 2039991) (lf 882780298319200264) (lf 2039991) (lf 2039991)) (lf 1728715) (lf 3424537)) (node (node (lf 855771900802187414) (lf 138550008840236) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592305) (lf 936838893184614436) (lf 4362592305) (lf 4362592305)) (lf 7852564549) (lf 3539279))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 136354475212896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 7674728330355460833316) (lf 61028331806735) (lf 61028331806735)) (lf 1135037413930401964)) (node (node (lf 711647915559436422) (lf 136349106503696) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 134154579509308) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002017000365523092) (lf 7674701315354766327856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566573)) (node (node (lf 12282224791) (lf 7600923336363444011038) (lf 12282224791) (lf 12282224791)) (node (lf 1116998272919339160) (lf 9003074032256896827400) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 1843421) (lf 3211559)) (node (node (lf 15101075617) (lf 13690830894) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115943859833552900) (lf 882798996190953514) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986815079) (lf 3490145))) (node (node (node (lf 79791760605869320014209028) (lf 1135030264486920288) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124898341) (lf 1062965520066510862) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071971074416656526) (lf 8707655927592038826022) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727597867093)) (node (node (lf 11879456911) (lf 9297933715856727310360) (lf 11879456911) (lf 11879456911)) (node (lf 11289668611578869858322) (lf 1044923083607834632) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1630359) (lf 936856480001851452) (lf 1630359) (lf 1630359)) (lf 16779165886)) (node (node (lf 14563877001) (lf 100066832859176) (lf 14563877001) (lf 14563877001)) (node (lf 1126002723126591642) (lf 7010555459613533536270) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709823778976) (lf 3195187)) (node (node (lf 10773348921001831055364) (lf 9150503894947532996662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 114359947362364) (lf 1646665) (lf 1646665)) (lf 13282196222757368004680) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 136351656640566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 1044939577892864062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282196222757233557544)) (node (node (lf 6198790635083801870468) (lf 16912449603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477755949) (lf 950356288330924052) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412365) (lf 882796790993616934) (lf 53331750412365) (lf 53331750412365)) (lf 136905641320661)) (node (node (lf 97317584773263) (lf 1134990677302951960) (lf 97317584773263) (lf 97317584773263)) (node (lf 12550824083) (lf 6493992579054663139336) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 1062963868517138492) (lf 8120901717) (lf 8120901717)) (lf 8389402689)) (node (node (lf 1302683) (lf 7822320299542938452008) (lf 1302683) (lf 1302683)) (node (lf 11658900736126696767532) (lf 936826793187835918) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 942183) (lf 3506487))) (node (node (node (lf 1335443) (lf 878304192522305566) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 113262583201856) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 8560036937906308562980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491)) (node (node (lf 1187979) (lf 92368640737296) (lf 1187979) (lf 1187979)) (node (lf 61026184060971) (lf 950367284655325222) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858284177) (lf 8560081977201117233194) (lf 114912858284177) (lf 114912858284177)) (lf 16712130803)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388647) (lf 7674611221371986198536) (lf 12282388647) (lf 12282388647)) (lf 16711884953) (lf 3293449)) (node (node (lf 10551960965571011592206) (lf 105564659515436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 8707655917696434176020) (lf 12953575611) (lf 12953575611)) (lf 1990819) (lf 3342661))) (node (node (node (lf 1613957) (lf 102265520603182) (lf 1613957) (lf 1613957)) (node (lf 128104447402121) (lf 136353133035596) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802504260) (lf 855774093315112996) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 13429788191944442740780)) (node (node (lf 25840603766799) (lf 105562780467216) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 950373882396278832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1990867) (lf 8707800044979138199594) (lf 1990867) (lf 1990867)) (lf 8389615675)) (node (node (lf 1677910023) (lf 837756396002197534) (lf 1677910023) (lf 1677910023)) (node (lf 16711606441) (lf 1098953083654209544) (lf 16711606441) (lf 16711606441)) (lf 2056347) (lf 3440927)) (node (node (lf 10805829777) (lf 1116992771199516718) (lf 10805829777) (lf 10805829777)) (node (lf 106115691323553) (lf 91270203015206) (lf 106115691323553) (lf 106115691323553)) (lf 15638241477) (lf 3473749))) (node (node (node (lf 13356032135) (lf 1135014321366990912) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 950340894362599432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644899552838074382) (lf 9002947946860493013028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1648378493627318318)) (node (node (lf 927828394254614662) (lf 9150296712871999160344) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11215908654132547092496) (lf 1099005866588143720) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 9003074054247129382960) (lf 679959) (lf 679959)) (lf 139105000128748)) (node (node (lf 1261056275853262868) (lf 113260301500446) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 67624059232299) (lf 87970460172302) (lf 67624059232299) (lf 67624059232299)) (lf 1810637) (lf 3162411)) (node (node (lf 319523) (lf 1117015860944044078) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 96767761154096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 1062957274937262148) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899561)) (node (node (lf 7379454317793767399558) (lf 8264825971336519286800) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577771) (lf 116009886548010) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 1071947978161750054) (lf 53331750412305) (lf 53331750412305)) (lf 139104933028069)) (node (node (lf 11879456905) (lf 9297978751853001097240) (lf 11879456905) (lf 11879456905)) (node (lf 1466517) (lf 7674584199774221926408) (lf 1466517) (lf 1466517)) (node (lf 6510288921) (lf 1071984262045827132) (lf 6510288921) (lf 6510288921)) (lf 3162371)) (node (node (lf 10671579283) (lf 116559507521576) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 1098956382189092878) (lf 35738356244535) (lf 35738356244535)) (lf 1925349) (lf 3244349))) (node (node (node (lf 1409359877) (lf 819747502097350696) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 123158187999296) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 7010528450110397169700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059)) (node (node (lf 1679499) (lf 94567664025616) (lf 1679499) (lf 1679499)) (node (lf 34637904994319) (lf 950357389318963242) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 855777391849996330) (lf 123709085556881) (lf 123709085556881)) (lf 2023655)) (node (node (lf 1243039678253408260) (lf 9298167903037351002136) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12282290327) (lf 7674638242969750470664) (lf 12282290327) (lf 12282290327)) (lf 680011) (lf 3457297)) (node (node (lf 86441664369572064459407374) (lf 113261241024556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 1044916484390223892) (lf 105015911309471) (lf 105015911309471)) (lf 7315726437) (lf 3375437))) (node (node (node (lf 1105927) (lf 837769597188259894) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 136353267253326) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323589) (lf 1062939679261163556) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 81605370723237347941498886) (lf 109960827043856) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 1062965522482430002) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632900) (lf 855780690384879664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980598971)) (node (node (lf 10268893331) (lf 7084369466302363254814) (lf 10268893331) (lf 10268893331)) (node (lf 2040001) (lf 8560172030501967134728) (lf 2040001) (lf 2040001)) (lf 8389402717) (lf 3178789)) (node (node (lf 106113677910161) (lf 927847081589604398) (lf 106113677910161) (lf 106113677910161)) (node (lf 1614019) (lf 1062940782262845478) (lf 1614019) (lf 1614019)) (lf 15906676901) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 1008922877850550356) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 1062965519663857672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858267791) (lf 7010528451209908797478) (lf 114912858267791) (lf 114912858267791)) (lf 16040943823)) (node (node (lf 44533509398543) (lf 8264898033328603856920) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446778294416) (lf 666607515668217864) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777863) (lf 9003074055346641010738) (lf 1777863) (lf 1777863)) (lf 139104597410012)) (node (node (lf 88520954929289) (lf 138549069316126) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 738668408241160206) (lf 105015911211163) (lf 105015911211163)) (lf 778271) (lf 3326251)) (node (node (lf 1368227) (lf 1135043453861691438) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 1071953479075741744) (lf 5302198343) (lf 5302198343)) (lf 16040911047) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 1008913528579162128) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 113262180548666) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 1099008062188847212) (lf 128107132035269) (lf 128107132035269)) (lf 1117020816129425576)) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 11879686309) (lf 116012436684880) (lf 11879686309) (lf 11879686309)) (node (lf 53331750363153) (lf 8560172046994641551398) (lf 53331750363153) (lf 53331750363153)) (lf 16712114405)) (node (node (lf 14027202705) (lf 7822284261949826400280) (lf 14027202705) (lf 14027202705)) (node (lf 2007205) (lf 6567788562548890320904) (lf 2007205) (lf 2007205)) (node (lf 14564368585) (lf 8560172060188781084734) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 12550627467) (lf 136350717116456) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 1062937482922655764) (lf 35738356211743) (lf 35738356211743)) (lf 1925351) (lf 3375425))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 11342766245) (lf 113263120072776) (lf 11342766245) (lf 11342766245)) (node (lf 15772262603) (lf 8707628904894762926116) (lf 15772262603) (lf 15772262603)) (lf 16846250155)) (node (node (lf 1417361) (lf 1116971880478523408) (lf 1417361) (lf 1417361)) (node (lf 25841409253391) (lf 950373881993625642) (lf 25841409253391) (lf 25841409253391)) (node (lf 941365585509941392) (lf 1062942977796046890) (lf 941365585509941392) (lf 941365585509941392)) (lf 13872496543863466164312)) (node (node (lf 10268876933) (lf 8264898036627138740254) (lf 10268876933) (lf 10268876933)) (node (lf 1581239) (lf 7674647250169005228040) (lf 1581239) (lf 1581239)) (lf 1810635) (lf 3293461)) (node (node (lf 105014032031887) (lf 9150593961442522431532) (lf 105014032031887) (lf 105014032031887)) (node (lf 864796144299327646) (lf 801730904363253796) (lf 864796144299327646) (lf 864796144299327646)) (lf 7852630117) (lf 3408207))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (node (lf 15637815465) (lf 136353669906516) (lf 15637815465) (lf 15637815465)) (node (lf 15906611405) (lf 7674701308757696561188) (lf 15906611405) (lf 15906611405)) (lf 1135037413930598604)) (node (node (lf 113809185431687) (lf 123154966773776) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605737) (lf 127557509644348) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1062946276330930224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 10671546515) (lf 7084387480700872769566) (lf 10671546515) (lf 10671546515)) (node (lf 16711688361) (lf 8781587002582412951560) (lf 16711688361) (lf 16711688361)) (lf 15101305045) (lf 3309861)) (node (node (lf 15100813465) (lf 1116998268757737518) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 801734202898137130) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041038983332) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 950356287928270862) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 7010555472807673069606) (lf 131405532684431) (lf 131405532684431)) (lf 16846315699)) (node (node (lf 10035389090457605750792) (lf 8264916047727113371672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995911824) (lf 801728703729385480) (lf 105564995911824) (lf 105564995911824)) (node (lf 2023635) (lf 1062953972912341052) (lf 2023635) (lf 2023635)) (lf 16577847487)) (node (node (lf 10805780617) (lf 11274666024) (lf 10805780617) (lf 10805780617)) (node (lf 1126004372998078634) (lf 765690006005432334) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123709823844560) (lf 3244337)) (node (node (lf 10773096719422698307588) (lf 105565330604086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503843527) (lf 1062947379332612146) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 747687702123823140) (lf 128107668971721) (lf 128107668971721)) (lf 1117020815994978472)) (node (node (lf 11476787339) (lf 756683905322778640) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 116009483075620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858317001) (lf 792726996932493354) (lf 114912858317001) (lf 114912858317001)) (lf 9298276040563618513108)) (node (node (lf 114910844690577) (lf 112160387203096) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638307680295) (lf 9002758780282980319240) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 8707908145663846449220) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 1810593) (lf 8264961094718503436332) (lf 1810593) (lf 1810593)) (node (lf 34638576082975) (lf 6494019607249497178132) (lf 34638576082975) (lf 34638576082975)) (lf 1990891) (lf 3195205))) (node (node (node (lf 11074084997) (lf 878304193461829676) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 138551887888456) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 8560081973902582349860) (lf 1679437) (lf 1679437)) (lf 68726792233005)) (node (node (lf 1679493) (lf 102264245534736) (lf 1679493) (lf 1679493)) (node (lf 61026049810447) (lf 1098994318964588586) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 7674728333653995716650) (lf 1728595) (lf 1728595)) (lf 16712114409)) (node (node (lf 1745045) (lf 8264916051025648255006) (lf 1745045) (lf 1745045)) (node (lf 12953510057) (lf 936823494652952584) (lf 12953510057) (lf 12953510057)) (lf 2056403) (lf 3473689)) (node (node (lf 855771900802187406) (lf 9298276000423524368428) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362575921) (lf 1044925284241702948) (lf 4362575921) (lf 4362575921)) (lf 7852564517) (lf 3244369))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465414) (lf 8560172045895129923620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298226494919463764140)) (node (node (lf 7600770206283894702214) (lf 138548129792016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91880723694654925561987088) (lf 1062965523690389572) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 729159) (lf 8707718983484380266544) (lf 729159) (lf 729159)) (lf 8389566525)) (node (node (lf 12282159239) (lf 105563719991326) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 666610814203101198) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3227943)) (node (node (lf 123708011454617) (lf 1117004865827602478) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 936842191719497770) (lf 117111747322053) (lf 117111747322053)) (lf 7047274567) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 16644333688) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 1098994317085540366) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416623758) (lf 9002803832771928522790) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13724918087124272316500)) (node (node (lf 14026940559) (lf 927825091356901400) (lf 14026940559) (lf 14026940559)) (node (lf 11289920815357227327522) (lf 1062937482117349384) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023575) (lf 1044942872669356092) (lf 2023575) (lf 2023575)) (lf 16510730430)) (node (node (lf 1269787) (lf 9150404808059149271080) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 801718803024461838) (lf 35738222026797) (lf 35738222026797)) (lf 123709555343520) (lf 3227955)) (node (node (lf 10773348923200854310916) (lf 113261912113206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 127554087092284) (lf 57729796874309) (lf 57729796874309)) (lf 13282196222757368004648) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p26698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13560f785f509a9378e2d1859700b6085a6f0c5c30c2d377e35f8ddd8b8a185a6edc5c30cb53766021802a9b970ab46e54dd78c5e026414a82709b6f36dc3a8458b8bd6162a051c0a30a9137566ca865a9ba7172c3744dd18c5e09b26ddc627057e024c1324b378bd609046dc476980aa0adc0f28769041e16042c281f9166e37323b4c1e50eb61d74405880d0e9e1da40fc85831b991d4e6dd87529b9f1d541c387918ff21e426e6c093056e09926e5c5e30ccd37262ab84da9b2f027c1374d958b96363e2b486e89ad715843744b5781fa0bd259bc7670e9d1e963e987a4965f36cc3a741ff83ca07fa22bc44d08ae152258dc22316352bc611e82188897112c2a4477b851a1dea576c3c305ed266e1fa802a90870f3426683da8fcb07cc2cb859f0436006c185477d83e60064010821b0b320c2a38bc6230c851c4e28b850089ab019c10c404980961352004c049046e00222d6c6290cb106560cb81950055162e030821a80130c3459b87130fca1dac38b877f001216b46b5858b0ef91f9658d804904a22d4c2f080090b5a35ac5938d97043a1f941b28b3e8fcb07a413182610b12001c005820f1b2a0c022c5c35f0b151e063b5875f1b011c3e387800c8efb002459385ad165e0c3459f899b166d1dee04c826a8e830184137859704351c6615882e08e27080402446ef832a0de2004c6ef0c6a0022377c049046e2c6c0f3825116a6365c5ab8201062e0c3459f8b59166e16c433a80090c5e2d5437188430ddd0026004804904020d7c0f6826c801300243a047118b9e1962004c0090b17012411b8b1b03ce0c5c18a8b5915e219d409183008013012411b8b1b0b5a2cbc0f6800905560ab45768b57013e18d4100826e801300246c741b983720372004c049046e2c6c3be87130eba079c10e825116a61784107805515da027c00487810e321f943bd87110f1a365c0f685b10cea162c310826f05262cfc5aa86e30711365e13a85ad165e07b459f8279050e2c9c5aa80991b411f8e31b854887d70f3c22a83ea8c8f0f342de84cd07b901260f6804904ea365c02485ad165e173c5aa8287167d012659f831716b2191c016804d169a012457886df0fc5369e405877a8fc713342de87e30ffe048c3a047e38cea1d061868b368e431c843a04647967e0c5c5ac81ed062a2bc43f18b550dc61b9c1868b3703d619d409186470e221dec1808365164e369c14882069b4f08144de47ff8d0204b43fac71d1005191e18b8b59167e1f8c5aa86e30b6e0c5457887ef0ffe1a0426584cd169a0f3c2ea83eb087e191a3f1c31515e22cfc18b8b5903da173c1038293061a2c9c3fa8b3703d20d9433a81230602369c3bf88050ed51bbe31185db0c86162c3f7880b0fc51b9e37385390ddd371e1e783ea9b8b019c2804647862e2d6459f8b550dc616dc3234dc38da219e26e0c5e50c3136fe2f286169b7b1e8c400c7f9100136ee38b878f071536e603082169b6f20343ba4db58426085400c859704e51fd659385ad165e35ac15287f500c22bb23facb270b5a2cbc0f68d6b054e085c2f88b568e3f1c7c3fa4db390161d6a3afc7170ebd36c63158daf8c5a15226d3c2751b4d36b61708dab8eb6202c3b94da98ee60b8a6d3c2630c4a0a745aa4da5901a1da26d1c29703da174c6cb4da18c5e09ba6cfc18d06f116b614b85ac9b3b0f3c02685d507cd366e1e7804d0baa0fa239bc75b0e221f9c2ff471d8e3a1cda6ccc1ed0b92365e02282068ecf202c3b34d958eba20343be4d938a2e1e862b184da8e6720143d045ad849207b46c88b4d0b5a0044016804915e20c3418b8b3716b22cfc0f581230cea133409687330e221dec180835f06ca09ac59345ad849236445a681ed040e0c5418683170b1e16b42e78af1166e2d6459f8b55024613340f586750dc61a043ff87110ef60c041af836504da2c9a6c8c1ed009a17541034d8f862e2d626c6c7f31b1720143a94d8988b619926c3c5bb006a07fa6c2c639014a09c26c1c63504dd19862ab85150af1197632e858f0cc136060f48055056e083a6b7c4f109de35ba6bfc72b01cb20443a140e381c600640724d7d8192293a6bdcd7d1af6234424288d29afb233c51a8489146d35ee249848d148135de35a8d769af3014c2f0820e9aef1b745314d75814a15226b9c1db095215f26b8c62907a611342d58671087935be2ba86f90a8611e26b6c4ed0a91266e13c83651335187e30f89608f5b1ff43d64d6b96362cbc1508b269ad3147425885789acf03546ad461f927217ec4b6461d8c3e163430e4d6585aa240a6b1c2cf134d3586113821f1621357e28f857a9abb128421a847a9ab7061c0dd440d883610342804d598c6a19ca6abc63704dd35561be84318db21b5c2d54191832200aa215c43109de10aa26ac3cf09aa17441f54d538c6618c42a44d518312062c0154d4f8fae181e40787c48c0b181c2c086048de7140437985489a9b0fc421a849f08f5352e1f8847e9a931b5437e4d47895635162ac85769a8718d41394d418ade144c0a281ad1a7f05ac69ec74310221ce21bbc26b04de063431b86390a910dd61bb854706e934ee31286429a730bb4103801104dd34de2e286149a6b02e405b865a9a671924698c64f0b5534be32586510b5534b60c981bc9a57061c0de4d29829606a204bc09701361522693c1e503f5) (q (ReplayFast.packedGroup 6 0x1fb43f447a988161ea4267415982b23a52409c7470f72204a753c55d1d4d3abe28b8e4e9d5b354c23a843c9d53145c7544eab829205aa754c19d07bd2bc621b854882bf057c5784ea78a3e15da752c0850a46184c73e4ea387ae134422187b38f661f1a750c6f908d2152274fc20904b93a7628f8e158aba385274dc15700553a665fd840317fd3a5e2798d5a9d2b0c140934e938ba20f9a748c55b0af93a3e28f857e9d1b15742be4e8b9a4e36dc1734e818866118273fc53108c138fe2da8d269ba3055c0934dcd8be2086a6dac6c90df936862ad8e3e9b0f171c1f34d798aae14542bb4d718d921be222fc43308bd359e2ab857a9ac700f402084d89ac301742804d398b96173436284fb084d2bc60ac802a8d1f110c22f87b50f5d1a1e343868e902715b473f48118c52196a407c1c71d01026e04d8d70901b0bac69c437783e20dda405c50f1acd202616b8da08a1715ac28541fb8b8207ea403c1f11b691d060f887408e2f16bc38b480583e237423fec1e71b991fee0f78af08ff308946b047f785aa358a3f8c2291af10bfe0f28d86835715bc0d541eb83d60bfa180c1eb06010bf60f582fc841f079c107426583d20992130c1e904c1099e0f4826684c707a413143d9879a0f621edc3cd07b50f761e683dc83f307940fc44618ada1182269c4c109a5133e26084ce835f15bc0d741a78ade069a0d6c56f0359119e2b6846688cb15b4232445f8ada117a231c56d08c507f60f281fc83ef07940fb400d900a00323cfc80d0f3d1d4640687508fdb20343f847b38ffa1eca397c7fd0e5d1c5640487148ecb20243b247d39012201a3e5c80f0f951ec640787b08a67204429947958f2a204a3e8c7950ff51f3e3ca87ec8f4f1e543d347c18fa61f02393c7d30e4d1cd63fc87348e1f202c38747cd90161fda394c80b0e5114ce3e785328f971f4429944eb8f9a13aa38ac7cb09d5003638a800c9d13052c0d4c56f03513a1e28785738ad615ca742c187038a05440de4647806e191a2c5c1ef0b1536ee0f48dba9b2f07c46cb4db983de36e26c1c1f11b05355e0f88d569a8707c46a143e3879e0f8a1f4c3cf07d119e62638678824f1324093420783da081a10cc1ef0431086e0f7821a84d707c4135421783de085a10ac1ef0429084e0f7821289bb130c26e44d98986136221ec3d308790f961e783e487cf0f3c1f343fb87a20fea139c1f104e509b60f8826c84e307c4138426f83e209ba587c009161d0c2e0f9830a875307241d44e838d9239626e1c6ad1b85375e0f88dd6966f07bc59b4d8583e236126a3c51d1a8d136e28c8563098604fc26d4e818fbe029c07c802b02ae356a73fc1a70a62118273ec3f1094e10ba26dc69909b538960a4855f8a1e15ac0b58e250abd38462b486931c2139ee01d80869cf3046c0474e7782920c8a6fac6af1be939d63648de69c9f158c261813f1c9d39ce71d8133027a39c6053802a9cdf0fc428047898f121d12736c20b178d104e209850081ab133456540d181a203540154e6b8ab2128422c4e698ade05140d44e678d9a1b2c2d54e658a8e1bb23d5c8090f551e662d586850d4e1b123a5c74b0f320f02455c07311551dfe402877e9cc70b4c1058bc29bcf0ed46f340b5816a00aa268c4c109a139863148e409cbf17ec4d54e5d8b9e1b9a694c7470f0a0c8a38dc00d0fa61c6a3cdc06d02d51cc62b783a11a511cb63cd873082cb059439e872c8f6b20443da4e5b8d9e1a4c3744da185ba22ba0b6c1f11b4105960b684e302c90f7e26183de9cb31aa437d4e578aca1baa3b8c20b064505063fe8770826b050409a4e558326070a729c4350a9139463588e389c9f1a7426d4e4d82ba0ed46954e4b88e2038a724c6c90d620eac37d4d938986364a3c4c80f0f11391e26083d7099d1e0e40887829c8b14842bd4e438632068a720c6ad0d5e16aa701c1c91c060eb427f86fa8f43130c3d04e3f8a3a15da71ec1391c7715a40d147bb8ffa1eea71cc6c90df538de037816a9ad71a746b54e35886a11e2719c3ad0daa38ac37d4e31876634b21d4c187075138be26385489c5b17ac30c450b8a16125c2b94e2b89fe38a61d28d2c9b93130c6e4474d8f361d32713c74706421e1640487849c4b1f6439ec8090e791aae35586a70b5504d609a802a9c4715a436786e89c430eb40de85470df5387e0e48e029acf15ac0c285730faa20440a2839f1acd380e1d68d2a8e87380c3a14e1d8da61b442d54dc3898e370a70dc2bf19b1386636a83b30e01385e2e1865889af130c26b4e1583b615ea709c6291bb5384636486e89c1f34f40b34091828a37f2047c08f001e0242706c6c90ab61ba2705c5e51c13170c30c440980de1022703c6890d2e16aa702c5690dd5380e40887d49acf1d0c0d443a9875205740de47df82b6359a3eec7dd0f331f7c3cc4e018a3e1f126f4c3af02ba34b23e2c1dd0f8904de1d88de8826304dc098802a9bff15746af4dfd8ade0e4c0c281a88f8b15742bd47a98f8a203c3d44dfb8f8a203c39d4df98daa1aa46fbc3a70df537d62f286f88d1f130c34a8d530b551a16342868f0b5537ce3ef874a9be3156c2bd4def8e8620443cb455f8a1e15ca0fdc03903f50f7e2af83df09b137b6289816a9b0702646c1475b80ee1d6c40587229bd717d42f985009bd31b546f3c6b10df537962d886b50bfd) (ReplayFast.packedGroup 6 0xee40058427054607ac7c5800504c3098462c40059f1609d436d826706ca00141318c5484cf17847c582751f1a099c2da82230eb21f3c67883ff0c0107ae0f582fd070f0d941b48c8485fb0bf40028263184500162da800485fb321c131c3ff142107ae64b8c8b03d6309a005c2fb06ea308431482750db60bf40058f87109e098418f8c9703d6322a130ccf51a2e07ae2e08004801716d400282670e9e1d9c6d3800b06d232141118769170611c4339400b84c616240f58301001609843398471070e0c7c111876917050e1e64282bb16e5099e2da81ff03f200e41118c8684c7099c13180930ce611c45c182b516e500161b28387000a1e3c3c68d8b0ece07fc001826685fb308431482750db63e341b2838717361e3c3c6877f0ece099c131800b01260bf4339847116da2dc27c6cc47183e3e2e1b48dcf863e213e42788511a5d30860f78219003e34ba5cdc5890b0a0d941c3878f0f1a1dfc3af8767060207ac00582610ce608542388b6d18422dc41058d8096db0c7c15d8b6c85470bec1ba834b062e09d41dc8dcf054616247c58c4b06ca0e1c3c7877f0602048c18c8b9a9f1716242c182750772001467e8cf300720da40ff874f1b4e08540f5831f191100162c4858306ca0e1c3c78d8b0efe07fc00283009b9f346c6828c63007217040ff8f871b9d33761b083870b6a00e43c78d8b03fd0a8e18b827505360ee41a582a318ae3374679822d06ca260a151c3691f160e1c3c6876704c60a8c15a821518f13e2e6698c4b045a260a320c5af0c813e260128e4089a7140c2694f879f0e0da41b08cb49f0f33d41b28cbc8fc31cb43f047438a061d0a7a6c2eb1e993e1625085769f073c6430b4f818c6a09b260dc2291835009e01380291c813dfe00a80171c813b8e2f88ee29efb224424a891e9ef7109c12d84289ef3118c29585729eef1bf437f86af1c39055e27e815702b63ddc23d452f8a5e1c527bbc0db00553dd62cd85a10ce53dce2c786729ee3086c35785f10e013dbe1c686631a913ca679487d69edb0dd41bc819704dd3dae69786ea8a7714e429d837a8a2f10ec01543df8a2e0f7a7b4c12700552f461558bd083830eb41e540d19ea203420c8c5c304b903460688f51038206fc0ad81909ecf390437f4f658ac634ac7a8818709e6056c0df84d9012a011c0154f63812a0382795c4971e5537de36a8df6901f0484058880e9ec318047afc7cf0eb13d760c3856703453d6e2a184589eb3064c0df4f5787f2035c23d4e9f864601ac74f4e71816239c27a9c1c91ea53d563d383d89ba3063c6e84f538ad23d3a7a8c1571a553d3e0c381a29e9b07641e54d318c5234c27a5c5650caa1baa7a4c60100ee3d1e39387ea9e8b11c425c4f438866118a7a0c5430df93c960a48f249d37056c74d4f398ab23ce279fc1bd0af6388627884f31c4106f629d8539075a06f41d686fa9e7b00ec75f44078f561ad42034f3b8a3a12c42bf4f39895e15f23c3cdf30f0d3cde0668f0b9e1606ba79ac18d0345111e2a883d7088d3cce29c86fa9e6309dc1428283196d3cbe13e827f19ad249628689249c1f05147078e689e5b012c6e34f2b80de157a492c5070a262492207c41f081e140252ac5e90bce1402494c9290a1e2952794c7b108893c662e28f188ea71d4c0fc44d187ae1342793c6cf0dd63c8c1be4f25828a254a791c29502d936966d287749e43063477a47438e863c2278fc433019a3ae2455c06d11553c7669e8e889e3700440444ea38a0a3a8a3a0c09f0e813c662e186e69e2f184c25e4f158c6a09ba388c62f0e2115ae4d381dd0ad53c2e75b84648ad7269c7858e490ad5396e04c826e935f016c73d48f58ad2396a2b5c8f9136a26cc70888f51e263bec2b486c90dd6172c0ec81c90d1a25040a2854b098215ac4578841108a26844dd89a5133a1a8c744880b0e8e120c24a848f0e2a26b44d783ed086a1ecc23c4f139df615a436486eb0b9606341d38d4906f638e431481f109ee3904788c3d30a913c3e035842a9e173c2c786c9b5137a1c0c4dd4f0b869e269a784c54b0ae53c1e2f28e1c9e0b13fc0e14f0387423c0606381ac9dff387437c4efd873e06aa730cefb0d9215a437585cb1c72398437e4efb8d92363a77cc6290b553bde1818ef58daa0de2769c0c91da6118a779c5670a9126c61d58e1d0df523d677988f50a1e26c2779c5090a0623da778c06d1c491e9e3d387588f6719c433785aa8e9b1be437d8663071a1d3423243fb87f61402223c4cf0f66111a299c6c70a651d363de874d03553bbe07281aa9ddb17441f14eeb8daa1c02774c3f108f11a9e35386789dcf011c1f2445f87de117a772c0d700553b8e030821a9ccb399471d4ee18ace35440d14edf8e8615ca76ec6c91db71aa437c460f8c1e16aa76cc5d51b8d304624a8572979730445e5822317791f6e3dd87da89a7134c30387d70ae53b5e0238dc69d130e740c28e889dab13dc2a44ed38a62069a768c3f10971359e28a8d669d9f13ec2404ecd808e0f9a409c73d10253b2e04a80c2837b13fc0de4ec98a3a15ea763c6c90dd53b161ea806b08593b0e309860f07cd3b060c686cf1d693afe02b80889d7b0ecc75dc6d50df53a860c686d51d413ae637d86f9071a198c0d684631d6f1eec3a44eb58dd61ba42a485cb0c5a196a759c45301853ac604b80c29d2b))) (q (q (ReplayFast.packedGroup 6 0x15240508eac9f67076c6b4468f88661a3a7d8c6a30d6d3ebe1e78563027e13627d6c4c507a2149c35485009f571a4c3734fa98d922c747024fa790d618fc4224ef5831a0e9c77a45898ac61622735c3cf07a639aa732c3cf07a6156425784589a6b08643fc4c278ad204fc34e8e649663092c1034b1d8b42164c69a483d8a8e1baa3fcc83d16621fe4613822b16393e96036855e86df0dbc2a44fa390720a7a0aac6b102a93e6e2b483d3098a3e6a7d0ccd1170a0a9465845898a361622794c6c907a613142b48c7b830e152261fc54d090e10cc7948c1a81070f3c1e880830a4a10a2598c83d166230fc1108c7a9f3f09346cc415582aa14023a1c74303513e762b48f9b8d9e06342a44f999e460df27cbc6931b1d10ee069843b08f52c2e58586570c561be2307c55709b1182e305860e9f2b15747224f93862a068a7c8c33704293e3e007801901850fae02385cd07d53e3631a8d969f1709ac13680111ed93c8e04c8f229f1307cc0f8837c967319e42d5463b8c7616aa3f8c0551671079e0f387f0935f043c4d74f8780b6021a7b8c1f104e216840154263808a098a7b6c58f040d3d3604c826a9e3301141034f0980d200aa73ec10701c539861948e5f8bd60852180c6750601373e0c28e689b571724129803f040d369603b8d318e4e1d5a676c5970cb5337e18b86e899bb096417c4cbd88ba234a656c423011532862f58218992f18941324c838be208524e7c061042522c64e780c9116131ce311864498e3016c10b4c6f80b6084a62dc05b18b317ac10b4c57965e30aa62ac05318450b7e1de82de988b044425c4c438b6a176c7b081f89877176c3004c2b80aa0b14611c5e3041d2dc60498b708c9b19342d54c21813e350a60ec7d51837140c7844c19841e2fd63008bcd8f9e1d8a5e2c5f11b710236291852701192efe0188d26976f019c030847a973736343224b718c4e0a9c1718da504c92db602a85e116730aac1718dab041d2c5e1f7848b08c10cd627f86f90df617c419a821a962b2c5451a848b14812c562438491146d2c2e3148656960711e4240810509791a4628c85610d22135a427c41d0b8e01041f444478a0a111a423c5c30b961b1241cc09904e51fee02085c7083a0f9a3a9c62f0b9e0a4c32d40058ad200122c4c13b09b1002e3648d6a800b1b2437483170d92002c73083d31c7213dc2a486e9003e00143578e831c9206641e587fb06220d2c7c185891075002e36487530016211c00a8023018615a422a86ea801720e47a68e390d5e3a0c1748f83001520e63a981f103da00542ca86c9053e35ac1f5475383da07bc2ca80051c721abc27d84f11d061d4c42382eb0796043408a84290c2a0974427883d1071211e2d185950d9215a437580b90cb51d4e71c86af1d061d4c1a58f828ea70d2c005c00503e207cc1ba81ed03de20e43a98c2b1886311460e82b50016211a3a9c01503de07cc00e8753069a021a427c1f103e60dd40f78c8319d233b46568363056a211a41fc5cd0ba21b9a41ec83d045a089c1188b02907b20f41178223162920f660d8b069063159432786ea8eff2bf45e68221177d1da64b88e5f13751d4e3a9822f04462c5a3a9cc8304422ce22c4cbb7178a088c5fa438788f619ca005cc4506c630aa002c0050d921bf40f58629001607c47898271004a3982005c2fb06ea002c42f83871df515ae07e811708f50e1e17d83750d921bf471c81eb0c52002c34d885d1c81002e36486fd03d618a400580051c7239241af856b05fa16247b883868ad7164c2ca8e60870f0e1c637836118d9002e3648e051c721abc741882f069638e400286c90dfa18a4151800b063e0bec724856b06ea1d4c7c389f28ea70c7c4f9836906c230b4111897c84c3088c1138c388017002c0f582610d921bf4314800505f638e43578e830ad61d4c7bf834b0ed11d4e78c85cf0ea5098636486fd0c52001417d86db077215ac3bf8f190b9e17341308cbc8eff38e436486fd0c520bec1ba80050d5e1ab4741865b0efe3e1c417c34b1bc11e3e04e80dc8eff20f441f8d308ed33e0c1038753997a316413e8cf48b1307c431a8f8904e107ae3648e0480171b24702800b000a38e436486fd0c5207ac2c482ed054625c411183c9177507ae36486fd05f6001400586290ad607ac1ba85f91c721abc27886730b120bb41518c47185e0d9408781171cfa2c2c62b840514211626005800504cd15ae7b68f8085fb007400f8e4083d7002c00281eb04cf0d2c17941eb83d6044c5fc41eb84fa044c5ed400b800a0bec36486fd1c720ee41e5834b069a099c31482a3001625c47b68f8103d6328461d827d199d07ae0f58c2f04f2311a151c5cf1efe081a133c6eb0dce158418b856b04ce0a8c62d8287188d0a8e141828519ed099e61d8cdf0512333a131c5cf040d07ae14182771bae32ba005c223044e30ea002c6c90ad21bac14a8e491c721ab435786c90ad21bac1a58c211d06378437483170ca2195434e86fd0c523dfc6e382750db60ee4002800b18e631bc6368c1919ba31c2005c2fb06ea1bac13a86db001607ac6178caf0b6a088c3a941eb863e213c1b08c2d044620bc4188d2e80170bec1ba8cbd1f0e373a002c2fb06ea392471c86ad0d5e1b242b486eb069630847418de10dd20c5c32886550d3a1bf43148f7f1b8e09d427d84f10db6) (ReplayFast.packedGroup 6 0x1be437d8663071a245c0d5852d0a6215cc3ed84628a570f5438487031466237c0ea8933028a14ac50f8df7074e04dc3508f2114120bec71389ec8a571c0c3848a3303aa24cc1ea88df0a1a2c5c07287d50a56292435bc54d182114ae38187091466075449983d511be2c5c3a3873d028a143429586b71c6e28fa58bcdcf073e27b235bc1851d52296435b89ec8a571c0c1ea88df0e1228cc0ea8933030a14ac5288145092e28fc6a680c5034e1d1c39e8fb906962662295c1450e06143424780c9034e1d2407287bb0faa306c2b98a590a56153458b8a4907be28fa717c5ab086238ba7b7c48f01923dbc48b87d5034e3de629685729edf032407287b5035a3dbc7694efd8d620eac37f4eb5859e097c16343df827e0f7a48bc74901ca1eec3ea8f788d6f0e7c3a143e187c2116226ec0c71df90f5638183d503b21c2451943d583b21c24842843f09ba1b2421f8569210607640e987091456363c375867b0d3618f41ea818d022a02dc61f8eb50cb6289c27a853d0c5211e21eac70913ee1a8c48c81451456143483f8a0f0e8a1d1c0c2839d0c0e1f4c39e89170e86412435b816b1442120c1ea508383b2420c38490858172289226ec69d027e1374373508383b21c243818a33026e1ac40ec81d30e121b2437c8d8f0d1a1a6c8418918922f153428684910ae61f543eb80e50c0e412c48b8dcf1419420e2a6886510c6283c4ea87b31fc6202a5a9cb5318c6088464c508194aa185a83fc9f71d12283a83ec5cd1b8d41ee0c68f88a0f309fc5ec50779bea40b469b86e4a07b02e481e507592060b3447c50738fa21d8a838c0731bd941be0a58397035941b63a881fca0d737c42788e3898ab089462a506985ae264a7e4c0b11f91419e0f981f106e920fe41f8dc6a0cb0ca437d4c27817204fc34e84dd184d34a603082188ee3052c1d087708e63052c1d08731041634a2831c5970cb141860a28d3f034d417e02b802aa0bb05140a5890ea0b727b416a88dea0b311447734f6d808a02641488f6d04dd415e6bf80f69f770b5407b480990123eec45350558aba3cd2829c0970879414603080dca0430f5c810845f890a117a777ceef0f2d413e48e8923091a2242236c46d0a013a062438e80a09b0e5c4f95021a0424122825c3d72093141c2a884cea08f0b744c9504585223b92821c6c9076e1bea47fc0c711fd410634d868d0b5523fe06488fea07b02dc81e502f8a3a40ba81fc63908791f2e16a80f489cf032421985550ade06141c986c7035613943a284e70f9540f671186d50aba1bac2e5865b1d8218a481dc4f70df140e62c68672a06f14741f884a50851266e1e8899aa06b1cac07a415f815a057a819c339076d13962b784e4a0631ac437c44e5886603242448eb7034e13943e58744a05f12942bb4d759aea0dda816c5c30c2940ae219807ca05327941688992a04f1abc3805025816e360a811c7a507b540863dd87c6a03f01cc0b5501d9bd608621fac58d07e9406e2c9859b0c29406652a8614a02f16542ce86169e5b16347964ed9812a23b602b80dc911b23b4038888c809b013476c5015907e0f8a809cdf51f0539ce00c818b1ce540462c785970c2d403e211861c9ff7025406e44dd8ac613746c98ffb1d993a4e2ca85a30cb53726109821500ca37aa307c5151b923a4c307500d814a09ca7eec3a71fba15ea6c3c4171b0d402e0c686d506f50fd62cb865681030fd4040842ca013015c04350078b1e167c34f500587861bea7fcc5070a26249a76bc5d11dad3fc67fc8ff09f9f158c18b8fcea0071ac437f5001853619727ffcd85013215247fec6d304e13fee2e585cd09b93fe62c8859f0cad14ce2b785329dcb026406140d381a63b92134c26906f53fde2448eb89feb158c7e7cd931f9d3fce0728f029fe3172c34f4f1d9e3a3ee2389c3f10e25111e33e84469fdf0e9c1e54fed8ac613727f5c3a71a913fa629b8545034505660c481589fcf01ac2af4fe58c7e1112780c1451e013f8e2438a2687ab0f542fc8f0e824b061c69581bf012a04927f0c85510ae00aa768c42d1da210aa7efceaf07d610aa7eec4f11d753f6e1f8843a9fb3016c0454fd788fa12041f884bc9c4f3c0c1d08e269fab1b546ba837a9fa7229c03789889fa30e0c4894fcf9b3a13727e6c491119d3f2e06381aa9f933544739436b84be0daa7e3c63d0cf61bb27e2c00f002203727ddc80905b625c275bc4330192069c75b84609bdb0e4c0a28dcf1a7a37b2727c5151c9d32a66208f2f195102ce1e884c50a0102a605480b30055146e2c4851b1d263eea7e1c14f024d3f066688cdb099a2e92678cba919e2133467d4fbf885e10a42e38dc69f7b015c01d808a80fb13042a887ca80f701ec000807c8a6706142994fbb82761e826ecce3b02663762268c55109a104960ad81250055310e1168c4296db089c5b64fb98a261e6a69cc5c31a7120360f8880c9f63144c7d84cdd823a3372269c54b09a53cbe13b8f2e925324944944f0382963c0a77bc3b11ded3aae2898eaa9ae715746b949af847e26ba7dbc5e51bc13e162ac8f84866b019419a41fb813e09aa0f2c1e503f51dee0f8877a839b05440e64f958aba3eca307c5150c1d3cfe0eb8f9483a3074479f47df838e1f7a7dac3091b85145e23f847d07f2145a756c187038a068a0e6c1cd1c511c4e26187128143)) (q (ReplayFast.packedGroup 6 0x155c6b1860e92370b843bb875f18551e063c087fc919b1aa437f48a38bd636e231dc4c5098e14f429f863a8d0716f4341488d911a228c039806d11992236446891a9b7b171c1f449d9888210041ec45218a4215fa17fc5bb006a276417f4c5784ea196a341c4cd108636f43414bef899a210c6de867e8933117424c4bd1881e18723ffc67502461ffa197c4f3065e13521b0cb6517f20d841b48bd896d71c1c4da4b6586c20d945ed44d589aa0864032850093d317ac7c849d98eae133481149d79b1a07fa20ec41d2155274e4ec89d713ce1c144e949d78e0e1c0c4eb49d993de27a438489d883fb315c0fe48b381de11744594b6196c22fbc5e88b6a96c32d8415982c517852d865b282ad16c142e600c8011011542de5f3821f178d42d600c8011010d2eae85a803500722eaa85acb99006e3122859c17d084a023a095c123025542c6361841f0c3942be2df803503f934c60198d3100ed42b62da81fc84cb1d8c3b78007841e001c13250ab8b8e186a71bc5111c6d40d61d680049ec7015c7b14e45838e356a57dc43f09960f5c7738afa828303240a0903483bf077c72247f58246133433a812b0fea1a021eec12b1fe60f72768d0a31da212f2854c3f30859429e0128017018542962e88ecca147148c28f84bc887310e424050a1916a0b744ea509f80360084070509d880a233a84dd097132542661fa8de0a12f265c38189989a6334c40f25095813e09ca848c70314091f863f080f4a10b0ecc0c98ebb1a9213fc7c681c2835f06140a5839d035d41b60ed8d66824b0674092500d8b5e178420286009fc316cc0f383d90f3e1d727e1c25502ee021a7dec5c120d93e265dc827717b13c160508f049ef307240c38563027e068a0c7c0f9012a021c01588ed031e3f0a54bca970a913c2e2ae85769d9f11e423e83f901b93b0602a82ab041d06fe0c381be87f737ac1fd4e2f8c6e09b2713c5690d9e1baa6bec4951dbe3c0a69cc6a30ee11c063588700983b04dc35882730c6e1be24d8c6d50df11e3e194878e9303100c1ec483186da350a3c7c23704251bce8428a2e8c7318e413744e38c1a182470e4465835a06ac2718f7882831ed40728464804f03a42b881a502c6078c0138141078a3a0a0d3c01d004603720a0c163034d009e0b1802702821b242b881a501d2078c2b3800510621bac32484350de61be433886e907aa1a3443f88810b551bce27884ff09ee13ec17e86f70de61e3c240402787aa293c2478163028215c40d280e903c6143c01347e58a4634e23edc5031fc1134628284d08f5303e47de477d8c724032199c33306da1df43f282728a5b15a476043df8a0a1ea20e9c6b11361069e0a081a50ae203a41a781e2828305141ea81d3030a1f6c1ef8d4d0a56031433181a70e9205044f5852d018226ea1efc7db03a60f544c083df091e293a1efc0e50faa3a1c1ef9090930305144c047db83a60f543ed8c1d01ca1f54743854f14c5307626e89ea930306146be81a68fb7125c51e41d383a60f5450e44639d9e1bfa1f0c06d1301074e1ea87db03a60f841aa88dc87c306341f086cf1f121f6c2b383d51f3620c437586491c821be433184631c4e0d54527450b891e425460e43e18fb6074c71788df1c5e0f543ed81d51e161aa42938567031a1b547889099086a394c26184c7212e296409b8a09110a27b42a587b31e06211c07287d50a16306c51f848307c1426671783d50fb6075478586a90daa425c331846314a1425e36a8eda9c5f1c1c71787db03a607544634e2f8e0e153c1ea87db03aa3c2c35485270ace063436a8f11026e3b6c4fb89d510c6198c781846301ca289c3ea84350cde19c42858e2f1442211c24f83e09e17298c3838a3088c71bec1c680c9091e118c27184df1d7214c47855095891e39fa4c3c0cd08c5228e451806f130d424e4ff80cd1389422606690888fb702e484944618fb61182849c571034a420c0f14917922e306a841c6d5074e420c37e50918a9e152c52d508f80e6389273fc7b501ca03240d681ab09d239fa846c14503593f6e2e782010cb53f1e8248fc708851f2e06387ca894f129c7ed508b808a4112844c399035927c61cf89f09dd71b540c6837b1aea360c27b8eea9e231314788508785b603d2842d085144132ee68a8cbb04f6336a842c497118d420e0c680c11b060dea83fc43508f93fce39a87a29fc3152c2674fcb85b626827bfc48f13fd3dbe16d82dd12e13b4e047861d0ff13ad609484d29d53114c226847898231e7c3f44b17833e1522232c0c908c90566099815888cb3b4c274846489bb061426e452b886a127c77443d58a1a1c241ea852b0ad22c5c46386c91822063471181370dd6172c4fb8ea9144a153424a85730faa039478189d49d5304dc4fb814b0d92218c43286491c821be43318f6f144e389e21a86711c5d30462958709162e1b241ea88c70a1a283c0c28c11144a153424a85730faa039483f86b10df60e347e589d498230f543848b170a56283c46381850d92218c43285690dd620c40608649134e390437c86fb0cc60e344ea80c70fee097c1634b178a5621c61e28004804f1b242b486eb0192118c27b84570d9215a437586491df6172c01382fd1efe00141c68e4902fe062c7f0814b0e86002c43988711c81245e7f987d48a5b0e7c75a42c783560b1c0a0874888c7) (ReplayFast.packedGroup 6 0x210c3d1880117b21b8c3408675061a2f5a323c6471dbf2f541438bd88c8f37fc5d98275007e2cc412585d30baa2f945ee810f2172023c0618163027210fc5c9812f8c8e00dc266812e82e701640b980869833088c2f0805518313b5e20c8e3b8a360222716c2411c590c0609183009b272ecc5e0828117710f9e02383e71b26371a5f1cbe31bff0a2483c4be397c609f46004def9e7e12f26d7cfbd0fd135fe2f08736966300fc5984d698b6a08bc2ed84050c0228263f48751215905c635a81708b3f167c32f418b8316282486b82791f1104be7f9812e9a7f09d432e4c278bfe1f9c606c7cd0ccd28260c58bd517660a0c5ec418b831609d450380450b9e030c54786cd8cba196c2b486cd012d062e13a80450186281c131818b0342303413c8a911411303613a82631526282604b862b1fb5062e13a80450186062c5038e3b0cb9281e5028a0717c609e46004a07850e09ec5ec4a0597aa2fb41408be693ef133401b87fe8a37146c1f2452183ae14824e2c03b0111268674d850092a30e4c3a58e88921714fc76d48b988663f923edc6070fb5063e02b803b031d215e03f8e7090ab1aa475d44639e82118a405c6a91d7918ce52a861889bb14d428040d789ba125476f409b81361aa450380d713ee036c79f89c481b7026c27880db141218cc4a890bb101518ce06b89f7121618cc45c809b0d5a1abc06d8a090d9213dc2b4885510ae363c37590411a5e27e44d08fcb13e641341bf8a01878237bc04849f98ad206346d78e268c67026c27880db141218cc50281db1be127163848a048137026c405ca050c6718cc50380db1c222822319c0d721c1026e04d8f3f1215026e06d8a090c6615a4405809b12a2061c721497d8ad21b2486490230dd5026e40580db141218cc346869b0ad2035c42a81a520d61b246f886eb0df213b41db818d0135202e06d8a090c661a4c503868d0d36393c2b4885510ae076c0e588b912a21b2471c86eb071a1be431487b32082424c6fa8d4100d601bc4fc851d1a8e3b5c854463381b6383450440db81ae27dc06d8705140d154e09f87a081b7036c4be443d8c6610f206dc0db101622e206dc55313e6035c4fb87070e0a036c5028a070396075c75386a912a2242c2418ebb138a0514036838d018e06b44ffcd7f1f75154e06b89f701b627fc1c9855312a127fe06d80d713ee27fc2a9c1cb0aa527fe40588b901ae27dc4a887070e0a28145038f3f09b6242c50089fb12fb0d4c4be49fb828a34fa405c0db01ae27dc0ed85538e0e281206dc0d713ee1c1c3828a051bfe281a06bc0d71412154c502870321cd035e84888b903b2309c2b480db12a20d344858553140a424445c81d910aa215c500854b181a27ec7e480b11df63c4c36486eb0036172c34689f3138a202c241848713fe035c3d98516981b424405c88b88aa7424445c81d91c0215746b48a0713f2154c5048f3920da27ec80a8a0106960f5c4be861d0bf630322a9d091117207642ae8d6913f2380450380db12a23f747b289f314023ce46b984c10aa619f44fd89ff209610cc29987c2a1234244873c34f140d424606d8951069a242c848838d074e27cc6e787470e7a05147dc834b12f943960ee83caa12342440028a08a1230d3448580e9069e281c848855d03ba15f42bd8ec909da13c427989f9069601bc4be8bd1011e3dfe2fd8afc9ecb07746b340db83920eb469581bf03a228141a6890b10aa215c7b28a010696152c4be80db1efe02c445c4f7f90ae21541d68f6503920d2c4be81d1140a28042a583cb1a56050c1a6890b01d23e9424a89fb01820bca06dc14310aa215c0688e9b1172036c7bf8fa49ecb07240928f64a1c7148c73750e18e1227da840c5c9210126062d98980a1bf064c36a83b306f5001e2f186270572001a3fecdb30ece36042c287fca1bb095c30c50db996a322c15b8b88997f32fc612822916a532fe0fa822f16a51cde39b820e964f32fc2018b26a1b3100c62e5027842a320c81350d797aa2f9c13e8bb4a0c7170c32b456f8922306a297c7490f761d1c2b783ef019a14bc233494d94621c0c519494793d60b5446e4945911220263828880872b20244d3898505b2231a1c8d04d072a25341c88944872b0e3c1ca894682a7054c6b0504d872641324e4d0530a91027604e818701bd270e10c81731bd527062c6906286d327244a4839d13850c7e1b482b5063e27026bac18d06e235d286ac6931c19434e0378dec9e5f434c7988f2f193d434e61c8c4f04f630b269fc06d0a1234fc6e750d180260c2a809c6c92025433e126861884d300ac0ca8268a19b0eac35885010a7e1bea1efc3d707bd1a9e2d5861708621a2418486a69cfb06d473e4603848a32820b8c02f0b62100c26683db1822180a081c17b02e2140201ec175007a09540819008a1970ab433444eb87de144c27587211c6d43263648569030e072c6f884ed09e213cc37c80a11ab5431e0e387df1f91431631f89b2a1871a8c3984f3787de3cda860c3ad0392061c0de81a3024b04f4092436b8d8e0e0c1b54af195e216aa85ec55d217942fe2ae851f217b072c2bd50bb839637c204dc09b0a9142ae1d78e849f231b3c0c68f90a047061c22b4f9188ae389a41ec569107931ee32a8faa8edb1b242b48d710dfa13dc3588c7b076d1c6e38d876c9ac7147c35486c48aaf)))) (q (q (ReplayFast.packedGroup 6 0x2dd4105883506b602ca57ac35f10eb21d443c485b90ea220403e8af5217e216a57ac80b110121d64408875128b01f47cd885e90eb21d44328707111121d603e8df910bd21be36a83d3098a0634779435f8daa2bd203ec07d06be220240ac67d10dd1db605d865886bf20541af882510f10d7e40a876d034a0d7c2d080250b36007c43c83d51c92001433980e7109a086c1e18b60902b0d7c03e85a50b2615740ee84e51d92406c43a88150d3e251460a481586be07742ae8ec9102a25161a588690bf620ea40ac35f00fa1db40ee855d1d92406c0d2886d004a007c7d480df16d20324066881490eb15740ee857d1d9219ec41686e708a62c7425b482d90e619f444448258e0622223e1c20b059631aa0dfc3ad037d1ebe6598ca5050630ca3b6c82b06be387c27f83ad1eea1bfa348c55d1d91055629281548b132204384887886bf219403e835f07a616842cd86730eda2512299c13f1fd9139628a8fae891706140a28eb688872fe45b28bf280fb0d3c03e886482a312140a84083828a139203ec07d0106208a059c6a90165020e79f808282a3155426083d70a0a14cc3d787c308861b74267408390f20544348870706be020c4168527077213141e886a902aa410a041c1510d221c1c1c98185010616243a181431f59020e43684830916123c4348083103916261e884c50a4e055435483b906be0f3c821858910e91a4603e882282a31c1c03e8f29104a05447d6407d8d221c1c03e8f2911111a4603e90bf10f1139e1e788730d22222203ec82b15fa1c1c436887901221d1c39e8745030a1b1c2b6851f1c2a2e4c219807d09cd2e4e40e8af710d6351c43444e789ce136c46a4b6b890e2e4a57ece1111112bde0a28e3695eb15740c68f1093ff071c0d149bf83ba25c23f0cbe31b2519b629f85008cd7188c2dd86431b1a2efa2b9c7e10ae5161633585850cd926ee2ad8576937336c470b49b78b62100c42149b3836a23b24d6c4510a35134605c865c82d314140b484d093570c5c36249a595ea2bdc1b28af8933f0c5c72e8206933b2c241128c1e93031b2483b497d8a92112475849718aba3f72204c3d70811204e06c8e44891b032424683ef028a204c71b49438a3a1f124a0c4f10df1077e2ac81de927f18a481c881091f342f4276897c91ef06d407143fb9b8a0fea457c24718b522ae6c681e4908315346be4407880e1ee20b0c033130102ce00f802902c202ca0ebc6a9119a3c1c37d40db83ae0d3c4d38355115623dc4ce851f108225c47538e15217a120c47c80db128222bc03680c713fe3c0a485cc7516f60adc64f48fd9906242c6e448f791ee075c1a78b6b134d23ee2f784770ce523de70881d6915b0ca4641404b80960f92455c33d03ad200e287879b82921e6a3c3c1c907951da63b887871e050cee10a8c830be61bfa0ebc33b10060cec0eb8f0c8607085464186af1ae1075e77d8569206a26740eb8e4302fe26ec181884112e2026c861894086770c0c420833b07723cfc1ae433b83ae21044b889a71e7e15743e28ec90afa42c43b4833b1e72023c47c88ab15f90cee6b389b30aba3b244d587690afa3cfc773897111f226b403983d7169e044404741d78676075c0ee89a683af0cec18188410772075c1ae433b867623dc4568871100523de5e689a703aa23ec38188f6915b23f44df81d5134d211624a8ef0867726ec19d88410606058c1ae83c5000a1c0c1ea81c912850cee0b1884106060d741e483c512e243940ec81c9136e267c456893f0a260524351879b133a1ce43c1877086070cdc4dd89a70e122114420897106760c0c4da89b911f2269419483b51c1a404c1788941062e1fe40358dec97bb3bbc1e0430386061b3c5f78e26908b211419b89a682d337ec0b449bd81c62dea4dcce51108b26f438289ba90830d4c42089bb0696269c38289bc908326e42ad8be11c721b2435786fd0dd618a442088452082363a4dcc9b517c226e4741834b17ba269a4dcc3531bfe26dc4dc870517e937fe1a98dff137e2fd26ffc70717eb0d2c4d34b6b96d626f25f0c34b06a62f8419c89a713761c145fa83b7137a360636a8e0d1c4e0c445f744eb8ada13aa5fac705217a13b44be89bc97df06347cc4be583b63a325f0c3531007200c4d34bdd8e1226ea3eec3c10fba306a5e6c7070e0a26da4dfc9b90e1226fa5c9c54d0ae5200e4dd87091369200676780e28e3b27544f287090e0e27ac76e89ec8d0311446c346478b8e3b32095c12b0c8e09ec1408dff0c7a09d46c98bfb17ce09246c8467f8a020cc480e46758bc218045e68d808897011c2258eb08bfb07a404980510e1d0f7626685b902461fd431f83dc8b0f08a42c3412b8c8e09ec1408dff0c7a364c5f382490255161e2f084030b722fd40f3412b8c7a37fc6c98647050209ec5f385b904ea36646d18bff180a0c545ca8037061a2fc433a812b07fa1ad45f7412b8d6a19d401b84cd0b72161c33f840310062be438e810f0256058c0474587806e16e44218bef0f4a161c3f585fc8c8f37fc13a8bb30c8e0ff44008bdd17b20a1c5ea82490d020c545c94681806e1a02421c037108520066ff8bb304ea36441248ede8c8f37fc5d98edf049237fc5d982750c8e36645f046479bfe2ecc18a864715ea37fc5d982751b222f7420180331dbe2e4c340cd9117ba16e46d18be5099a) (q (ReplayFast.packedGroup 6 0x29d4551823d1789113e7358a6885bf29a40188015155a16d41178f0d0eae1c9c3ac87cf05be2adc2ed844e85bf101403b805100a629d4084caa3047a36e42ec8600802b29a40188eb704ea08ac786874f0eb21d446d987cf0eea042455b80f1002a2af423382e315460ac45598be3157216d403dc405187500565348109156e03c4018822b1e1a1d443ba87590f9e1d5c3e087271d6e09d453284bf002a2ae4202807b0c0a1c24173401594d2042455b80f1006208ac78687570e4e130c2f282df1d4607bc00a8aa300a601dc1fe84011b7a2ad216fca6902122adc018822b1e1a1d5c3d28eb7098613d42768abb13b22ad42e3804707d203047df410994d200c41158f0d0ea21dd42e88e6b157212740848a7501d612ec16f8aa289773adc13a82ab05c504262e8849d07fa051c23881090975127653485d11cd612722e8ca69045600c478687570e4e399453a814701fe17442ee8f45093b2ae4534849d1579177675b82750e29174611580311e1a1d5c3938e6514ea1d643e785b50bb9126e2f08600828f29a42e8849b157239ac53485d109362ae42da8aad028e00c41158f0d0eb21f3c3ab87271cca177453a410982122a3a2eec6010bc2176c5518d7d1579126e556803104563c343ab87270e9e36cc24d8e6514ea177455e84671546177e12288a28bbb08ac0188f0d0eae1c9c7328a75028e1e943aa87911d6e09d42f284710bba2a8c029807701d22a3c0ce8a850bbe18446bd8715887e11444a28ab48c233adc13a84c7098618443098417156a210c55f869f0db62ac41df838a8bbf00c41158f0d0eae1e942ef8417156a210c6ef8abe8bbf08ac4c445dd848a2f1224dc3fd155a051c018822b1e1a1d6438f87570e4e3adc13a849b01d203ac0378a751cc22ad42e085dd1576127455e85e508e235ec21f86450c4219ca24ec03104563c343a887750e9e36cc75b827509391776018822b1e1a1d443ba874f1b663adc13a8453096e11c455e849d88ce1c645518be31565126e556849b157a179424e8e0906a640b224eceb703ea0a7a16fceb704ea09146be88ad14ea2acc15782de893700c41158f0d0ea21dd43a78db31d6e09d42338aa3048a17ac17182b31b7229d2233c2ad18a9051e29a84ed0aed01ee078822b006216d42028e650c02181424d807700f612742ed85df0bba144c21981470e2a1ee423345d194d23d0477c821d04ae08f455c8aa30bc200c478687590f9e16d429a84ed0aee113e29f84c7098614d430085ff1bca0ff420186b3157e2ad42e88eed0d3e113c3754f418a6a13b41e4857a9df33be417b4f0d9d6e09d40fb4f078bca3a8a77cc53509da3be2735c4c31cd5041e0838a8e992f100c64b4ef38a7e13dc8024eb79d6e3bbc75b8edf1de53be62bd811f0aed3bce17a8eb69ddf0f245474edf82262a3a76cc177151d3ade5568ab10506036a751c4c7098a170c77c4e958c5219ca73ec11f151d39ce29f903a9cd70ff42018405156a416455b4e6580a203ac03b4e618986011c6de868107fa2adc078807a9cbb04345474e51950a391e0ce8a8e9c8b00ec26284c9012a417a6bdc4b71af62ada719ce3315420a0454d4e33851209f455d449981da110424c4b178bc630ac839866895eb176c018822f080a2bd21a8c49714690cb60da83c7065a041c1a88e4b076e26c427b86d51cfa11ac0c68b16865b041c0da83511c9640c41e38107065a0bda1a2c01f004a0372196ce7d06a211bc19681b5020e0d441e38575068a078a70cc5051c8d0cb6195832d0cd9383e04f90509bff13ec37b84789adf1c1451e4351820e06d41e38d6f03c60d445764d6f9cfa0f1c08381b50aba0bdc2bb84ed1ade11d437a8549031a40ca516c09520a1288e51183d7145937ee12b82f68f7f40c41db437183ca21f4680436f86e20dba24cc9d908021ccc3df84989b8b1ecc76e4b5588062d526c9c865109a0b5440e4d8d88060f6a6bec09501fe11c403080e099c716bc2ed87171d2a1802341c0370d050cbe27f832e86d30e441b448b3856622ca64cc0f12139325e0198fe093ef00d47de494580722512412c555104926ce04f89b2908b16f44fb47878a9a21122abc3a50f0d145628a855693b316e44ec4c6b82323f0a011c025004521d613d88748e230a4c3884c258c52385a5fac0f91db12fce12d90b2908716f44214be3848a39825f0c2971f3d098e14e8262814b029481f4639814a18e25e6ce6b00f92e4e6dc85971b2d2dd62a88fc696d3144c707480f838e203a011c0231ce5065e0cb8fd496cb1544751413f827e3f3a5b0c17704b91c661de8718963b16d401a8af59ec207da4a2c5c11eaa079245cc4930c8921f62dd8d2690eb0a940498c9690db21b443a8c3d044e318a43ac223043e338a436cc9918f208b4612485b890e234a42ccf7d125521462dd8bbe904b122445c48158136082c4cc476d9c6213fc70c40d9874a03647ac41ab819a0e640d5435f902a21f2059c5a10b261db203ec0b300fa2514412407d90f20d7c03e484989e235c203ec07d10bd209e0e48e3289b3135c18d84d88167216c03e80b315ea209a3b6c76d1cc902ce43a835f0166220443a807d1c022162059c07d10be04dc43a807d01660d7c42840b3816601f457a88488167007c2cd821b004a216c07383970772220443a851f00fa21b40668af5076e) (ReplayFast.packedGroup 6 0x29643838a2a95630a6c17941938daa064a53ac55d039615f20c9c19307663af453a8d48955f02941b747af8f5e2ac413e8aae95632ac46254abd8696098a55dc11517712ae602985e11e912ade596827d16412ad62d886b50e292ace5b78c39054a30b22c1ccb905662dda2c0c5810b0619a2558c7af04f230f2557ccb304ee334a556ca9b155a09f41418bd4955b2ed4551c27917652a6e5dc8bd904ee2f9a494c3d107a611e403e481581b62036797880d102a09e41438c36902b31041408c28901b3cbc798828919511bbe1288d98860f0c1c377477f9bae3ff4375468b8aa2386230dc8051c5e1baa2b6c0390ac317040fe453b8ac21b2c34586e8894f15b4815443b855631b2151ca550c350a2e2198b64823b0a2c1d383cb05d20472145c0db1e260e9c1458c0905461c4413a83a70a763baa151c3a717760a8c21d8bda85470e9c1458f2318110a2e13a812b1b063faa08ecdf70d5e04dc7f583a70daa409c5e4811d17b60a2c06d812b181218a421d82a3177510ee13e8bf8851704dc1d3881517f20dd436f8311181504766fb84fb026e3fac1d38bc91e2637e431a8d590516047440a828f17f21b84604411d85e63c54253843b0c3a12a408e877f15090a2e14589290e220bcc6038c09101a35dc2e98c0a902b0ba4002881513d91dfe3bf822304522bca424c8491be125064a08dc8931b21044c64695851a14ea221cdeb18e10dee146837a86c7229c24a898a86c3110c1b0869506c62f5a547cfd311e127c61a783c305d227c4542c993000a425a4f8c2e907860cdc04d8977000a07444cc893907422fe4370829b1811255e2a186f509010c261848678929f1c0c4bf439b85ae25da1c8cf1304d90da61c88369129e0e6c1d08956929f27c44a74a7589ee3c12534d0411cce363a04fc09f01c129962da822f1a4d28362c68cec93af213c4f249a983e220c459c4925924a27924d3c5c9219d268e28081b980be06e2496c6851b1d24a62e4824d0c2d24964ea870913d522362918428909f275438389ec8f8324a449285030a1224b23dccc010dba30123c8cb470dba2d0a34ac36117e117462e88b1889af146426b86950d89135e2e385c509ad1d56009808a8e6f16bc3118c268e2b01542f082ab0e6d17462e88c8a8c230adc15f8c8e8323173c0c84605853e3cbc06d45dd965a08a466a45d1845e307a2dfc5bb13ae191225fc177011d12ee15982e2893b2a2c57484cd15bd126e36e8642889f2a7c1168ad6885f1b8c57341c3844e070a03cc329139d00567238ab1002a2a6c2a0853f09862a142178079070a0e04186831706fa2afc3718abb053a0fac4d184cd156901e6217844f150a2ac403c8aad002a2a6c2a0853f0986126c10089a7050e0e0c55d83eb156a0c3418b837d157e1334506449b893610be542849d157601e45568ab1050e005454d830d155e0c5c55f80db002a10bc54d449d950a005454d84c307d62ad41868317155e211455f444f889e2a1224dcab1002a2a6c13186e11575113e00a8a9b061a0c5c1a58aaf157e01e45568ab1002a2a6c1318abb050e1b8c06d842f8986211455a80c100990b7e36f884483ff080406d4147898613d4276842d085e11440264079802a2a6c14b8015153601e46d1801504922a6a03ccabf1c8e005454d824900f2366455c4079950a005454d82491b222ad4266807914d200bc26184f509da17e4201842d1352051c0b1826315760c341ee8aae828f13d427680790bf210b453484c31dbe223203cc0151536092c18b8abf062a2a1403c8b311b22173c1868ab515762ac455786e3108901e600a8297153500567288a8f002a01e412a8119021101e600a8177028e29d401a807915722ab4116803b021a3c343a78db303862a8c1218f86838717847604147806a01e455c801501f22a3c0bb8147155a08b478687590f9e00ec7228ebf03de0ff40838aa2828f005407c825502130f2417b41078b6a088c24d40799c8e2a1403c801504b6041c55b84231db2023a083c079002a130c4278ab504b63adc0fa853d09ea120c0838aad053e042453a847b01de23542668abf0d7e3edc65e8abc8213005401d807904b63b6480441079d6e09d400a84c3109e2ad401c85c103fe1d5c3d2812900f2041c02b85410a6a00ec63581a2820f120c55a853d09ea14d423d829b1576116422083d907fa35ea03cce5d002b042455b8a69020e29d40768051006200541fe80791b4a3c3203cc07914d214fc27b8146802b3adc0848ab714d2041c53a80ed00a201e413a853f09ee005455a84011a62051e1108aa317c61bea00ac079002a2ab412b861d0d7e2afc2df810714ea29a401885c71c5a437455185e5044207f455e4107802a2ab40838079002a2ab46fd80151de62ab2084c015155a3bbc03c8015155a095c17b80151cfa2ab203cca69157239ac55c8a69006208bc78687590f9e16d40848ab700f230ec55e410985be29a4018822f1e1a1d643e785b5002a2ab475b80ed14ea0a6c55d900d021101e655c82df01d229a4018822f1e1a1d5c3938015155a051c75b8541098a130c26484f509f213b42278a7500a201e454781630bba0f240f184bd038602f4056842d15da371c11e85951e11113e55c82df01d229a411781470bba3d1216fca69006208bc78687570e4e005455682df157a113c03b805100a6))) (q (q (ReplayFast.packedGroup 6 0x16ec2f1874f0eae1d643e687a50e4e1c7c4ec8c7319a2191c1fe8077091219924fbc0530b16344c6848c5101e200c442887570f4a1c9c4ec80771a060ff4323458b88ce0ab43ae8db30ea21dcc17180f1189621446834121813a01ac302812119a630e466b8cd918ea17ac2c5827513ee2dec2e2cd9f093233422c5c03119a6026442887570f4a1c9c4ec8cd10c8e0ff42c58b7b00a203b403b4121813a18142e280db1e9227dc2ef806b0c0a3c1412288a7133204840ed81d913261c1c4c24d9f925202642e380470c8e371c2188ee51a96130c09080a50ac127de3a0813703f5171604e82750b8a3e7c2ef8245016e229a35cc245114d177e07880eb170d17162e285df191d171604e860504ea24a40f880b71e8e307c6468c89006216ec33580f10dba3a2c4688c910e0a11042e288dd0d72321c76684e30df10aae689828518a102766cf86810c0a0aac04e8c3919a233646d78b7b18561d747d68ee5008627dc5d24daf8c0a03fc7728f4d186e3f122b0c19f03321522218c1f108623ff204ec681013a36bc5c58d13189e340401885609b5f036c1428fa2813b181404c80ff1dca003c0218daf08b6037c04e841f217a12e26d7c0db0c0a3df46898daf0c4209ba7bec28518a2188c6d7409d896a037c04e855d0396068a155c0530d02181413a82ab18722b0c66c803106e21d3c6d98c2b18462dec1618ccf1eae2f9a155c2751f7a3df47e18b8d18a20aac7c480311b6e0dc27e1c4670eba36cc3a8877310a212ec5b74fbd9a26313c2338031165e0dc27becf7d1f473144333c6230bc6119c15686669efb09d4302803106e21d3c3a88db30eea119c56d8ddf19f23d5c6014ddf877a0aa41704d9f9efa377c06d8d9f1e913df66ef80db048a3d267d18c1e9bbf09d47a48f7d1f3e09d42f58fbd1872335c66c866b0dba377c66d4fbd8bd609d405b88a701d62dbc6ef8f549e9309d47a482451f3d3dd60ce8b5e9e933d241228c1e9e9309d4340860500620dc43a887751e9231d45528f75191d367e6cf86049f5f04546004d9f8132355c72f8be31e9a0c9c6cf4fad822a2f9a7d4cbe7033e0dda7d1cc75050a32327cfcc75183e32346478b7310a23e666db84ba9f1303ac171449b99ae336466d862309353d565c58f550dba2e3a7bec2750c0a228c63a8c1f191a2a9464788510ea21dd47bac7191ec332145e38f5781fe23dc235819f03320dbc14f4f55971a19ac5c54f498c0a3d1e04c858b983a162a797cbf31e5d3d0631a8f31851a396a797c423195a403c04786bb02a5083e3f387e91b661e7c107800107b130466088c3a9e1b091c451410580ae0412784c05b048e32b2732c5b50bc2041c3f387e91b661d4410780011a4d1e9e85787a7136d19fe01985b31cca3d1c61d44218eb21f3c61d441182e6022c20884210cfd32b601d81111959251622089449de73bcc1a8c49506a13c162b48e270c35216e42d88d09df30a842f086010f9e09926d7c46720e636ba25dc0eb0975103635d840c9663173c14c8b30820b04140454ef39f9a2342777c5ed1ab1135635d84d49db336a472888a69b530ee416890a099df1b5437e8ebb08d213c42bb4b39a05228ba4aec8d7208e28ba4a4cdb31b51230e13a80c2917b00ec80442f984ea0be2458c55b1d8d228645e80731141225e44b88b1018e03344614897912e257406589488fc7149c5b2477d8d52428c59c429f853e3e8c3be87e2936b297c76c89b4863f332c6778d19063e32725cbc12b172d3b7e0958c009db318fc522459f8b22167a760c9330c7e247a75eca330c7e289275bc2d313253a8e15a8c9e9cfb300c15c8bd8815710d42518f57015539ae65a8cf5056a322a730c62700a6178c15c820f0ccf41cc333445f8a8e1be21eec03707b9101e3828a5e841b4084203845e829b08340a683229cbb187466a4e5185aa25da723c06f00e223aa4d6c0471359035e2a680d69c6b251c5184daf8bc6432a3fac0370fe9145e49485169b1b16bc639449980661262532c5b31b190cbe27c832e8daf00c453243098dae0c224d9c1011365276601989d88f1f01843c74681808e1a02366c0ad0d992bee1fe8afa997f00d46d7491b8556246a3fac5bd0fe9122e244848a983316d460c49f980d632fa36cc6d913f138b622e82c5162d386e38288de9c330f441e980b48c670cac3194df18a321b126dec70711bd2bc62188af09b7312448474da5948a1c1c5244d7d87722afc529447b88f601f26bdcdb10cb11f7624887dc99db02ec06d4cbd887212da329c4a11c691936329864c99531a347da4c938e0e2362602c93f10912e565ca8bfb099a301262ac6d3212931066b8864b1c8130f65bd8e1b193d30de1d98d48985b04542144c298636205614f8814881f125c3ee43fb881e0fea613c8390c09302e70e8eda98131ecc0714c07826e026a5fccdf50a7e29525edc5230d891d365ed896a894f10cc066874d09d23ae20d5c1ab094e1d125f8c70712652f6e383896e8dcb1c1c50f41658ab63b7436486931ac61b941a98e0a81e705940794bd799be09725e4c21f18952eee1058c929767431452c459d8b3a168c3394b658d522ce64238b0a96433f5c25c4af38a6e150c37446858d0a1ba21cdc5650caa3b1a0e7c2cd073502d6240807c815702ac05a40d9839e0362355c6ab0a012b9e84290de957f) (ReplayFast.packedGroup 6 0x18023d2c24312ed1de621189f71805041e0168195168a0444302803b0556036c56d8c510f4a323c42883fd084610646878d031412041a0cac02d032a04540888af8832b00b430281950e2b036c772803b0aaf2c241428b42832b00b413a80bd032a313c58486230aae2dbc3bc8c4d0b5e2eac60f8c2b12361c543ae87050fda1c5a5d5c05b04862766043817717711de61598f090846307c58b845b096a3cfc12d808e8aaf06540168b09153e18143d28557183d0dc63e88778832b09d4016819513b230dc6068daf171632346868c2b156a30643ae8c011a2a0ff43a8819d214a2eac1b84daf981a365c3328514981b0ab41598b728a2b079443e8035197e303420c8ee7097a14540ce8d669b2f176c2f18c8a986f181413a89d9017a30dc5a1805b0486021c6c4c177180130de04c81f10b7609d461b81e510fa00d46c482b315d62e145af805b08320f3c09a8ee69b1325dc1218cbf95de067457c4c378c461d3c3ac87cd0f9e2e6c1598b890bb630ec1fe8d89096d2e6e4bb86650bb6090c5a049d98d0227645cd8c3717163404639cc2b165e079261bc2ad0bc61a0433281e510fa30365d5819d17f52e6e58c8423178e27de12d81771cf127663408f09167a07943a887750e322f8c59d4195805a18140f8867f032a2d0c4ec8c8d0aaf0ab402b80bd013207c447680e1109a11ac01583311ea2155c1d6855d0e39276602b82750c0a02648288f0901c2343423585b50662155c2ae81a1097a2ec41fe8419006a30ec7af8370832b00b430281f10cfe1e942dd80bd04ea06542ae81a1097a0ff44fb89d9055a25dc1a5871c93b3322c4ec8abb987628267af81e493ef1a042118bab16320dc44dbc5e3055a19920cac60503e219fc3d280bd013206544db89d9055a25dc12e88ed00ae038423583310aad27666438b190832146e28d8ebe936f188c30281f10cfe09d404c81e50e9e1f346e58b1911da061c0c9829e832b188c05e82750d0206540f2874f0f9a372c58c842310a3015c3f5cdef01111e9604c905100c2038423583310aae14e460e87618df217cc10d4557830e07c414f81a30aae0dbc6c981248cff391453546658c4630343a74195967a321c476842300ae0ab475f884d02623ab2016c02d0cca10fc61c8cd719b2188c0ca82751586183a335c0c101b519963328a9f0c0a00b4333c0c10bb1199601680c101b618de1428ad90c1f18142ecc0990b17159c1bb40b587a202d2265c58f1a9209c20cac5bb17362142090c1fd1919027604c837680f716ec639402d8c0a027403d80db005a24a40908cd31872335c66c8cd5080a00c42dd8c3b0fd21fac3cf872713b233440238ee501d22ae403b8f4900a206545bd412192520aac0908c4f189a312c31185af0bb6101461d87e70fd236cc3e6879f08ce27647a48c49008e06545b782b308ba19a20cac1f103f6365c3a08061032a18dc193832906f1048601882851a0e343420285b5024100b6302802d187233647d68cd70b7600c466a8ee5008e33442018121941230ea016c0db0c0a0aac0908c4d005a2dbc2378c49008e2aec772402d989e31342d780ff1dca3c140168043008e2e64624840318761f9c3f48db30f3e119c4db83db1e92314c2658b931b2e1d041a390068243036c30282851a1a04845c5846f1a02011c7d78ee488df100c33f41218b6a0a1407f8ee50086011c5d88d01080632fc61d407b813a181413a860f024201ec6898d091a1e31442dd885101e2101401887570eb23a2c55c87270f9e0ef464780770c0233e402784218bb20ca410d407b84ea162c237807b189e313460f8c4b0b5e101461d8ce30f9e1de438c866480f709d403d8d071a1a10142da84210dad01ee13a85bb0cd621443ac87510f9e1dd438c807b0ccb09d404c80b70cca414203dcc8b00f63222332c66701e233cc0da8bfc8243027413a860f00d61814090820904ba02dc45380eb0cca344c5c68c5115b6300c4288f570ea233e43ba8dde8ccb0ab44bb460f9872335c66c8cd50b7619ac42886dd0eb2336c3e78c3b07fa100c8528cd0824309d404e812108de343c5c68c510dae014407580310eae300c393811500ee0ff420180bd033a12f4681860f1dcd11be2378c4f1716343425d8db70dad11be311846f189a2dbc2ed82b3097630343b9446f8b7621443ac87510f9e1dd425d8b891eaa30ec1fe8403214a2e12090c605013203fc0908c8f15b6018404f80dd08d6300c198c561186e3152090c275013a0cc40908d0d0b6a176c36b87590f9e30ec6f283fd080634548528d00866303fc3028099183e018406e8bb9153e18147ab81cb0392311c158871c824309d430288510ea21dd438c8121154a3d82090c0bd04ea21443a887750e321d643e7874f0f9a19ac2dd80ff0c0a02640f88061013e037423781210cce19941e7802b1d3613243b084151bd61404198821a8ec3429425e81cb0f71199e36d82e71b7a1c1446b90bf11b9199607f860500c2027c22d809901ba01ac333866505aa1612333c0ff00c2027c23783fd085a30ec2768bff1eae33d2332c4bd0696072c74c8a2082433b6410983a9130902763028099013a0484332866715863ea2333c09d0242199406d80530556119c3b087270cce341c62780f1006201dc1fe84010c8e3402332c05304ea27dc6698c3919ae336401888510c46)) (q (ReplayFast.packedGroup 6 0x5740fc8f49043e2a7c30741f9800200b403d815d043a181405c805b007602640f8808701161494295807d0056354409884c9024f053c0938305203905760358275043a181438a810d1772087c0ae8c5b1e91057611682851a1901ee0ae802d0c0a000400181070aae08ac5f18275153e159c5dc819900f5057601682ab0c0a000400181070aae08ac5f1821d0bd609d45c98b6f189e04d45dc8115189612646cf8c48826b09d4772800f20060862016c0db0182036c000821d005a04d4627815d183e098462687fb189207e45b78247053e312a0fcc03b01f2015c4ec415d81b600b409a8c51153e00ec000821d0c0a016c0e18c4b02ba2dbc22e80ef03f204345dc415d80b600ec04c80f9139e021c8288de3215609ca09ac001043a1814116821f026a05745b98c8b191a1fec643824719120a7e0778441016e2342123c111195a108c02e808f1e7e05d40bb84b51fd212020aec605000204d4116803b043a016c0ae8d0f1712113c0e18d0508ba03bc05b81f98116352c46941c380b600ec088841082bb000410e8c5a826b00ec10e809901f2015c043813502ee42da09ac9cf20a20ca4742402d800200b4628822b168900b60008003020e17ac10e88a3005a04d454f8c4f18962c245b7849918920cbc2e38647081a185a09ac21d114608ac5758b3f056603bc22e8be316760ef42c2837105c9041e0838b0904623132083c22d04562d02016c001000608740168107153e313c5848b6f0c4608c407582b3189a1a042f5832f21622f8c6248c470b720ef417287730eea1f343f685850c86116c36e83fb18a61aec6ee41078002000c10e822d04562d045f180e1a006397a016c00100060874302809901fe41444e780611146038410b815d089e11ac2cb8273075e0cc46964003933a08ac10f8b188003181404c802d00022b0c596800304ea162c067c03b0c0a3b94024c10d17cd000e000802d165a036c0018cd30182335c66c86231872033c5bd8e2d18ea012466a87fb048e3344220898a8093335c66c85bb0bb60abc66880490fd2379461d8cdb07fa4292024ccd70b761d443f6887d093600d40248ba4819f00ec2dd80f9084233443fd851519aa0ff46718c3b0dba1fa466d8751009221f401a8ba4800700b40008b2d0076335c66c862318720444067800316f6041c66a813500b631d41628b171cca116c1fe84b6826b16ec76b87eb19a20ff455d41078d023c246688c7318e9033e2dd843f08a219144558cd0800700b40008b2d00ae044401d8cd719b230e42dd8ed719a207943ac87cf10a20ff42118c3b19a9000630280010006041c54f80ce820f000c3028001050a2b64067c2750bb101ee6a48ffe800719ac000c02d0c0a000413a87150aae04345dc828518010006083802d0c0a036c0008c4f161202dc01d8c510c46312c04c800316de03bc22e8e2d11a2234c60f84411a96016c71d8c488007312c0e182b1188e26cc5dc4001820e00b400180cf0002344c6848b8d00f60434601407b81de229c46884411a061fec6878b6d0486323a000c02d020e000c06d80b7019e07e40008d07191a2e2c2f180ef0fe100066068623053e01ec3fd8d970cca21f400080350c6e0b8c3bb87730ebe1f34611866908ba2dca03dc62300f604d4154cc871c5a2e1214fc5bb181a32245c385e300aa19940f2887d19fa00d43fd833283f3033c30281f91a0e2e2c159851a83f300ec04c892903e216ec14f87fb055219fc1598b8903f2176c31187590ea21c7c3e787750e2e30ec2ff870511720b9a33fc1f1013224a401d851b055118de0778f7516cd146e4ee88b50912124c4f08d4b13b50aa602d8d05170e176c159866510fa00d41218bad0262021a14fc8af053e0aa41598b89055e2e12154cb9b116a07940778b84853f341467e8b870bb607941598664819f00ec302809903e203e433f80cf1a26342414f8c8f0842340c3fd8d0f0a2a0ff473282a919f226cc601451581f200ec28d44218882251446883fd092e3afc79f8a44853f34248288a7504861082067c03b0c0a03e404c80cf053e1fec31b85151a1a323473283fd0a3518de15682b1190a26cc5e345158b761fec6cb80f90132199443e8001006a0ccc0e1c8ed03862772199cd0519122eb46bf80490d6a342a14fc29f1a0207943a887750e3233dc4d98c00853f01ec09a8c8719fa0ab447681c394ea145209ac1e5088226dc64440cf92521e941588605013203e482881f100763a6c78680570056354406d80cf0bb604d44d983331ba20684718829e826b00ec742812501122ea41fe8b1c819f33d44d98bfe8007041c0168b3f16862d1409a8aeb056603bc22e82e30eee1dcc6c5872910fa000400180ce826b00b409a80fb15f104d60168107167e2d0c5a281c31632036c49486051e8e2d041578b3d0132414403081f1017a00ac09a8b3b1ea20ef415881c913a904d603081f106660ca46e8821b026a3cb228ac8b5092a2792210c363114e3adc4bb42af87fe25120e1c5bb0bc60ab433281f8820f041c3028099038609d41578a9f0b150abe13a8636838719ac083407b80f61fbc3f98db31b16079443e8c87000206561568c22820f00b40ca8d1318a20aac5a285bb007604440838b8d0ef2343c1578c8f03861d743a88514855f016c76b8d0303ca1d643e787a5055e33e43f583fd0842) (ReplayFast.packedGroup 6 0x7e618a81f917490b460608d9883f316e401b8317061a336c0fc8ccc82f3194c2778f84801300240008179069e000400480b902f2159c16881dd0f8a13c418a845f03450b4616880450182036c4cf82e105b2426a168c34b02f302e416b835302f20b44172c1db1e710b4616882d781820e52168c2e50182036c11b824f02f23cfc5e68d4705a2159c0f683fb1d1a15ec22882d70662174c4638a21123228cc037879087f703042b381cb0332080c7398045046e2f340f682d71eee15dc19c897d0daa0eda0bcc0b902f10b46128861d1a8e0c5c37382d086bb136c6cd43478e12101a182c4f70ac10b4619980e105a22492173c347076d0b5e27784f10bee3bfa132c4db0099073e4638e1b11b905e60f582e101c20b54492413f827e013209cc04d082e35e2004c001001204e40bc8111125203e4086804503da02dc053880f1d1a036c103858f0ba61b9c132834f04de073a132c35d1db614e42a38f9282f300241278000827304e40048001049e07ac022904502f20aac1a7826485573cfc4a1808e84cb01140b98e1f039d05e61328f3f02f21aa429389aa84cb402401690a112ed073e5fa802d02df27ac4f2870313d904e600480011b5602dc00480011b560a442e487fb04a601140f680ad0272073c41e86e70ad23eac702831b0c3a14fc0d18425210205bc02c8086839f094c0f681cf069e24a42e4825303da187430b84251286165c2f382e121823d9c37c838d0a72150c4768ecf09b200b44f089e31296142c4f241cf9252073c76d86a90a7e138c0a9c08b011e149c0a941cf8c3a10947858179a1360b8416e80e0827332b4211801f00ba015c02c808f005a3cfc09c84b5090210e429b853d0a8615140d18e0503aa05e435589d28013000400482e7008a02dc18282071b22163c2e98315027e02dc06d80a7039e07641378ede839f1b9c05b80db039e0d5413283af05ae0aaa1d7c6e70f7228ca132c6e7016e036c08a81db08560dc416b826520d10dc64c28a33123228840398790839f02dc06d80a706ba15740ed857d20aa03fc138802d039e27521aed09b05ae0382199c999130a1c144cb430585ca0d2c182429f853e27b2182c237016e036c1828203062e0d4c18a83e706623af45188d0d0d6a3452198c2cd17fe2be46008bfb0b0e2f1a182c0b701b6076c1a980e1059a274a173c009000202dc37741318c4638b2070c94d145d002607080010262002402f8b41044e2c6202fc231044a322a004c00101c204c410e804503da17246cc80ad05ce0f3c6ce804d1b0e106c261800b09b635e4840861705c23a6c6fa82d30a863ba402f85df0a36002202fc05f01bd0b9e1738b3d062e0c5418682ff8f222d1c577884516690b9e1128c8d190e00cc2dc8317062a0c346488b9d190207e626686dd0ffd04c60229045026200b44bb8045208a04c4016825103f222d2172c3170dcd07e6016834b13aa0b6c0fc80eb16ee2e347308b72853f1c744f283570e0627aa098c29f02620c5c37389990f7209944c981dd130a1c146b1899684cb26643839097130a0f1446641f996462d0c5a28b41163207e415c85af0c4a176c132871f0f9e1c5c38285fe85c3237c46b870311b90abe0788bfc853f07b42e48251062e0c5409f86e707ce0a7c1a790970c3a250c4c942ab8dce1ee45ca8990853f1b9c14f883b13322614382899706aa3b6c47884e31fa50a7e5778791168e2cf42668990848f06d40f1421995ba2b4c2668a888263011404a813083f32c8c5a28b1905420b843bb87730ebe001e3b3800682630804061412788ce0ab46d640e1826200040229045024e00b418b86e701c207e445a802d01d61e444f641f995d608c45c440e180020114098821d062e049c82281ed0bd6172431d831507ce04fc18681f913d20382102c0eb15f10386373821d01c20b741de88d519e20ca4067835d1e7e0814470870911b508163828c9281c31b9c0708329019e0d740b18f3f040a03ac65f8b3d0f222d1c3fa8b34840b232c4648703118907e65c58b8516be2e3c5bf815d8dba2112093c21d008a07b404a80c3062e1e3c3738127026a081419b8d290b2e166c7b3412785ba0ef409388de826b231c16990a0826300040229045046e04c401689768263025403083170f1e1b9c4cc8127077a261405a83ca824f33ec36e8cf681bb39444c240cf8bd61b0c26a40b583920372024c8c7144a28c424a8ea7145d00b62c182a7054a2e32000c605005a00045618666800302d40168049005a04d466980b5019e09d466b8cd90c4630e4000812718ea098466a87fb19a200e422085be824f02d401d8605013204d4494802d1586000410e81f100b6021c045802b1aa214940988126826b02d40168001043a04d463a826119aa32b402b8246826b00b405a8ac3000208740e140b5826a02e4000802d1872057413a81350c0a2cb41108c75045e33545f1821d0bd6228c0fc8449016a2b0c04c8be70ac2132c218415d8cd604d60168cd90c0a30e40008b2d044231d41178cd5043a17ac4518b7b19ae057413a813517ce04542e28cd2826b08742f58be30269057606d80b7005a30e4000822118ea08bc66a821d17c6228c0fc815d17cd07e65bd8cd919a603b422e846311a505760ce8ba517c617ac66b868119a2233403dc61d1bba0ff417f8cda805b0004016827500f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc05680bd07862a1415d833300ae021c74288ec880f00042e88353080d174617880b705ed17160ba81a28b7f221443b870710c5027e030809e8aaf155c15d45bb886a2eda2abc3c70fc113562ab84d48b0b163410b45838aae33fc26ac40516790aee15d84d48aaf0ffc2008b4082bb364418a830d02b9146e6418217003204dc6a1437186e2343228ac10f011d0b065dc8bc704462ffa15dc2bb16e60ad45bb42bb85820aec63644d996122d0c13f8b2289ab2e0c64282b7195d132e7c780951ff6030c0218f5280f701ec6834463842a084c2c6800f040d0bfe09a82c585720cb415e415d858a0bfc23182291a1a34445d7815d19d1118e6468c91173a0574640433386661742227cd491c5e1bf21b8cc4d04fe32d2199c333044608a4584435d97162dbc13f8b76866731345a0822119150b1667f8b3d0452321a15ece7d178d0ae615c82bd191e0ad465c42b9995e33e415c8c84858739cc80186ff09e2372215ec2c3057a31b2157cfeb1e9907e656a856117f904d609a8c8f18da0afc5b94135826a184415c8b8c826b32e41628b7680f732cc13f8c4a809306646a983fa800301ec1a78001026a01ec15781eb0d520ccc0fc8cd708221acc02289ab0a46149c28c835d19a2012405c80c104da023c1038697165a0dc403883308093103c02480b701b62ecc75e841b87ae0cc20fcc33300f6000409a82af03f2335a199c07b000204d415781eb0666335a207cda514490cce2078c9f04a2275c19980b70172036c4da8ebd04be1b940c688550daa0df41c6831308350cce4eb840f193e1aa4561826d0666159c06080db04be113c0c690df0daa073c72980c71379113e50c86e5141d0cce35980490a4626aa024cd9d00910abe3028cd70666360c71380b71bf2202c09b82af13ae073c13680c716f6383c5fa8c7504ba105a157cd83018202dc05e82af190631d420bc41113ae082c04d42af8d66184c7618049897a334466980490882369203dc135000207ac03d8cd7055e113c20b42af99ae01ec20382af193e05bc23183c517cd118e66782b5046e31d2157c25119aa35dc66d83131dea0aba168c221165901ee61c8605080e335c1998d8304ea0d2c77a8df7074e04dc64185ed150a31d4187822104462e945968cd500f61074668400d824600320fcc2d10b9207e222dc0ed16f50cce3028635184d04d60f581348327064c10f82271899064e60f822d191504d600081350172064a0e7c74d12bd064e0e781931c0203041a98394839f03040c9834f04da1fdc4eb41938172064c5e680c1017e360c30281ed039e0d2c0ee81d10f8a0aac74683cb09de13cc18a8e4b115a01a477041cf9c6a073c3fb84b48327030406d82e1059e05ba09ac193066603761a98e9d1c0203746d4813481bb0374453433383260ccc1a783531672213c20882cb08190cce0c98353069e2574427841105a609b2198ca3f0e0e28ea136c8d71b7a231a0c9c1930001080613a826c8327064c198804504020ccc6b980b7040e0ebe2c68f728667064c19882010aba01140f6908b066607744a187c505560f2c74684ed09de13cc37a83ab190612dc23884690a920a94034884d1aa1080684d8201016e036c165816e8663064c302863506620ebc8128332875f15740ee8fdd184d0cce19981cf05ba0b4c4ea43318c0a40940c98201a1360b84169816e8327118c24d834b032608040ed906d016e3a3402680db022208dc1988317075d08060c9834b039e38d425a82010fed064e30290250936118c1a581cf0c0a18d479f855d184e38d409b818d0326026c22d838d096a0b544af8919028a1a8c78187470e7a1e1474f8eaa896b275438289ec88b73aec22d8eee89370d2c070446384a20d2c070855d0c0a026431a85e51ab2309c817818d1a6e116c37b8831063a0674746857b09da3a8222dc6d519de3b5475d444f8b9236fa21dcf6f0fee0b644b944319d36356a207c2911b050fee0cf83fa881b02dc06d43fba0a615821f3cbff044e2f1a173c73310850a961528b7705422dca152c2a508750b5e57582a516450abe1008f80840b0abc57c409d8bbe2cfc0778aea801308145b3400187ce000400482d7013a147c17386a905a226aa173c3e70002002416b82e7013b07ac6a38cd7013a0fec72e409d99ae156420b821d013a33621f3c2d7001200041f3834f1f5610fc66b8cd903da103476d86a9119a26c436986d1071a10c4168831701721aa466d86c50dba148c28c8a5f1466237c52c840f147d10c63598623043a182c66a85af0bb617fc39b87e90fda363432082751c5e327c12f8a190e0e283a1f3c2d7001200040f58cd707ce0b4420bc3fb19a90f9e1a58406813b094c11d8b2d013a31d216bc00100120f9c20b8ea719ae0b5c18b8d6285cf147c85e8e010d5223344d882e6882f335c7d58416884300fc7c34417869e3b6c466838d081a105c18b841b8d52336c36286dd0a4614645248a5f146628fc3ee8a58882f150c0f685c909c638746ce85e919a2105c23c848101fe12f220bc4b319a62c542208a44882326144c987071331103643288890e0e21e21f3c00900020f9c66a8cd703d60fee6bb83fa880f07ac070c0e1068e29743838a62813b2b0c7308c9f052202721f3c0090002172466b81f9862a07e418b83e719a10b5e34082d687f70c5c66d42d799a2) (q (ReplayFast.packedGroup 6 0xae67398edb0a72151c14e8d7a80bf101c02f8c7483233b7406fc0df00c600041278262826b162443240e784a6098a06fc0e7026a037c0c8805f01c21814364856917ad064663a8c9f19b22cb42038e6080bf101c02f413580c604d40c8825108250646000821d1bc2404c2cb83f50176385a09ac06304a20004031901301c24264199816e81cf0d2c073405f80be2c62085c2630001039e000826300c5037e00080630b9e07b414c80df026a042c494819105da081c00780111eee0eb4073810d0c5a10d432d4191858a04d6000806301be04d438e82ed04c5043623c8dff07ee3bfa06fc00100c60a640f6804501be0254061844d08a624a417a90c11001037e0008063008a2cc414c85cf03da386409a82f502de39cc7bb8d71078e13fc27d86ad0d5e01a469986cd1aa23762031c063021a037c0c8835705721842130c0b70cb90646031834b032106d605d81b48323037c08680630002184407080ff01f239cc3648d7104ba064427884ff09f6098480c42b981f602dc0daca9b01b5037e03180df06ae037c76d86d1000218ac76e810d00c618442df81b508a624a4305825d06b600ec75f80c10fca19620dac6a916ca1f8c58585231e7a064206fc0df0696018a06fce73021a000430880e1012a36d43648d7109f606d4324864f08ae3aa417e81b701bd06d60708d7109f61b246da810d0c22025403182b904ba185c01d80c30ad209d437481b501be0bfc2a2819916060ff45ff8c031772310c5f342ff84ba0bbc5b085c485df091c72141b5836e06d472142b980c6096c00080e10d9204343088e7300c6087415c84b908d615846018bc717b2398457c42b99ae21abc81684fb09e21b24130c4291ad60faa102c247040a2f9a086c063021a0bb4177410d80c6000414d82f506ae000414d82f5021a025417f844d08a620041d69035057205ba086c00105360bd409a810d08a609846da816e84c3018c10e8260821b000414d82f500c60874800810d1b6a09861e3826085ff132c80042ef85fe1c72168c8cd1b6a038215ec453021b2c8408685690a86374a130cc03178e2f641308bfc821b196c3168b2081c7231c46e870911ad018e08682d100c60af44bb406385a20434177800112ee0a9415c809500c63b7476d83ad0a86038c76785e988a61df2031c3ad068a3fec0d380e300c63aa47c7860f2135174e54f8ac304ee0052212c52b01bd0b4608682ff12ed09863138e2d16cd04362e98003021a174c001803b032600040b9826105a2054c552821f153d09860c98003202e378480784250bd209847228a7915862b6c23f88b2884b378430e842514a9174e31182ef0792043c2e9462395620002086c10d216e2ee2177c2ef08223b7430242ef85de184404a80010006064c2e1803b0c2e32b449480f90f52402421286230b7e3914015814f14aa302c6f0462383263b74809461780ae1846152871c85a3064c0018ac302a50af615280fb057909866698bc91911064e0c98c7504c23352001c2d1000631d2162c2c50e39183e3288c4085df0004307829b01fa0bba307c1350e3918164c289930e12265a2f3c0fb0bcd17fe51e8a3f0e0628ea2fbc5eb1f050d761ae8feb1dfa201a016c02d1879179e03081b51ff50d0602d83411cf5177e6378107820e30e4596822f19a9177661c8b2d19a234c422dccd10806335204ec09d08b62cb2046c08d1355175e35883028a372e2c13d8b7688b7116c669400980122f9a231c2b5065a33da20fcb87056e32ca02cc0591ac110565f9817314a90a96152890a8827404c84d41538d761b0c0b9841302a5101e2ee8227044a2d02168c00305a230e2199c5c91b7e187415c81350a560eb407142c1866604641604387861e3bd21aec5f10a350abe77e8c6e82bb17246e040659e823fac3bd40018002057403280c10172092417942179262074e49987031255057603280c102ba02e4000823d05e50576000815d1e82019406080db0aae101a0aec0650182101c157800100ca02e406082f303d6101c1ab85e702dd01960008065052e057411a82f1066e118a0aec065000209240328001052e2f846d182f105e61b9c1a7810f02ba426a05acefd12810196000835d047a0d741c385f1000202d408b84b9097a0fc42fb8c83042e019400f81ef00020eac35881d3219a1bec20a841f0a72151c2ef85d6870f00041ae823d0bee17fc1ae40b58bee0d7400080b505da0ba4000835d0bee02d417685fe816b00041ae85f7016a08f4174c5f1178a320c10b83ab0d62019c37d85430c620e1a05ac0b50bee00041e188cc816b00041ae85f70bfe0ba411f80db1f1e07ac1708feb1e9a02d21a0c34118dd17fe00083c3058517de1ae8001047a17421aec407069e0d722f6cef311ad174e5e38af904422ee22abc3c90fc10d760f584070002174c2f682e906ba07ac2e98001022e101c0b785ed05d23e3c2ab8f451ff60eb415c455785d2155c06d45ed82de045c179828d0bce3d1457682ba8ba707ac203800102de17dc17085ed0ba60ba406d835d1f1e02d401d80c3012a155a2e9c2f3051a174a2fbc16f01fa02dc1e182bb1e82113a2f6c1eb080e000417085ed05d2096406d8f8f016a0d767a082ae816b01ec26c80ed06ba1f8404a80b48bdb05bc84d83c9066e39b404d45e787860ae22efc3c91c8517661e481a28ba7) (ReplayFast.packedGroup 6 0xa05ac263020d0236027800104da17a404e407590b6235a031c09d0c1e0af2027c0010006013c031829b05e2023405a40638002013c13180031e46018c01680ab0e3a25dc0b78efd0326177a031c001009e098c00186290be2320c3398c7100ea041c0da860500c62a120dac1b5068610420dac8ad1d05064e1a18e5e817707bc2f585c309c6186203ac5f103de0cbc03a40b59ce60bac77e80b50156085429c85470b1a35ea055c5d71ae1025e02d8527138502362f88c831d2a0bac72482e90946197203acde11c163c1c35d86c31cdd018e1d58c82809f000c11e804e80bf00cc532404f8002013c02f829f1e4600b202fc04f1c32000c0f780011dba1b246b8860f206217cc1a58925043600b400c816c809f013c0dc80030002013c2f8862903de0cfc339821b0036007c0558260809f00047918003048608dc12280010c5217c41a586730d9208740f78353124a04d402786fb1b2a3902027c00303de000431481350d920cd407486f70652373400d804f00ce02ac6ea8ab3000617c400081ef04ea0ae4263853b0a020fac7d085dd0072079416b87571a621c9c1fe807502c614a2001c003012e023403182f700bd018e0318205036a0002046c0bb00be025c00182050822000417882990581017e001820501c21aa404b84110002064c02f8711011a015c15289d68177018c00080bb040b025c001820505ee00040018097040a0a4c708901305821812149c29905e108163648097000600040318629052a384480986050326017c2e7803f040e35ac32a8293009a08147a280572012022c29288fb084d0a5604b80031c22404c302805f052a025c0018e11202618140c980010b9e017c01f8207052608161528924812f025c00181b986a603820dac62920c60304612417b8172098205dc62920c602ec61240978006000404b829b16ae00040018097053605ec08782f482f70004001809705360bd40008063012e3d0408981b5087e11540bd86c9012e06d42b286e90002018c2f282d51d2906d60008063000606e414d8f41102224fc70985cd0b962bcc2b584ef09f6211c49290db036a0e420dcc29b036f045c17a41b5885613545108a3d0e1228ea0bdcb6717fe2f645e38af917f60adc64b40978d92000c00080630c52025c2f286711e4605ec15281b504ba0bf47ed41b581f23d8a0bdc3531249025e20f86c900060004031862908e205ec32a80db1e46174c22b809704ba0a840c38bf4812f05ec2b286c90002195406d80630c52000c2388f230ba6025c22b841f0ce61ba417f8477036a0c14816892501c61fdc63a8c9f056a333c37b81b9036e39bc476852504090c163548e830d7a268a0dac0fb03690bfe00080630c5219cc36485650dd20b566a68693205905ee00080630c52000c3648471083e0f9c791817b04ba0a845fa81870ad202847228ac31096206416a886285431b24001800100c618a40c882a508f105ee00080630c5219cc1f380030d92107c17f847707ea40b449280011e4611d4150817b060a1bea0bdc477012a1bdc0dc82470e2605ec1f58f7a85432f1c5f382a117b10fd604a86c90d523a0c0dc86bf0d86137437442ff80020f9c031862900061b24238825b0006000479182a5124a0bfc45a43e78002018c31480030d9211c420f83e704ba03e41fa819108f32494425892c87cf018c1f3800088e307b47ed85650dd241043498134883f0004031862908a63f6c20f85e50ce2311412e441f8002114c00180630c52107c7a284bd1e460a94492884d0d52428c309884710961e6220fc00100c618a42298fdb02220f9c12e4413962a28ec522848514990d662b481890a910bf62b28bd6857304d469740038002018c001835905723d0414d900108aa0bcc612845306ae05bc1e182551cd60bf421584d50bfd0fde22983c7878e20421c8c41f19110d66000800305d6134415cc003029b0f0c002400380c6000415c814d06960e441fb841308e211541ac8343000639ec01d805d003a3c1c0a9400388e2000c453809d08f210ac04d88f1132626644c481490a9e3caa23cc6290bca382c3398477111911c67db819321350e461a5814d0002018c31486c90caa0e4406d82630ba611342b08a9a87ef02e40a6c00100c618a41a7834b1f6e053432b909b0b9e064a0a6c001069e018c1a58fb7029a40d4724809b0826064c4bb88a7132e264c4c589390a1a21020a6c34f00c60004074834b1f6e042c0c98a8512ee265c84d899313160e341d686f5074e0eac286854d1272260c04d86a310e22ffc35a83f5018a30840d787450e8e0d346b586070e7a1e14478898f099e1a2c755814d17722a6c69843e7816e384a15cc00108a6018c15c8f45069600041a783e707ee104e1a5810a872319541c842b98002114c00080630572101e05b893e85730004031834f07ce11c41a582b907ef064c4bb83f59e460a9215cc00100c611c4338862903da173c3a9865710220a94002884d0dee410418682b887cf179441743c78b963bea199c6a917b50bfe12e8f1701390bf66448cb3056a33ca176cd05167e100c67e42b99cce19e4697429582020f9c5f3405d811e39ec291805d084d06461e883d308f5018e0008063052a0004031809902d9037e00c8f1a814b11ac052406381be000403185cf03220ae2046c03f01190b1614e80951d65))) (q (q (ReplayFast.packedGroup 6 0x9e1a6816b039a0d2c00c802703ba286446b899302b6294a013c34d02d60d2c06080271326263c4c5869105562a3c57d8988804f0d340b581cd0696009c52988d50aba15ec2be8691055601b48588f7f1471009e1a6816b039a0d2c00c867d03aa15742be86910556120c039806d16022be47f8802680e7234446785fb00e60ba20eaca1902b6235a0e6c34b1266249c33e892b112223c40ee855d0afa1a440608483123a247c2fd807105d105ae1a6834b003205ac05b85710f82425c176809b05c205bc744896c82df15c43a3873d0f36085a0b5c34d0696006405b8571212e1c0c176809b042e0b844b78a5902b70e744fd40d98ab60d3c19b834d043a001443883031c1a0f0c76483171da502863708b5c80333c4c4df8018804f1b8457f4019869e00641d483a50696056c0e48e29039a009c7bc830f017a164c2d2807d106e214c40f887b109a0d7c34f80d90416205c0b9806d163d006605b83a70032067c10a4019874e0cdc0ea802706960d3c00c893712ea26544bd88a5028a1a8c1d08f030e8e1e1419082fb1de900660ea818d017a0d3c0b1906706961b5477a8df70dfa00647889027060e0c4427884ff09ee13ec350802b0182154c05087c100d201ac182814502d61ce43c1809b0ee205ba0eac137004e0d2c0ea83871e6907560ea83c911de223c48088e305a6242219ac7871491009e4138026861f072405e8e2909fa13e42798e2b074a419c05689a0804f04dc013830f067e2554060850f074e37e419a83d5042b08541e5433f861e009c1a58215018202dc19f889d127a1e1c4b2433f9bf20e9c287833507aa0f2a187c027061e0d34487430f804e02dc77a83a706963aec350830f067e241c47988950ed223a219fc1d5067e0f2a169c20b07420b4c0638c77139e2df2013c34f004e08561e1818d0daa0dea013c215004e02dc1a5894f0a9e03043818f25117627f424a8fa4804f02dc1a582150a1e3fbc3818341115225e449d802713190d0610a834b1fde1c0c1e286d51dea409c18880c100021b7c1a1820b068231fc169889a8687277c3c388b686830e845dd433f8d2a3cd210ac0b7069a030410a87031219085677a8311074e0d3410a8ebb09e2154c3e0870311ce2414420892084d33c0c69e879a8033009400c8011004209a2182cdf9060a25aa19aca0b13de292c1d08841023a07644704269a0ce09a2197c9cd142a21044fa432d8ae23924002839b071a21643a1814b01350ca600d8754860b25bc381896c85ff15bc6a7868a85fb032c2b942f1891e289a176ca1d0e06287a04bc76d012e437a174c55107bd064e242819282ab12240aa4127844a049a0e1c243038509161118e64819f091406742d780823b5a16ace75068d05462428150858b03fc16242c389920d62160c27508750af6118846e827304e46ce42b9844e2ad215bc239084103e607c88bc856b18d44d442af84522ae2109c0af0d99056e4e7821302b63952150ca49017209b214fcba719c213346734299957e28a210dc18504350a5642f8e1c85270b6c4a84261841631e2106c39d030a031c106836a84370e7c1b542158e06224a106c789035d08162198ff6836b0e4c500419387ae14141f7820c82a30f5c2a8815082d33e0422740f78196122475587390e7e1e0c3da872f00f23d0c15680f682ab032473f872b210d05461f7868e821710cc0a8410189d238da06fc705143902ee0318932803b030c758809509f2356a007c00f003e2712007c9c501be003c00e80570861020e2aa8185010502ae0398168812f3e347ac40798d4639da031c7051261016e2ae81cb1d2e15e2016c3991a81000e19686fa800302ac016800100060a6c5ab4003800600b403180bb00f2016c04b80e080f301e40808340812f03e445e834901f222f40f78e45012d02ee001802d00c601840558c5900b602ec08384108177018c08540ab800600b40318bc51dfa273a046c54d1b7101e603c83ca80c70d4c1a580e100b7000c01680610d92016c771876080b71ac4832404f8b060bb2016c003009e018c016823f01760bda016c0ab00c6013c001808d18e231bc2f885f50176016c4e9802d1ce6307485a8155217102ee0018063011a31c42f882ae816b02b46a8819d1ed102ae0018063011a02ac638405b8006018c02d804f011a31bc1a48e7a811b000c1218063809e00040c98ab1011a06d40c98063000605bc070835d0059023604681b50326013c0018aed058502360da8e190326018c0018001011a0d7476d802d017602d44bb41b58326018c02780030002320c0da8ab11f6e038405a83ab150906d60c980031906013c0da834305ed06d60c980031906018c1a1808c8327000c11e80630936018c1ab808c80c7013c00081b5156200040c981b5000617dc03180b51906392430241b5809e000c0f78001036a0a6c17a82051c3239246b885f30d5a086c6998f8e840b0a6c17a86290be219cc72483f7078e16ec6e641b580023c8c0c9804f000607bc03186290be219cc1a580e30d92002404e847108d206d406d85d30ac106d636482b9098e1582031c0011e46013c00181ef1c3200b403188b4815717c405541938006064c74188ad0155064e0c98191000607bc0008edd0d9215a431485f10d09064e0c9804f000607bc00084531da212e41e785cd07d614ec6e24193848a) (ReplayFast.packedGroup 6 0xe1e40580e084ef00541c3827904ee2a7a1c3cac304fa2a721bdcd73180a05ea1b5c1bf17ce2ed46eb827d17a9066e021819b08ae3ac2038c88b11d601c4488435d86d60d74672436b84f20a1c664435f9a8e196a1aec281194d030e08890b50185001e6d9800686b302642c58f8e837f06fc6008bb9050a2f9a14dc6350529005e00b829a8157005c055415f802e057a05ac0170169043600b810c86af005c7bb4351802e302a1a4c01715e10d1e00b864c868b005c3074343802e29a215ac0170569075e00b81d681a7005c0694341802e410219fc01710ad0cee00b90c6866b005c353418f802e063a197c01709c50cb600b8e70824b005c09240a9802e02a218fc0171bb1055e00b815681a3005c068430f802e1eca183c0171ccd0c1600b8e068607005c72042ed802e3542174c0171aa90a5600b85aa8057005c01541bd870600020c8ca630bf628fa0b5c16b18d209f4664416b85120a0461a41438032396a09ac019037a036a080c0af017e040206acac501aa2a1a080c0171d3634aa07dc017138219642d18629181501d607d80750912123c52240fb949a216c24a8a408183063450e40b38daa41ea02dc0fd022e016a056c0ad01b501f62ae81cb1e9d009e1418aa2804b14e47ad401f8d9e38ba00bc01f002e002c444401f803e1c0c43c84e5002d007e0138880802f009c00b8809003e222200bc0fb00fa35cc00b801f10ce006407d85a10b2619645e690a6802f040400b886b01f6007c03e80b30182128453a401790ca164c00f843f0b42195c2d280270d3e01f400b83d307a2009400c80db1f4e34541378ccb04f2339c2b580c28203007c013882d110103ee00f88791112009c3818880818301f42d283d10b26194c0ad8d5c8053156c817401f804e005c2d080290b5200942cd8593003e03ec440886b01723e6c060881d10be3dc406d810110f23ca4426816b068a031c12f83d516c504067cd885f00fa02e440e8027110212846a38f3f020229d4434882310ca434c415410180fa35cc00b80250032077474684a1018503ee21f80fb00fa21e4439855b205e21a41eb85930b36009c30a88810a0e01f41e78017003e35cc79f881d0112208c249806f169e1ad482487c70f921eb43908101081103ee01385a10b2615c409a80190cb607aa013c02701f621e43838afc81f70d3c4324027804e01f4254819101f63a3a013c02706aa208a013c81d079e01f414a8027206e21a4037834f10ca157442682e91abe072c753882b0906031c1cc8142810f0ffc5a540278a3e0d5403e8017003e021c04484a50c26009a14ac81d052a21e41768495018221aa176c879069e2194176870709cd0bb643c834f10ca306c3ea80e505da22247cd885f01223ca441542ed90f20d3c3838864852b16842c982951c22196214ad0a70ace3b1c853834f01b60a54176886f10ca3b7c1c2837f10c10a568538bcd07a6168426280250ac209bc1aa834f03c6036c86f829485db005c0148025003e21bc7b84295800216a42cd8593052a0e0c44442eb877e0002174c84d1b26006406d82cf10390b4e2298d4485571b540c68f211aea0df214dc5630d0e1e8210ac18713fd07160c381c51c7907560f08fee83a7072c1d98096839b27b44b780c711bd07064fc8b5316362c3a0dfc1bf05060a245f641bf976a0a1c5e041bd9e9a20320b7c511203d036606c85ec82d720ac534415f9cce3daa06cc35101b1056e0d383451811050e82b908c81b328ec2498a44815702f40af402787a20f3c2134019816e009c81a80271c22009c2b48871015a0064763864b04e63bec1a6834b062202ac0a180d90d220aac54789a48287050c01386db04ea0ee4000838b0f261e543864143804e392404d834d004e3bec34e87c1015615a44388e4302fe0d2c7248303000a0f0c0a1815b1272398c4a5415b800a0e341cd814b1d121d1c072873d0faa1adc5218743065a200c1b1414391ba226435188a70e6222d2055c0271df61a341a585691d8e1944438839b1c920d3400c80ab1d2203643488849096e20d441987b2815727cc50c814312b6230405589148287143445f89cb142621044ac40ab8a1e0cba039c1451f7234f40d44027869e009c0e88027039202ac01381c9069a01cc06083a90286282c5258a61126a1e1c47082eb0381050e1a58027030e07241d480190002070436f86e1075a380c0df81bd1ea20cec3688c551c860c2c14d831e80e7009c0e88027039201cc055c9f1038101ce0398027030e03040e48f79069a02f41d68e1f1c4206f40df83cb028613f427f81a3007a0bac37f81291e8a3efc4998a59149202ac2ff4073804e0744013870310ee21e48604027866e02dc04d80271eca01cc4b68019069a01cc498815b030a3a241a587470e7a05ac46c89950f36138439889e682d73a24287909702de23720adc2ed143501ce05b809b004e3d940ad896b0696056c03981490032235c4c98f1d1431056e039834b0182425c381833511bd01ce1a681d2804f02dc013834d00e60d2c00c88bb121a280c4fa897f12a627ec1cf89c680e7009c1a6896d0696006446e8997126228740ad8a56804f02dc04d816b069a009c4b7834b113225a44b5893911ca01b433e81dd0aba15f434884830c3e258417480c112c5009e00c834b069a05ac0e6802711be296450f815b1331)) (q (ReplayFast.packedGroup 6 0x246400288e50396357c03141418032050205dc0bb012f001447280970d9215a408090c90dd6114c53a409782b60014472817f1232025c1d9890307be244c12f81010876327c02d828a8203056c0004097800a23940ad80970396000204bc17f1232056c00288e51042393404b81010136244c69f8ec1071e33da0bfc15b000a23940e8800082b70014472815b02fe24cc1c18385122624641d281c9012d05fe0ad800511ca40d448c837f12260fd486f415b8032246400288e5017624cc1c087051226202c49840bb8032246400288e50d9215a41cd86e9219203dc38484ca800b00140bf891901762fc407b40bb82fe24640ad8891000a076c2ae8d5f017505fe0bf8913000a24cc00c838302b6224419b809b1206086c3c58df3035e03344918d73000105fe0ad889103b200146fc8971042d056e0bf815b066e026a0adc15b01ee05fc00c8005126615740ee8fdd12260834481417f82b603dc00289331232240c0bf8381122604dc04d8f030e921cbc38289311d4e0a4e24187ca82ff240c0638919073235941e08bdd0f2e0614072891320de301a0adc571000a24cc0ad8019042e00046fc8fd082b700140a0cbf1123100163648569000a1a6c3744005800a3844498891902b6198c0a08891099e384449885691c1a393c7d98d7305ca19ec493891d1246408448f41419042056c0f586290606198c00289190d920a4c07b83430ce2240c6b2892311fe050423c891f0866122475c84a7029605fc0c2809b1dee244a0a0c0e906be413c0a04293800a384449887091231056e0028e11126224643648821206207ac6b88e7301360d1427883030db2244c1bf870901ee38541498890800b392404d814b1e26244c0c28005071a240c4108efb03d6172c346815b01ee250c0ee891d1d2221242418663061e3cdc491415b801638444988ff91df61a340f585cb1e2600642b4846f1226240c12f8e490136052c0c28927000a0e340d2882107aa1204448850b1082031c3a18b631246247c241815b086a0432240c1eb1df6172c70889311206392404d8f131226006405c840918ae35c431684fb090206bc3a387851a720d2c4784481818a03342408922899f1c2407b44cb8d2624c213aca2505fe288208ec27502390e4613a839086f709d41bd419b84ea066a1afc27506bd131613a877e818709d4061435984ea0d6200fc275003d06de13a81b6803b09d400e44c184ea16b2155c2750b3d03ee13a80fa81b709d415540ab8156036a0e9c27503a5006600c80da894709d4765409784ea025a0b4c27502d1126e13a89c0816b02d406d444f84ea113a249c2751f1d121613a8f1887370e6c06d447b84ea162a23ccf4b01b50d1e1a380da88ef09d46bd447598f6036a1a2c34501b505b613a816c88e309d4377446f84ea186a225c275141910ee13a8f4c872b09d41ca443184ea26e2210c2751bb5107e13a8c24881309d440843f784ea112a1fac27521090fbe13a8e2e83f709d40fd43e784ea18e21efc27520e90f4e13a880487a309d474943cf84ea3b921e3c2751ffd02a605480da877309d46d543ad84ea33721d5c2751b310e7e13a8f8a873b09d478a437784ea1d021b3c2751b050c4613a8d9085eb09d46c242f384ea355a16ac64b01b50a7614e80da85230a4406d4297852e036a05ec0bd01b50a3e14780da851b0a3406d420784ea081a163c27505e509ae13a826a851709d417a427184ea197a137c27504e109a613a826e84cf194406d41bd84ea19620d5c27506ed057e0af80da816f0f5c5fd8483034604a405b81170516036c1438be881a7034c28b411d9f2214b207bc11d013606ac52f80f70032036c09b81bc823b09a40d58a5f01ee006406d811d12d6099c0dec1bd1431099e0e48019074a099c1e5411d823a279413488d70356297c07b801901b6083450c819f00320e9c775411d93ca0e8413488d70356297c07b801901b6083408e8a1884d303dc00c81ab14be036c0008383143209a44b589e507420b1c1888ef4858f03dc000801901b606ac52f8383143202e432e89b50dbe0e9c68c4269800203dc0ec81ab14be006406d88770706286405883a501a106ae07b834b01ee006406d8f131432279412f8e49013606ac0f58efb0b9620446b884f10ad2186c00a8005132637241e187c2835703dc1a680f7206a25ac0d58a19125603dc0058a5306960cdc4c9809b073a27ec1e741ab9e2603de1638a5d0756036c13481ab12d602dc46b80010d9228bc43b81c5017a24ac1dd82d503d6363c7a58d6b068a026c328864b20fa1a345228a53061e1a8c0a4834113ca130452684b909d6179407b8f0f14750b1e708826883570ee41d6800104d21b241d580db145e21dc175839f03d63d2c50c8651068a29140c286631ad61a34529830f13ca293406681ab06ce0b1a1dccefb04d10eb6517839913c909a6134892b06aa0382134ca5f145e0eb41dc809b0756036c4f283c712d6038426d8a530a120d4c4c98269016e235a1e7c0b911ad0f1e1c38a188773297c517813714320eb61c08000875728bc1d58a5f070a00021d5c3ab04ea28bc1cf8ae712d50eae5178a1906fe00021d4c3930e9637f21cfc0010776388c71386cf0d26297409b809b13ca1a8c0a5839f11ae3c0c3a3878506420bec5f7439f816e02e41c8ce231c4e172c4088e730a59) (ReplayFast.packedGroup 6 0x1b5436981470a3e14e46af86d30daa151c29f8109025a358c70680b30dea0f1410d816502ed086e1e28b650b8611dc704821b14aa06cc1db42199db63704705815d0b1e11e20bbc479076e17243194165836611e452a85c906a1051e4668e0b02ba11e2084cd6304ae051c29c81091abd051e5768e588273228472383e0825b1a446b180b3065e184c30681d7078a0bdc30483510a3e38346a38b650d52030c40a8139008a02040a990370091030e04c82b481673804431851f21aa04b46a381f103da2d940598f3f217e2054164800510522214061885c825b07c40f6851f02ca04b440a82d316c904b628f8e011c2a039e1a982f681870e040da402b80ae00aa00ac10f05f1000e26180811b3609240228263052e368c1038315061a163c0618201002a0fbc29a8541062a068c29f84f70006020429a82490a820a5c18a81a3022612fc02282070b1e0c340618201002a2f8413184c31b36039c56f8a8b159e2b9453e8a6f024600da073c29704920114103858f061a030c1008015062a368c5f084c30102366c140821915ba2b345448ad714f2048c56983dd006e058c28a8a6a806f0f3401b805f0bfa1e72061c5410a7e3cc41be40818102030c188824f04a2051a06ad05b1465030e26180810cd60132040c315010102a611d83aa81030c5c04080d5018602a408a8a988187020406a8325002a2b2c56e8279053a2ba40ff8ae1079a2a3401b8045018629c4186801515ba150429f84c906fa2b441b2812301ce29fc1958aab044a260a073c1e9012621d4028871a8187020406a8ae1064a00545658add04f20a7457485b9151a00dc1fe81ed1c8a29fc43a876b0e660f6c1ec844115c6108c07382b702ee1342040c0450102150427a853509da2f8414b842d084e092c0618177034503561fe82ab01aa2a1c5628843006e1e8c39a8a87025a048c1868ac085570c9400a804503da14fc29a82ab15a609e414e81ff0dda2b7c2db86e31a761fbc3b3887514f61324722832b14da0d1c55342ab85ba086415580a9022a2a4a054c1ed099213d42768429084e0ee405442ab89862354192808105560f5416d82cf00262742155c4c3003207fc15542dd8b7a0c9400a804503da14fc29a8279053a07fc16e86ed093a13343718625067e0dac7228a7310ea1dbc38f864286d7132453388df01d629cc1958a83068f08944cc433f899213d427680a9085204542684325810207b42a084c909ea14d4276908b03460cfc61642dd83fe0b72054c07f01510b7600c84c30556103446a42ab931e0b7451540e795c22ba42dc8ae914fe18942a0853510ea1dbc38f8643070a0c941138674810319ac23880e708a6011418a866b095a07b426484f509da10b415583d50132020401542ab8a8214d412585d905f102060408f6c81cf14f427a853509da116421480e7084d09c600c834b040d009e588827d1651004e009814d09bd004e00c8013157a06741e58f2304e200041d3802706d509c6009819d157a3c8c00c83710315004e7918abd0032138c0ec8013078a067c13884e505560cdc805834689cb388c37486cb066e0d1a138c4e30332067c00c82771b62172c438827089c700641a58263155913866d8801504f22b1a26fcd3f00310b3616688c689bb104c03d44d596b62d041408b2889a32a5454084cd1531133e24180751a9603621b1c36301ed132e5ef8bfd04fa2ef2034c4ef09e601a203dc07b09960a041448c328997331c13e8c64889f2c141408b1287df0864140849c84d70774135801907860d2c1638117073b15fc2be84f11e650dee3f0801886e300640f0837084d700640ee826b06e307541bd813484d707742ae80190316006421d818d08c10496092807c832f172c7064169889e05a437d839d09ee065a010c3e706de00820b5c16b06e1028e2ad8d6d137500861f383ef014609aa009c0210026230a253cea3199d119617681a288c3068c02183ce855f10cc2438399019a0abc0d6846509d21182247c4931cf50c262d38308832306444cc4481950a181223cc8391029018e019806282df05240b7432b83de0caa14dc1f105350b1602282c4887b0b945244049833e0122217c1111e5d10561138ef8816b02f405a435784b610520a9c25b02a50436086835687eb16540f685a304e22032079c06f01e50f7e55b8b0687ab00541ea827905022b221eacac304f62b621e0c3ff080a2c9413e8b0c874b0a0c54e828595420a1c54f4283850a0a0c1448ac8850b2b641428ac2871f38cc00a8ad904fe2a7a17ac2f50ac10e165548aab0dc62a92192c53f0a7a0c942178ad681431e4436f80a08653352c194851686130c14184413d97d62fb42208be8826704f4099802a86bf0e141c7835f160d0e3e142828716110e165998b1305062d0a1afc28916590d1e185831c86570254030802a80a7014c3ad846684eb09d4515432595ca152214dc5e505350bc6234843c855f03943ea87490f762dac26f8e8084370c941958dc317f20d1a10bc1770236078a106c523096507260e881c90de5074607b8495118d072607b81c90a5628920e4c2f1118d040e08181e2835f294424788de82ff03dc7f18a24828325b4384896a82031a942f08322817716bc2f082290c01025e2e781bc80c716cc20182ae800b025c002855d01ee02ec0a04005820202ec49980970032)))) (q (q (q (ReplayFast.packedGroup 6 0x25242334085804a000203fc6d502d101d613b8561155901a616a864900ce004c145862f00ea0b54324818b00cf18bc16a80750022045c55685a300fe0624196801101fe04440c6818700ea192400986290c56098c042806900ce084421c83b720d612ca034c6490ad201a406983f90145034e31486490ad210e4051c57b09650216258829c80ff15a46d8801100fe03fc08b856900ea068c32482d50c5218bc27a82770872020418d8e0d096501fe2b480750346010c315862d1ada004432482d50c52128c2bd8b2080eb0044324801305aa18bc2b48115033236c403a81b704ed01d627a8629058a020465e40118c5a18ac008801d8ad215f40cc80a2802318b431480d31dd2192400982d50c5e18ac2b48eaf07d600440cc81391ada13d40408277084e10a4089825905f1004632482d50c56168c2b48075010a0cec0c38493003a004418f407581a63abc1f5862b0c5a192400982c30c523ba416a862f0b46163c24280750162029c196899b00fe22348088fde80eb01d417c87ae810b18b431480d31dd2192416a862f0c56168c2b48085092601d454b84cb008a0bb2042c0d31d5e0fac315862d0c92004c16186290b4602c40538085133610a42768f9d0539034e324862d0c5218ac2d182c301a607e42d1862b0c52192400982850ad20b5431682c301a60a1c0c3818d053b1efc16842878c5e36c400184e0850b19242d186290c5618b416a862f0586034c73985610995034e06980b101b1034e20980d301b109c608a81be841f146c5bd41d78bc2083c30041c184e2070437380e10d52075a0e0c6e70002070410c86df050a0854519428583821b9c07086a90df2000402e89d70762026c1428c8308221f0c165820b050231f2142c6e7037107060e0828a84e3000437380e100ba16fc29c853f0a86151c0ab86f50daa0f1c10a835304e20be405c8113022e03f40d1847d062a1372138c2190dbe28ca10ac00106fe025a0ebc3670df107060e081130ba209243f041c18dce02e42078001102a086436f8a07022a06747fa804d146635f41df829f050209c42208ca2837b11ec1e741af892a03da015c03b012a00aa02ec05d01c104b61108c94815702ac336411988a2011c1e740d1a1b22c3a050c1c102322f2a02ec34f00ba03440598e8314662154507800100db0e0c206405d9cb202cc74185bf03ae055c0688a3300ba09b4096835300021044742815b00da023c0504157865e0cca096ca3300021b8436f8c1706aa078a068ce83016603dc2df81d7037a2afc42a80970e0e03444b78001025a0dfc1a98411081a09b44fd835517e1034674180b310aa025c2df800106fe02f40ab81c701a1055e0598e831cb216fc0eb885500020d4c20880f7012e0dfc05e8e8517e21c1c0de8abf0a96150c29f86a904da01b419e809b029238947958483035e0cc40ab90e283af1a644668e590da202cc74185bf0cf603dc42a8abf0d2e0c3c00081d7141e28cc51383830dc219ac61f840e83af00044eb80f70a06025c383837f14a208540eb896f0cd60abc207421581ee294424381af19da103a0ebc9d70a9614e42698129042a09b406a82fc837b396429c86a909ae075c6f8405d816601740008e83003203dc1aa8353067a056c208809b003219ac0bd840f0f0e09b204bc6e51431017672c88cd0c623a0c0598097069e34fc33588551bae114c46686290d5206f420f88470172149c1a9826d00020be41ca805d08220f7c036815a810f021c5a484051a2d021e2008086850707c41fa4279874a11ea139c01903f60e8c1bb4271994a0a04669421b850e0a045cf421984360862135cba304f22e9a10cccbb0432339a10dccbb050e09e46654219850232aa100c5850909078612a82f8839b0b240e641df83320de417a41cd839a205404c81d585e60f9c2b041cd85060a1208ec5990669003e1728d470aba01f40e58a75217a003c33580af08a613b408e84c50dce0c6c09a41a1871a1c041b4419183da07c440a41778c520c0a0b2c6b301c5051e02284a28273067c6d8845707f504d626c844f051209f4595412d8776000202ec48f08aa0172084c3190d8901c62b48e27098901966868c971a01009600c834b004a019408b82c680cb00941e483c3073900960328315004a07b406e804500e2163c08481e10032075409641098032124c2ae81dd08c9019613580258212009403880dd00320f2403287e08213009403880dd03ba25c409a4071808a09c2012c025095e156406e88b1003202cc09c83c3079201942bd8fdd069613b427884f317a21f840ef8d470696023c00c831702120c341b080708273163c2ac80dd003207747ee812d8402281a012c55901ba00646a2857d09da13c41e483c51bee1bec2a380250baa0f1c40a41098142064426a40e78dc2298a06ec01303ba114c74640b39c0202cc74e80e6816715740a381090166147c2bb80dd0272059409688150d121a5c187847910aa2abc224836e82cb051c09c881501321aa44d88edb0da609ca09cc317021101c609c807081bb042418b853f1cb239cc28f8577028e22c474e8815025a026413983b31c96037453b8ac315921b840e641478212147c169869316c9042674e8353021104b631a862910290426084812d1ac6051c72c8edb0432382c0ae881506da0c740d0819d1abd051e084812d1ac6) (ReplayFast.packedGroup 6 0x545a1803919ae00fc0758b8b001a062c0a38041087e34040b085b30806304202ac053002a2d0c01c8cd7007e03ac5c5800703160ab402a8147008210fc128806480ab00545a18007052232dc0068e6080a700545a18053191a00340038f6d1cc232da029c007002a2d0c01c8cd7007e01140758b8b065605644e7403f802a2d0c01c8cd7000e00fc1288237191a0ab42338db30ee6018a01fc00d0316229a00ac211002900ae00c803f03da00ac0a380530a56427a029c34d1d7d00560038053031600fc02a80151d7d015601c8007011e094c6868061191a014c66b8055196e0a9c313800d03160ff420c808a811f0184646805300ae00e466b8055196e0a9c3138007007e00340c58105195a0ff420c8d0d011734042d981d7082a10fc0a34061800e07b4029802b007e062c56c8239056e3f64292806080a700e402a8ad903862e2c66b8cb7054e189c00680070316178c3c0824f00a501560038055052101860a7844280ab001c127803903160e5466b40538582227a01cc007049200e201ec2f9052d0036006821d0073001c0c582970063084417c400d80622e2c10e80070316335c01c8b4300a203ac0b4881b05220c5465b830d176207a40498dbb19d600bc0064039800e011466b8031171608740f68663031600e415b808f191a089c68684231a0e0ca44594039800e087418b8d150316058c0ba8bb100720a448458311087e04bc680403982fa08740c58007008a05cc66b8ad9196e00e468682270886323201cc175176205f410e818b000e01140b983171a2a00c45c58ad90b920eac1ab81531b761074151876b1a020ff41734031800e00c401c8b42801b00343b54039843a062c01c8cd701460a5a01cc045043a08c41128d0d191a01846508159065500c610e8007031600fc80480159e7e0002003cc4f002a00c400380391686015c10e8ad9195a343411181c2807308bc11582210071001e02a8c8d000e205400a818b15b2014c5fa8ffb16860d6401e405380aa32346008015000e025440a819100622b640d8819f035619ac01e80a51686015c0294055980200540038095102a0644018818b15b20184516809f036211ac029c56105e631541b980b4807b001c66b8031189e119c5978054800f00f45a18031189e014c00c8055051a1d3c65b8007191a021611e818b05ed014e0c58085051501062288047094500f604280358316095417b4031802a313c0c58d0700622d0c02b80d301f2021401e825500a607845d88d0d006a16d42ed8e3f0eb21f3c30083fd07fe022c0208d0081f300540188b4301f2044400a80311686335c40a8119189e343401d809503162b641568d891d7e0ff40de82448233096c07ccd8901f1034e62780d319ae08b410f8d0d1e1a3232069c21d189e00f40298d0d044632340f789cf064e063a029c18b00ae2fcc01d8c6b03f100e666b8d0d166e3232018cc4f00a600c46838d0d0b6a2bd2018c0530072335c00a8c4f166e3234018828d196d00c61108031000e1d3c0fb40538072335c029818b04ae028e04282f880a7313c0188d071ad2343201cc06b1a0e0054627866303160b24078822b102a00e40298d0d114e326412e809f07ce3ba2029c039002a0b2404a881503162b640298c8d1c1e07ec1bb83e705e615846f44053989e08ac68380f10062014c1fe84011a02171c023813907d100e6627822b1a0e03c400a80a31a0e03c401082b119ee179c6004021831622d200acc4f1716005466b8815056600e45a1822b01a6341c22e802109761ddc3b98d8b0f9a16045df40219a0e2e2c04c8021191a38b431082688043335c6838b8b08ba03ac331818b15b2234c23f847d20fe0fe429b85430a8a118401081df07ee0c9c6808603057a3432069cb8b002a335c01c8b43189e08ac01888150316034c08c8d010b82048400a8cd7171600e45a1818b102a046468082bd1a1a03ac627822b0d71034e66b822b1f32015636b81e51a1a1a0468040398076005466b8b8b0cc6062c01c8d0701de11744698d4b08fe41fc06c83f90a42022201cc039048600e410e8015102a335c5c58c4f0316323402a81950eba1d440698cd703ca340434084510832429468682b91a2900e600a8cd71716313c0c58039191a015410f81950eba1d440e681e51a0210644d6808e839b313c00a8cd7191a087c5c588150316034e08c856d1a0100e601d801519ae313c0c58f091fb234341fe84190b6a08b461d8d010fd200e46008751039a349a00acb8b189e2b6412c8b43002a0a3465b8dbb0ed61d7c0fe8d0701a60a140e1c1c31919034e10e823f01a50a1656c8c2b044610bc68641fd84b22d0c00a8b8b08ba0a3465b8dbb0ede1f4415f86270cc6062c33485e3191a19ac4d78f3f099d005612c8b43010a2e2c00a81fd043a08fc6838c8d1c5a18843138f31196d07f612c8b431716313c0c583ad002a343410e823f0b6a3234142849305ae07f2142c21d17163234627845103fb340401c81fc84b308445c58c4f03160bdc018821d04ae08f46868c8d0b6a07f2108c00103ba30020fcc57f0001034e6158c8c80c7335c686822705c6018c680845101a60c420c5cc010313076c0004169846208ac68683ab189d04e66bc80008223090c64640d39a1a08742f0806303ce34043b18d9d0f9e0ff418b86010b623452051cc8d055a)) (q (ReplayFast.packedGroup 6 0x12c02b86a9081e000403080651616173c2e1869706a60cf4208806d00c61b7c6338d23044608bc64d8c6f16b101b662e8d1b044608bc64a8c6f1699018600980e10a46149c20780010dc2005c0308353067a104404d80f7011a0cc2032c01301c2148c28c804b00ae103c0008d1d00c61b7c3608d2480c7004c07085190a46288c20d8d7c8097013477683e300960f9418e8591067a4342030cbf1125d016600980e10a4612cc35489b10ce219bc02e83b3026e428c2df8309060a0c3c1a984111906016483185cf0036085c08f87f880b3004c01f40578026038429184b321460156279805d1026014e19e83b6807f0704206403d8026038402e8edb007a13bc10680ff12ad00f600980e11db6151c29c8b65014e103408b811503820bcc61481a2804b004c070805d0b7e12e425e8025007a3b6a012c01301c20d54012403d80260fc429c854702ae255c1aa82ee804b004c07086a900ba16fc3378671060a1b14306801b052a078c0d984c708d9005e00980e10d52103c02e8017004a1bd401f8053141e04dc1d989d70136257c0a5803c80a7004c000806d146500fe0098025002e05fc513800114661b8407086a900ba09b425c89d5075e032c5858b9111ee304a012c013002e05fc51380011466103c07b854d01c21aa402e838d1362283c1c184db05321034136850b007d005e0098a3301c21aa400080171362283c1c1840d00260004070801709b60a6476d85470a8614e451986df00ba07247eb8355002603dc1238eb50345005e009840f01ee1534070805d0dea2754012826d03a2005c50784db0532140c06b803f92be0d541da800501363bc41a98410804b004c070833d002619c4337805d0dea000451986e10dbe03dc20780e10b7e009400b849114423a942918c83082e2d941828c9c804b004c338866f00ba28cc07085bf076e0c140e38024802f004c0008a330dc2103c07b854d00ba0e341d9895f002e001474387d50fae03943d88e690a62111200bc01301c23b6c09b805d0766005c2938b6506b6004c0008a330dc2320c20b8bce802f004c09b809b13aa19c44af80f701c216fc01f826d03c6245c0c68527145604ec00b403f802604dc338866f000228cc37086df01c216fc1828fb5061e0d4c6418985082e326c64e811f0236418c2e787f8807b004c513817f1e3d006e01e801301c2006c2e180fb0d8619ac5b2403d80260704012801b0026038419e809b06a6104402e89d717c6082c20685d101aa2f0a012c01301c2006c00086df15320d4c19e84110136033c5e9820b13ad006e00980e10d520ccc6f886c50a4e0d4c19e809b0026104400080f7000a2afc2a5814900360cc4383808d1e560a8200dc0130a9628cc51086df02de423c60a873b07fe1f6a00cc9eb12da03345274013804a006c0098019074e0d9c6a44013802600f400c85571029004e06e80132106006a01ec03d00a6006c805801900a6006c01e803f033e01fa029c1dd007f0d2c00c84850b1e050c01f83c3061a0dd4012801a807f00641a58263140d00f601283a7003700f455e8019007e014c00d83c51559006e01e803f00a60d3402a8337069e0d2c00c80130172113413b803b0ace0f2c0cc819d0ac20c7433b830b003610c424d84811cf634d202ac019002609dc01d85670b962ab40cc847680a700641e9803c807f0d2c00c803d002602e4163403d807e0f2401e801900a60d2c1868317062a0c44000812b172e303c60b82df17ed014e01e837a808301040038ba104f62e92020c21b04d500fe01f81d90032281c01f81d9069600641cf81be807f0d3c1a581eb01ee006401e8815062e205410c8001212e0b8418a83ab06221b7c1ae82d90a661ad4073829f14b500f621d8018807700f4335803b102a09dc3648456807b19ac0cc8aad0077053401840399a0a331413e8c62806302e4018866b089a1b241458074806b00c4229844d002900c62b28ec6801f00146a38a27144201bc246800e805700ac661827d18c100ae144828118610076229844d0039003e007895e802b1b2400e400d894e31d2003c00d0002001c0c58025118d003600a8705001a001c0c588dc802b00042ae800703163b1c46f400d81660002003c001000e344c56c855d001a335c0158b8b1802066400a857501d62d0c01d8f3f031600c4234902f0a92022437880588063003466b802b171630040e580150422001c689818b15b2225c16d83bd0cd602b467b82f10dea1582015c02b03963002015c015000e344c0c58e4a802b003466b8d0701de03c45c58b43180200040e58bf4801b08440c58dfb006a2d0c0c58015189e30040038d131e8232dc0068c8d1a1a0a2c11486d70e9e36cc3fe81e708c62e2a010cf3f00090056124803c801b084404240078316001c006802b0042005411a8030804300ac00680070316008411a80a2804300ac006818b19ae008415982a705620b345c58cb704e633da015cc8d0072335c00a82ad0041005666b800d002a341c0038663031603bc07882db008a2e2c5a18c01012a051c02b802b039214840e584251d7d003600a8d07001a001c14b829119ae32dc01f8b8b01de2dc201fc007002a341c022800d031600fc5a181ff201219ac2908362807f001c14b8cd7052232dc15380151a0e03c40104015800e014c0ff800700a60154646823b1a1a) (ReplayFast.packedGroup 6 0x22c031408d8d921be473980730db20c0a045cf3f000a23e444c8145116a1b242ae86f7011614748178d471376234c46884831e3d022e45a88f911323cfc00288dd002a022c45f805720e20ce4453408b802a198c79f800511f222640a28e0d1162172c289813701361a8c046808b11a502362979088811732a41874089916238342e58e3902ee36d2009c10f1029003e009800e810b004c0d0407f8026246203cc01302c901de00981b680eb004c25a407380261efa036c01310c50196009828a80c7004c46340618026289a02ec0131465016e00989d480b3004c4af404b802628aa01fc4c30102366a01ac013144900560298a3d009600544b0801711f200fa00ac017002a28fc02580b31add00560098015142206140258393034a1b242b4801701663cfc70688b1147a001433d89811bda2da40a2809100d61d1c3e98785006a026c35180791f620c841048101045226245eb82c907520dfc1b28b1d03fe0a3c1db8c2e806b0054508804b002e3cfc0028393030a02cc51e88b10d9240c401a88cf00e60ce44c4403585ca35cc2034015802e016c01a8a37016628f402580590e0a28fc00a839080b7012c0598a3d207a00fe3828a3e806b012c02c81d312c202cc51e88cf007e28d43828035147d00fe025803f02a9016600b805b00b20634025855d081a258446780b3028a276c51e839900aa1c143a38137147e1e1404d86a306420bec0568f2680b7008400b40598766419c0928016805f00bc00b80b900b610348648282805f005c017807c80ab0e6478040538166005a00ac4a1086a0052025c013144100fe1c98397180e2842018c1491c6d00be3ef80a7026500965d28fc102460c4c666401b902a2cb402880c500ee00240ce83171f81005e00980170036038401280310d92159466f40258026006c07080170d923c8c72b401b802600bc00d80250d2e170c0e040258026006c01780250d5216fc00b800101f60704344804b042a00fc1c180488097159c0c686d5136237d414d834905d20c4c1c740498026283a01fc013004a28ca00dc0130036005c0128355005e000405c81e3070e08545198383141d006e0098025005e006c34b80fb002e159c354805d015e02e401f804b00921b4c21b81871eba35b4084404b802609bc1458a068037009400d40498026014a01fc013004a005c05c826d0ace00bc35489d70daa26c479a82cf06ce0a2c5028a91033500be3358016804b005c23a80171f5623d41a9864f0aca02fc103846f0075005e07b8013007e00bc00b80010e1201540258025148e21fc6f38569009207ac2a6809b0dd210341a2862904ce038c24a800b0d1a02f41a081c5061e20fc2f28005097210ac0a48fe680ab1b2400b404b80963e5c00b404b807e005c0a085690dd2004c01f870910fe005c0f5800100920d142e58a470d1a0c3c49282af149d01261c8837f143900fe00b85690d9207ac37485cb007e01a462b403f8026005c2b486c90dd207ac2e580f7004a218c16a83030db600041c587930f2a0d14492868d061e00fc385817f144e257c2868986807f004c00b85690d921ba4346800b10c607ac2e5802f030e0cec01f84090c520c3c0af80bd09720fcc2f2883f084e13b44e4403f9ce61be46d88302805f004c00b86c90ad21ba433d80f7007e00bc13a403f8016005a01ec013146100be00b8e1101ee1c2400b86c9148e28f42b486e90cf60bfc6b58a56804b384400bc0170026038401f802f00361a5c2078025035e09b42418b6505d6136c058803d1b8e104c09e86bf021e10aa017c013081e00940d7826d007e0384354805d0b7e071c00b80f7090e12443838a51066200f475286c502ae183419e8edb061e0edc337811c804b004c07083550026005c175803f01c2017401783b3076a085404d89d7004a00f420684b90096104447e82f704c10096009803f01c21aa4362801b0092071c012403d8026038434b8689007e16fc02a830f007a0092017c013081e00fc0708b65002e03dc00980e10d5201741c685bf00021534383815b110e220c0e7850f1d0e05143ea87d90abe039439e81ad0352373c0b380510302060c04b802f13ae26c438782af0f1a2944337867107120c140e0405780260eda024c01301c203dc02484db157d0126009801701ee038435f801b18361f540728057033e012202bc01301ee1c1c070818d030e025c0e78dfd06aa0cf482e40498026038435f801b01ee306c3ec8765002e0bac01f8b650382017402b86f51bea012c208840f009201842e3805880c3004c07086bf01ee306c3ec87ab0a0607042fc805d115a1044030833107ae102c0968c5c80c31afc37a8df50c1a016600986f50d52103406182f7102901262fc81f504ca0574119808100d6152402484730851015e00980e10d5226c40258411081e03dc00b854d042a0d5419e800501361034778826c8097004c0dc403f80260384354805d00960ecc4d88057075e2c2c00980e109de13b435486c1003600fc08140578026018402e804b026e038435489b10cde16fc338830506120d4c6418411052a0ecc27784ed0d86006c081805700b2173c050886c80c3004c070852301b205ec02bc01301c2012c2df86a9136219bc3388305007d015634b8689061e3b6c2a1810c8097004c07085230096104c02a80d88097004c07085230a32))) (q (q (ReplayFast.packedGroup 6 0x3e00b86c900163cfc00280130ab60004818840d0cc6014c00d8091001e1d1c2ce873d0021006e05980010736284c50e89cb018e00b402a806f0e9200543dd851d005226ec50b84831e85003e00b8001081a014c364903103d6099c059800b1e7e00142ad801902be0c3c00d89bb0a3a003c869801480371b2481885ef1bea002c00b8f3f000a0004206801903d6099c059839b096e14746b5800f1bda01ac1f5842c80331a347064011a05e0042009cd81002d004657b8014801f000445882d50ab60e6c364800b10fe291c00683031e7e0c3c002840d149e00640a2820500a5002e00b800b12d220a42b4800d0cc6000445882d504ce18f41cd8963016625b470686c900b2252c20680530d1a0d0c1878df50bde259c0658151086612247a180150f6e1ef428e87b10c0e1cb45ba8ec51f75003600083451d8d001e255801480073cfc00b4001800e000402180030dd6007c40a4003802e001c021800308de00ec0cb80248007005c02186cf0dd2172c00140098a7a00fc22c400783d6098c00b820300861b243758003803a0092000c001013201c47918001800601dc032810f0172001c034842100ce00442e78000800f019405c810f00ee000c03d8007001a0022000c001007210ac00a8b2704fa0342006c047002a367400680008013331469082811a09001e5f0807a8007019400380030c5e044c01182688007000c0038045002a00242e185cd021e000400780130802317c13e8cc08027009c000400f87820002004c00f000d000e003804d0b9e315c31683d108960c1c2048045134e2cc40018d9d002a00bc7ce808500e6021a003c04d008a005400d80131b3a00241d5810f000d004e00a8013000204d4200840502d6191c0154009849a092c003c001000e1354004840105023302026c2e5002d011e5f0804d0855011600b84831b41010e2ad80168083129400a4033881a014a00dc09900e10036593828116aa3472004cb5b0802347a003c40507fe2d441408b2480030004004800d17c20102000c00900023d0402180071dbe044c0328008800f170c00d4001808600240328009022603f408b8033000208741208f23000e01e40198009022e044c0008f310c423c8c120821d01fa00340228047055233f2023c007022603f408b8bfd09322d9a022c0090226300a019c033008a0024032800d009e170c007400180c60002022c077001100ce019800d0012001c09a827f000201dc053808b002900ce0068009161231246288033008a01dc03d4045800e12645b780fd00c9010e0068009008301dc0274033801a312458480090066013c626811708a6176c1638025043a172c6298bb9033a05c45cc4033808200cc62540418b8601045b780fd04ae0b1a020c0ed001e014a01bc0e900c9006e204803b098100360048065008e003405880a507c900360048117031219840004009801a00242e6845500490026000800d0012003c2e58e0d02f5003e05c806702f50026004804f001a170c02980011e7e15747538e8d0aee0664276851d086236c400a902d18ae02d42f2817905b6003a004c053001a006c01980a3011e3344006803319aa30e4596810708a634fc0348c570b96336c00488c300861e9c5d24009801a114c69f806918ae172c66d86db0066335402980950012067435a8683174900ce22985c3004b315c0348d3e8037003422980451186173c02980a31586084a006c0970102028405d800d015202f4056808f002a009400d809d2115009605e80a10176003405480ad011e00540408097013a051a00dc0bd015a028405d800d0152023c00a8081013a02f464f820f01262cb4028809700a600240f480ad014202ec00680a909260674020802500360874100401b817a2cb464f80ad19a200cc05080bb001a02a40478cd5003600dc091830d199900965968cd100660f3466a87230e4a1c3c3cf802500bd02b605080ad010102ee04b805301462b0a006c0bb140e02ec0508081017a02fc00680ad88a204fa006ccd518ea001c05680a10102025c668808f0b0e0054152800d028e127c47b40bf88e2028205ec0970146014a05dc0a1012e026423d908a8143205404c83a503aa06fa04ec4ab0001020604b8053013a025405e80bf033e02041d281ab10290206238809700a602f405f8081000e02b40788c9f033a010405083fd009e0c4411b8cd518ea02ec18b830d0fce336c6668db31b4e0c0412f81e6817f2be40788be68103028404b8053013a051c2b38081012a06aa05ec09700a6027404a800719a62b545fe827b0179028604b8053013a02540038015016a09ec0508ad517fa02f60ea8cb28143001c04b80b504f6014c04e809501e229ac050847b164502d60298cd3165a125c03780051e7e03da04bc09717ca0002058cf95000102b6596827b1645025e00080ad0962005405c8115012e09c2056c47104e1029e658840119650136757804c814b0b9400040a3859e0b6c02d40a1800e0d7c13d908b1645027e8178014812f367474c8af8811f116c596408b8a3a3c2a03ccb19168a2cfc0988aea80cf10340338c568023173422a840d02f6004462b404f8856013c00a40639d1e3cec30e405380f2022c029881900c501e6045807911b9022e708805280c7022c044405380a6237470d8062811b147400a408b9c1a22c42e588f9011a) (ReplayFast.packedGroup 4 0x12400a801d1e7e01fa00ac55d002615ec2be8d67011a005400c804b00c2042c01a401d803604dc024800100ba000c00e8061091a023400f8035000e351200fc6c70105007600180b3003600f42898137009206140008075018e41842ae806f013d006e35880b30002000c005800d14c6221479f855d000a051409b8a1f1bda0e4c037808d0aee120c020800714a2292406484330916055475c83ed015500662578052802b12a4029401383b6014a008c02f00a5003e0b68278801314d4004400d801a04dc382809b0166000c005800f1e0627aa007cf3f000a1574059800300161d1c3a4873d0e5e00c400a851d0aee120c3e589ea801b3cfc00280b30006002c07480df07021c144a381b48017014c0018001002e38546b9906d0aba02cc7ca81db05ca13c4773857d002a002c531843d14a229640c980b70cc6117a005c01700a63e5400a81db0aba15f4172906d1dce35cc3828a4f14ae291c05b810b0181000e02c800112de1c144b680b30e0e03da000c003000200ca001c003001e01b400b8089071a002c00280110e921eec036855b001a198c00088b104ce0e6c01a805b0032031c187806109123d0a008d08d018e016a007c00b001e026c1cb8013002e000402b840d0112014c0f981ef03e2212c42e81a7018e0aec5bc83651701)) (q (ReplayFast.packedGroup 3 0x345318f3f000a002c00189ed018e0154016874900de1cbc04682930aed001e0598001007a01740038035001215740098d670af63a34019804b011a120c31f84468013016c0038035002a026c059803d0d46000402e80030296031c1d08f3f0aba001478187450e8e1d243d8873d0f0a1eec3978af71d560c8c04685770906010403088251e86049c07a4007802a026c059803d0d46000c0a585590032016c1d08f3f000a006c78180490e8e1b540c6873d0f0a2bdc190800705f619ac05780db06fa00dc7918009001d00662ac8019002615f200dc5591b9e1d1c39e8af7011a001c2bb40158036000402e8003026e) (ReplayFast.packedGroup 1 0x5c01080030002061c0e5807d217a29d409484f3011a120c0dd80c501e5000e0088001802e157400080b3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26698 : (runProg 6 (evenMask 217) (s26698,get4 s26698 0) p26698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z920 90),(R (R Z5694 u56 56) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1850,(R (R Z7366 u16 16) u94 94),Z1850,Z1850⟩,(R Z2651 u56 56)⟩,⟨⟨Z177,(R (R Z4712 u56 56) u120 120),Z177,Z177⟩,⟨Z1104,(R Z6170 u16 16),Z1104,Z1104⟩,⟨(R Z2048 u111 111),(R Z7513 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2971 u26 26)⟩,⟨⟨Z384,(R Z4974 u87 87),Z384,Z384⟩,⟨(R Z1279 u26 26),(R Z6777 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7778 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u45 Z631 45),Z5364,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1523,Z7120,Z1523,Z1523⟩,(R u49 Z2490 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4106 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5757 u56 56) u120 120),Z992,Z992⟩,⟨Z1881,Z7403,Z1881,Z1881⟩,Z2681⟩,⟨⟨(R u65 Z233 65),Z4788,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,Z6334,Z1149,Z1149⟩,⟨Z2077,Z7570,Z2077,Z2077⟩,Z2999⟩,⟨⟨Z404,Z5033,Z404,Z404⟩,⟨(R Z1383 u28 28),Z6806,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2275 107),Z7833,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3339⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5450 u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1589,(R Z7218 u94 94),Z1589,Z1589⟩,(R u113 Z2516 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4354 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,(R (R Z5819 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1955,Z7430,Z1955,Z1955⟩,(R Z2755 u56 56)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4856,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1165,Z6450,Z1165,Z1165⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7613,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u90 Z505 90),(R (R Z5218 u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1445 92),(R Z6851 u94 94),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u109 Z2324 109),Z3439⟩,⟨⟨(R Z775 u111 111),(R Z5521 u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z7303 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u49 Z2532 49),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z5866,Z1063,Z1063⟩,⟨Z2018,Z7470,Z2018,Z2018⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z349 u87 87),Z4901,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1223 u56 56),Z6646,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2213 43),Z7669,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3173 64)⟩,⟨⟨Z559,(R (R Z5281 u56 56) u120 120),Z559,Z559⟩,⟨Z1467,(R Z7054 u16 16),Z1467,Z1467⟩,(R u109 Z2361 109),Z3505⟩,⟨⟨Z823,(R (R (R Z5568 u56 56) u87 87) u120 120),Z823,Z823⟩,⟨Z1769,(R Z7327 u16 16),Z1769,Z1769⟩,(R u49 Z2579 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R (R Z5703 u56 56) u120 120),Z936,Z936⟩,⟨Z1859,(R Z7373 u16 16),Z1859,Z1859⟩,Z2662⟩,⟨⟨Z189,(R (R Z4716 u56 56) u120 120),Z189,Z189⟩,⟨Z1113,(R Z6198 u94 94),Z1113,Z1113⟩,⟨Z2053,(R Z7533 u94 94),Z2053,Z2053⟩,(R u90 Z2976 90)⟩,⟨⟨Z388,Z4997,Z388,Z388⟩,⟨(R u90 Z1287 90),(R Z6784 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2246 43),(R Z7784 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5386 u56 56) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z7140 u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u49 Z2499 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4238 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5774,Z999,Z999⟩,⟨Z1885,Z7411,Z1885,Z1885⟩,(R u113 Z2708 113)⟩,⟨⟨(R u70 Z276 70),Z4796,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1153,Z6386,Z1153,Z1153⟩,⟨Z2084,Z7574,Z2084,Z2084⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z459,Z5044,Z459,Z459⟩,⟨(R u92 Z1391 92),Z6813,(R u92 Z1391 92),(R u92 Z1391 92)⟩,Z2294,Z3382⟩,⟨⟨(R Z747 u16 16),Z5475,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(R Z7257 u94 94),Z1604,Z1604⟩,(R u113 Z2520 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4380 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1026 92),(R (R Z5833 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u70 Z1973 70),(R Z7454 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2768⟩,⟨⟨Z309,Z4865,Z309,Z309⟩,⟨Z1201,Z6478,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7623,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u43 Z522 43),(R Z5225 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1449 92),Z6856,(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R (R u109 Z2328 109) u111 111),Z3464⟩,⟨⟨(R u78 Z806 78),(R Z5532 u87 87),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u92 Z1668 92),(R Z7312 u16 16),(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u113 Z2552 113),Z3715⟩⟩,⟨⟨⟨Z139,(R (R Z4608 u56 56) u120 120),Z139,Z139⟩,⟨Z1076,Z5978,Z1076,Z1076⟩,⟨Z2025,Z7479,Z2025,Z2025⟩,(R Z2810 u56 56)⟩,⟨⟨Z353,Z4935,Z353,Z353⟩,⟨Z1238,Z6694,Z1238,Z1238⟩,⟨(R u43 Z2223 43),(R Z7700 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z589 u28 28),(R (R Z5299 u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,(R Z7063 u16 16),Z1477,Z1477⟩,(R u109 (R u78 Z2365 78) 109),Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5579 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,(R Z7336 u16 16),Z1781,Z1781⟩,(R u113 Z2604 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5721 u56 56) u120 120),Z970,Z970⟩,⟨Z1870,(R Z7383 u16 16),Z1870,Z1870⟩,Z2670⟩,⟨⟨Z193,(R (R Z4747 u56 56) u120 120),Z193,Z193⟩,⟨(R u70 Z1127 70),(R Z6246 u16 16),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2060,(R Z7537 u94 94),Z2060,Z2060⟩,Z2984⟩,⟨⟨(R u70 Z392 70),Z5003,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z6788,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2251 43),(R Z7789 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3318⟩,⟨⟨(R u109 Z659 109),Z5406,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1574,Z7159,Z1574,Z1574⟩,(R u113 Z2508 113),Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4268,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R (R Z5783 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1889,Z7416,Z1889,Z1889⟩,(R u113 Z2718 113)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4816 u87 87),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1157,(R Z6414 u94 94),Z1157,Z1157⟩,⟨Z2093,(R Z7598 u94 94),Z2093,Z2093⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u78 Z486 78),(R (R Z5051 u56 56) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1395 92),Z6824,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 Z2310 45),Z3399⟩,⟨⟨Z755,Z5494,Z755,Z755⟩,⟨(R u127 Z1611 127),(R Z7261 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2524 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1030 92),(R (R Z5848 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u70 Z1982 70),(R Z7458 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2778⟩,⟨⟨Z328,(R (R Z4879 u56 56) u120 120),Z328,Z328⟩,⟨Z1206,Z6526,Z1206,Z1206⟩,⟨Z2177,(R Z7653 u94 94),Z2177,Z2177⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u107 Z545 107),(R (R Z5254 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z6865,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,(R u45 Z2334 45),Z3489⟩,⟨⟨Z813,(R Z5545 u87 87),Z813,Z813⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7317 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2556 113),Z3735⟩⟩,⟨⟨⟨Z160,(R (R Z4678 u56 56) u120 120),Z160,Z160⟩,⟨Z1093,Z6022,Z1093,Z1093⟩,⟨Z2032,Z7494,Z2032,Z2032⟩,(R u127 Z2830 127)⟩,⟨⟨Z372,(R (R Z4948 u56 56) u120 120),Z372,Z372⟩,⟨(R (R Z1249 u87 87) u120 120),Z6758,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2229 107),(R Z7769 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u92 Z597 92),(R (R Z5323 u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1507,Z7074,Z1507,Z1507⟩,Z2435,Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5653,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z7344 u16 16) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R (R Z5743 u56 56) u120 120),Z986,Z986⟩,⟨Z1876,Z7398,Z1876,Z1876⟩,(R Z2677 u120 120)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4780 u56 56) u120 120),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1134,(R Z6286 u16 16),Z1134,Z1134⟩,⟨(R Z2072 u56 56),Z7552,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u90 Z2988 90)⟩,⟨⟨Z396,(R (R Z5017 u56 56) u120 120),Z396,Z396⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z6797 u94 94),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u107 Z2271 107),Z7813,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3324⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z5413 u56 56) u120 120),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1580,(R Z7193 u94 94),Z1580,Z1580⟩,(R u113 Z2512 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4298 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z5803 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z7425 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z4845 u56 56) u120 120),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1161,Z6430,Z1161,Z1161⟩,⟨(R Z2099 u120 120),(R Z7602 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3080⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5204 u56 56) u120 120),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z6834,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,(R u109 Z2316 109),Z3432⟩,⟨⟨Z767,Z5501,Z767,Z767⟩,⟨Z1625,(R (R Z7298 u16 16) u94 94),Z1625,Z1625⟩,(R u49 Z2528 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4516,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,(R (R Z5858 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1990,Z7463,Z1990,Z1990⟩,(R Z2782 u120 120)⟩,⟨⟨Z335,Z4895,Z335,Z335⟩,⟨Z1213,(R Z6586 u94 94),Z1213,Z1213⟩,⟨Z2203,(R Z7657 u94 94),Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5264 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1458 92),Z6872,(R u92 Z1458 92),(R u92 Z1458 92)⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R u78 Z817 78),(R Z5549 u87 87),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1754,(R (R Z7323 u16 16) u94 94),Z1754,Z1754⟩,Z2575,Z3760⟩⟩,⟨⟨⟨Z165,(R (R Z4696 u56 56) u120 120),Z165,Z165⟩,⟨Z1097,(R Z6134 u94 94),Z1097,Z1097⟩,⟨(R Z2043 u111 111),Z7506,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2942⟩,⟨⟨(R u70 Z380 70),(R (R Z4962 u56 56) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1253 u120 120),(R (R Z6770 u16 16) u94 94),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2234 107),(R Z7773 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z609,(R Z5337 u87 87),Z609,Z609⟩,⟨(R Z1515 u94 94),Z7099,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R Z2483 u111 111),Z3551⟩,⟨⟨(R Z905 u26 26),(R (R Z5676 u56 56) u120 120),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1828 107),(R (R Z7362 u16 16) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z924 90),Z5695,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1853,(R (R Z7367 u16 16) u94 94),Z1853,Z1853⟩,Z2652⟩,⟨⟨Z185,(R (R Z4713 u56 56) u120 120),Z185,Z185⟩,⟨Z1106,Z6178,Z1106,Z1106⟩,⟨Z2049,Z7517,Z2049,Z2049⟩,(R Z2972 u26 26)⟩,⟨⟨Z385,(R (R (R Z4975 u56 56) u87 87) u120 120),Z385,Z385⟩,⟨(R u90 Z1281 90),Z6779,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2243 43),(R Z7779 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u45 Z633 45),(R (R Z5369 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1528,(R Z7137 u94 94),Z1528,Z1528⟩,(R u49 Z2491 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z5759,Z993,Z993⟩,⟨Z1882,Z7404,Z1882,Z1882⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z237 65),Z4793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1150,Z6350,Z1150,Z1150⟩,⟨Z2079,Z7571,Z2079,Z2079⟩,(R u43 Z3009 43)⟩,⟨⟨(R u1 Z414 1),(R (R Z5038 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),(R Z6809 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2276 107),Z7835,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3351⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5458,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1599,Z7223,Z1599,Z1599⟩,(R u113 Z2517 113),Z3637⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4355 u56 56) u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u92 Z1023 92),(R (R Z5824 u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1964,(R Z7435 u94 94),Z1964,Z1964⟩,(R Z2756 u56 56)⟩,⟨⟨(R u70 Z296 70),Z4861,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1166,(R Z6458 u94 94),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7614,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u92 Z3098 92)⟩,⟨⟨Z512,Z5220,Z512,Z512⟩,⟨(R u92 Z1446 92),(R Z6852 u94 94),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R Z776 u111 111),(R Z5522 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1656 92),(R Z7308 u16 16),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u113 Z2549 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4574 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z5869 u56 56) u120 120),Z1064,Z1064⟩,⟨Z2020,Z7474,Z2020,Z2020⟩,Z2787⟩,⟨⟨(R Z350 u87 87),Z4932,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1224 u56 56),Z6666,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2214 43),Z7673,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3176⟩,⟨⟨Z565,(R (R Z5288 u56 56) u120 120),Z565,Z565⟩,⟨Z1468,(R Z7055 u16 16),Z1468,Z1468⟩,(R u109 (R u78 Z2362 78) 109),Z3506⟩,⟨⟨Z828,(R (R (R Z5573 u56 56) u87 87) u120 120),Z828,Z828⟩,⟨Z1778,(R Z7328 u16 16),Z1778,Z1778⟩,(R u49 Z2588 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5705,Z941,Z941⟩,⟨Z1863,(R Z7375 u16 16),Z1863,Z1863⟩,Z2663⟩,⟨⟨Z190,Z4740,Z190,Z190⟩,⟨Z1122,Z6218,Z1122,Z1122⟩,⟨Z2054,(R Z7534 u94 94),Z2054,Z2054⟩,Z2978⟩,⟨⟨Z389,(R (R Z4998 u56 56) u120 120),Z389,Z389⟩,⟨Z1306,Z6785,Z1306,Z1306⟩,⟨(R u43 Z2247 43),(R Z7785 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5393 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z7141 u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R u49 Z2505 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4240 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R (R Z5775 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1886,Z7412,Z1886,Z1886⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 Z277 70),Z4804,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1154,Z6394,Z1154,Z1154⟩,⟨Z2086,Z7576,Z2086,Z2086⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z483 u26 26),(R (R Z5047 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1392 92),Z6814,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u45 Z2299 45),Z3392⟩,⟨⟨(R Z748 u16 16),(R (R Z5477 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1605 127),(R Z7258 u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2521 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,Z5835,Z1027,Z1027⟩,⟨(R u70 Z1976 70),(R Z7455 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2769⟩,⟨⟨Z310,Z4866,Z310,Z310⟩,⟨Z1202,Z6486,Z1202,Z1202⟩,⟨Z2155,Z7628,Z2155,Z2155⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z6858,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,(R u45 Z2330 45),Z3465⟩,⟨⟨(R u78 Z807 78),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z7314 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u113 Z2553 113),Z3719⟩⟩,⟨⟨⟨Z141,(R (R Z4636 u56 56) u120 120),Z141,Z141⟩,⟨(R Z1089 u87 87),(R Z5994 u94 94),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2026,Z7489,Z2026,Z2026⟩,(R (R Z2811 u56 56) u63 63)⟩,⟨⟨Z359,Z4941,Z359,Z359⟩,⟨Z1241,(R Z6739 u94 94),Z1241,Z1241⟩,⟨(R u43 Z2225 43),(R Z7701 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5303 u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1490,(R Z7065 u16 16),Z1490,Z1490⟩,(R u45 (R u43 Z2383 43) 45),Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,(R Z7337 u16 16),Z1782,Z1782⟩,(R u113 Z2605 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u87 87),(R (R Z5728 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,(R Z7384 u16 16),Z1873,Z1873⟩,Z2674⟩,⟨⟨(R u1 Z206 1),Z4748,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R (R Z6258 u16 16) u94 94),Z1128,Z1128⟩,⟨Z2062,Z7544,Z2062,Z2062⟩,(R u90 Z2985 90)⟩,⟨⟨(R u70 Z393 70),(R (R Z5008 u56 56) u120 120),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u90 Z1342 90),Z6789,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2252 43),(R Z7791 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3320⟩,⟨⟨(R u109 Z660 109),(R (R Z5408 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,(R Z7175 u16 16),Z1575,Z1575⟩,(R u113 Z2509 113),Z3604⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4270,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1015 u28 28),(R (R Z5784 u56 56) u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u45 Z1892 45),Z7417,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u70 Z285 70),(R Z4819 u87 87),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1158,Z6418,Z1158,Z1158⟩,⟨(R Z2096 u120 120),(R Z7599 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3052⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5052 u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,Z6825,Z1397,Z1397⟩,(R u45 Z2312 45),Z3412⟩,⟨⟨Z756,(R (R Z5495 u56 56) u120 120),Z756,Z756⟩,⟨(R u127 Z1614 127),(R Z7294 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2525 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R (R Z5853 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u70 Z1985 70),(R Z7459 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2779⟩,⟨⟨Z330,(R (R Z4885 u56 56) u120 120),Z330,Z330⟩,⟨Z1207,(R Z6574 u94 94),Z1207,Z1207⟩,⟨Z2178,(R Z7654 u94 94),Z2178,Z2178⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u107 Z547 107),Z5255,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 (R u90 Z1454 90) 92),Z6869,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,(R u45 Z2335 45),Z3491⟩,⟨⟨(R u78 Z814 78),(R Z5546 u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7318 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2557 113),Z3756⟩⟩,⟨⟨⟨Z161,(R (R Z4680 u56 56) u120 120),Z161,Z161⟩,⟨(R Z1094 u87 87),Z6102,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2034,Z7496,Z2034,Z2034⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4950,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6764 u16 16),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2230 107),(R Z7770 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u92 Z599 92),(R Z5330 u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1510,(R Z7086 u94 94),Z1510,Z1510⟩,(R Z2457 u16 16),Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5659 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z7345 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4035 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u87 87),Z5744,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z7399,Z1877,Z1877⟩,Z2678⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4781,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1137 70),Z6298,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2074 u56 56),Z7555,(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u90 Z2990 90)⟩,⟨⟨Z397,Z5023,Z397,Z397⟩,⟨(R u90 Z1353 90),Z6800,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2272 107),Z7818,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3325⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5420 u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1583,Z7196,Z1583,Z1583⟩,(R u113 Z2513 113),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4300 u56 56) u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1019,(R (R Z5807 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z7426,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2731⟩,⟨⟨(R u70 Z289 70),Z4846,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1162,Z6434,Z1162,Z1162⟩,⟨(R Z2100 u120 120),(R Z7603 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u78 Z498 78),Z5205,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z6848 u94 94),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,(R u109 Z2317 109),Z3433⟩,⟨⟨(R Z772 u111 111),(R (R Z5503 u56 56) u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u64 Z1629 64),(R Z7299 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u49 Z2529 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1035 92),Z5860,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1996,Z7464,Z1996,Z1996⟩,(R Z2783 u120 120)⟩,⟨⟨Z341,Z4896,Z341,Z341⟩,⟨Z1215,(R Z6590 u94 94),Z1215,Z1215⟩,⟨Z2204,(R Z7658 u94 94),Z2204,Z2204⟩,Z3158⟩,⟨⟨(R u107 Z556 107),Z5265,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1459 92),Z6874,(R u92 Z1459 92),(R u92 Z1459 92)⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R u78 Z818 78),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1755,(R Z7324 u16 16),Z1755,Z1755⟩,(R u49 Z2576 49),Z3761⟩⟩,⟨⟨⟨Z166,Z4700,Z166,Z166⟩,⟨Z1099,Z6142,Z1099,Z1099⟩,⟨(R Z2044 u111 111),Z7507,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2946⟩,⟨⟨(R u70 Z381 70),Z4963,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1254,(R Z6772 u16 16),Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R Z7774 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R u92 Z610 92),Z5358,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1516 u94 94),(R Z7109 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R Z2484 u111 111) u128 128),Z3553⟩,⟨⟨Z906,(R (R Z5683 u56 56) u120 120),Z906,Z906⟩,⟨Z1833,(R (R Z7363 u16 16) u94 94),Z1833,Z1833⟩,Z2648,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z927 90),(R (R Z5698 u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1856,(R (R Z7368 u16 16) u94 94),Z1856,Z1856⟩,(R Z2653 u56 56)⟩,⟨⟨Z186,(R (R Z4714 u56 56) u120 120),Z186,Z186⟩,⟨Z1108,Z6182,Z1108,Z1108⟩,⟨Z2050,(R Z7531 u94 94),Z2050,Z2050⟩,Z2973⟩,⟨⟨Z386,(R Z4976 u87 87),Z386,Z386⟩,⟨(R u90 Z1283 90),Z6780,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2244 43),(R Z7782 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5378 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1534,(R Z7138 u94 94),Z1534,Z1534⟩,(R u49 Z2495 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R (R Z5764 u56 56) u120 120),Z995,Z995⟩,⟨Z1883,Z7405,Z1883,Z1883⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z239 65),Z4794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z6366 u94 94),Z1151,Z1151⟩,⟨Z2080,Z7572,Z2080,Z2080⟩,(R u43 Z3019 43)⟩,⟨⟨(R u65 Z434 65),Z5042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1387 92),Z6811,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2277 107),Z7838,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3352⟩,⟨⟨Z724,(R (R Z5460 u56 56) u120 120),Z724,Z724⟩,⟨Z1601,(R Z7229 u94 94),Z1601,Z1601⟩,(R u113 Z2518 113),Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4356 u56 56) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u92 Z1024 92),(R (R Z5828 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1967 u6 6),Z7436,(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R Z2757 u56 56)⟩,⟨⟨Z300,Z4863,Z300,Z300⟩,⟨Z1167,Z6466,Z1167,Z1167⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7618,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u43 Z519 43),(R Z5223 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1447 92),(R Z6853 u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u92 Z1657 92),(R Z7309 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u113 Z2550 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4576 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5903,Z1065,Z1065⟩,⟨Z2021,Z7475,Z2021,Z2021⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨(R Z351 u87 87),(R (R Z4933 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1225 u56 56),Z6674,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2216 43),Z7678,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5290,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1471,(R Z7056 u16 16),Z1471,Z1471⟩,(R u109 Z2363 109),Z3510⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R Z7330 u16 16),Z1779,Z1779⟩,(R u113 Z2602 113),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z953,Z5711,Z953,Z953⟩,⟨Z1866,(R Z7378 u16 16),Z1866,Z1866⟩,Z2668⟩,⟨⟨Z191,Z4745,Z191,Z191⟩,⟨(R u70 Z1124 70),Z6226,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2056,(R Z7535 u94 94),Z2056,Z2056⟩,(R u90 Z2979 90)⟩,⟨⟨(R u70 Z390 70),Z4999,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6786,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2248 43),(R Z7787 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5394,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R Z7142 u94 94),Z1572,Z1572⟩,(R u113 Z2506 113),Z3598⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1002,Z5777,Z1002,Z1002⟩,⟨Z1887,(R Z7414 u94 94),Z1887,Z1887⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4808,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1155,Z6402,Z1155,Z1155⟩,⟨Z2088,Z7583,Z2088,Z2088⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5048,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 Z1393 92),(R Z6820 u94 94),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u45 Z2301 45),Z3394⟩,⟨⟨(R Z749 u16 16),(R (R Z5484 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1608 127),(R Z7259 u94 94),(R u127 Z1608 127),(R u127 Z1608 127)⟩,Z2522,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R (R Z5843 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u70 Z1979 70),(R Z7456 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2770⟩,⟨⟨Z320,Z4870,Z320,Z320⟩,⟨Z1203,(R Z6498 u94 94),Z1203,Z1203⟩,⟨Z2175,(R Z7634 u94 94),Z2175,Z2175⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z532 43),Z5247,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z6863,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,(R u45 Z2331 45),Z3467⟩,⟨⟨Z809,(R Z5539 u87 87),Z809,Z809⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7315 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2554 113),Z3724⟩⟩,⟨⟨⟨Z158,(R (R Z4660 u56 56) u120 120),Z158,Z158⟩,⟨(R Z1090 u87 87),Z6002,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2028,(R Z7492 u94 94),Z2028,Z2028⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z360,Z4946,Z360,Z360⟩,⟨Z1244,Z6742,Z1244,Z1244⟩,⟨(R u107 Z2226 107),Z7707,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5307 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1503,Z7068,Z1503,Z1503⟩,(R u45 (R u43 Z2393 43) 45),Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5582 u56 56) u87 87) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R Z7339 u16 16),Z1784,Z1784⟩,(R u113 Z2612 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u87 87),Z5729,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1874,(R Z7390 u16 16),Z1874,Z1874⟩,(R Z2675 u120 120)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4749,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1131 70),(R Z6266 u16 16),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2064,Z7546,Z2064,Z2064⟩,Z2986⟩,⟨⟨(R u70 Z394 70),Z5009,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z6794,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2269 107),(R Z7792 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3321⟩,⟨⟨(R u109 Z663 109),Z5409,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1577,(R (R Z7179 u16 16) u94 94),Z1577,Z1577⟩,(R u113 Z2510 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4272,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R (R Z5792 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u109 Z1918 109),Z7418,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u70 Z286 70),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1159,Z6422,Z1159,Z1159⟩,⟨Z2097,(R Z7600 u94 94),Z2097,Z2097⟩,(R u64 Z3063 64)⟩,⟨⟨(R u78 Z492 78),Z5054,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1403,(R Z6830 u94 94),Z1403,Z1403⟩,(R u109 Z2314 109),Z3417⟩,⟨⟨Z758,(R (R Z5499 u56 56) u120 120),Z758,Z758⟩,⟨(R u127 Z1617 127),(R Z7295 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2526 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4498 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1032 92),Z5854,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u70 Z1988 70),Z7461,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2780⟩,⟨⟨Z331,(R (R Z4890 u56 56) u120 120),Z331,Z331⟩,⟨Z1209,(R Z6578 u94 94),Z1209,Z1209⟩,⟨Z2201,(R Z7655 u94 94),Z2201,Z2201⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u107 Z548 107),Z5256,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 (R u90 Z1455 90) 92),Z6870,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,(R u45 Z2337 45),Z3493⟩,⟨⟨(R u78 Z815 78),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1731,(R Z7320 u16 16),Z1731,Z1731⟩,(R u113 Z2558 113),Z3758⟩⟩,⟨⟨⟨Z162,Z4688,Z162,Z162⟩,⟨Z1095,Z6118,Z1095,Z1095⟩,⟨Z2038,(R Z7503 u94 94),Z2038,Z2038⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4960,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6766 u16 16),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2232 107),(R Z7771 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u92 Z605 92),(R Z5335 u87 87),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1513 u94 94),Z7087,(R Z1513 u94 94),(R Z1513 u94 94)⟩,Z2479,Z3546⟩,⟨⟨Z883,Z5660,Z883,Z883⟩,⟨(R u107 Z1819 107),(R Z7348 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4036 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z5747 u56 56) u120 120),Z989,Z989⟩,⟨Z1879,Z7400,Z1879,Z1879⟩,(R Z2679 u120 120)⟩,⟨⟨(R u65 Z231 65),Z4782,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u70 Z1140 70),Z6302,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2075 u56 56),Z7562,(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u90 Z2991 90)⟩,⟨⟨Z398,(R (R Z5025 u56 56) u120 120),Z398,Z398⟩,⟨(R (R u90 Z1358 90) u94 94),Z6801,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2273 107),Z7819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3326⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1584,(R Z7206 u94 94),Z1584,Z1584⟩,(R u113 Z2514 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1020 92),(R (R Z5811 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1939,Z7428,Z1939,Z1939⟩,Z2734⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4850,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1163,Z6438,Z1163,Z1163⟩,⟨(R Z2101 u120 120),Z7607,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3092⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5206,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z6849 u94 94),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,(R u109 Z2322 109),Z3434⟩,⟨⟨(R Z773 u111 111),(R (R Z5504 u56 56) u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u64 Z1634 64),(R Z7301 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 Z2530 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4538 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R (R Z5863 u56 56) u120 120),Z1038,Z1038⟩,⟨Z2006,Z7468,Z2006,Z2006⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z347 u87 87),(R (R Z4898 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R Z6594 u94 94),Z1218,Z1218⟩,⟨Z2206,Z7661,Z2206,Z2206⟩,(R u64 Z3169 64)⟩,⟨⟨(R u107 Z557 107),Z5270,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1464 92),Z6879,(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R u109 (R u78 Z2359 78) 109),Z3500⟩,⟨⟨(R u78 Z819 78),(R (R (R Z5562 u56 56) u87 87) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1756,(R Z7325 u16 16),Z1756,Z1756⟩,(R u49 Z2577 49),Z3762⟩⟩,⟨⟨⟨Z167,Z4704,Z167,Z167⟩,⟨Z1100,Z6154,Z1100,Z1100⟩,⟨(R Z2046 u111 111),Z7508,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2958⟩,⟨⟨(R u70 Z382 70),Z4964,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1275 u26 26),(R Z6774 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2239 107),(R Z7776 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u92 Z611 92),(R (R Z5359 u56 56) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1517 u94 94),Z7110,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2485 u111 111) u128 128),Z3555⟩,⟨⟨(R Z907 u26 26),Z5684,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,(R (R Z7364 u16 16) u94 94),Z1837,Z1837⟩,(R Z2649 u56 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R (R Z5702 u56 56) u120 120),Z932,Z932⟩,⟨Z1858,(R Z7372 u16 16),Z1858,Z1858⟩,(R Z2654 u56 56)⟩,⟨⟨Z188,(R (R Z4715 u56 56) u120 120),Z188,Z188⟩,⟨Z1110,Z6186,Z1110,Z1110⟩,⟨Z2051,(R Z7532 u94 94),Z2051,Z2051⟩,Z2975⟩,⟨⟨Z387,(R Z4977 u87 87),Z387,Z387⟩,⟨(R u90 Z1286 90),Z6781,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2245 43),(R Z7783 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5384,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1541 u26 26),(R Z7139 u94 94),(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R u49 Z2496 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R (R Z5770 u56 56) u120 120),Z996,Z996⟩,⟨Z1884,Z7406,Z1884,Z1884⟩,(R u49 Z2694 49)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z4795 u56 56) u120 120),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1152,Z6374,Z1152,Z1152⟩,⟨Z2082,Z7573,Z2082,Z2082⟩,(R u107 Z3028 107)⟩,⟨⟨Z455,(R (R Z5043 u56 56) u120 120),Z455,Z455⟩,⟨(R u92 Z1388 92),Z6812,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2278 107),Z3357⟩,⟨⟨(R Z746 u16 16),(R (R Z5469 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1602 127),Z7234,(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2519 113),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4378 u87 87),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,(R (R Z5832 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1969 u6 6),(R Z7453 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R Z2760 u56 56)⟩,⟨⟨Z308,(R (R Z4864 u56 56) u120 120),Z308,Z308⟩,⟨Z1172,Z6470,Z1172,Z1172⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7619,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z521 43),(R Z5224 u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1448 92),(R Z6854 u94 94),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u109 Z2327 109),Z3463⟩,⟨⟨(R u78 Z805 78),(R Z5529 u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1659,(R (R Z7311 u16 16) u94 94),Z1659,Z1659⟩,(R u113 Z2551 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4584,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1067,Z5962,Z1067,Z1067⟩,⟨Z2022,Z7477,Z2022,Z2022⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R Z352 u87 87),Z4934,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1227 u56 56),Z6682,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2218 43),Z7683,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5294 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1475,(R (R Z7059 u16 16) u94 94),Z1475,Z1475⟩,(R u109 (R u78 Z2364 78) 109),Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5578 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R (R Z7334 u16 16) u94 94),Z1780,Z1780⟩,(R u113 Z2603 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,(R (R Z5713 u56 56) u120 120),Z959,Z959⟩,⟨Z1869,(R Z7379 u16 16),Z1869,Z1869⟩,Z2669⟩,⟨⟨Z192,Z4746,Z192,Z192⟩,⟨Z1125,(R Z6242 u16 16),Z1125,Z1125⟩,⟨Z2058,(R Z7536 u94 94),Z2058,Z2058⟩,Z2983⟩,⟨⟨(R u70 Z391 70),Z5000,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z6787,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2249 43),(R Z7788 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),(R (R Z5404 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R Z7143 u94 94),Z1573,Z1573⟩,(R u113 Z2507 113),Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4266,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5779 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1888,Z7415,Z1888,Z1888⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4809 u56 56) u120 120),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1156,Z6406,Z1156,Z1156⟩,⟨Z2090,(R Z7597 u94 94),Z2090,Z2090⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5049,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u92 Z1394 92),Z6823,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2306 45),Z3395⟩,⟨⟨Z750,(R (R Z5490 u56 56) u120 120),Z750,Z750⟩,⟨Z1610,(R Z7260 u94 94),Z1610,Z1610⟩,(R u49 Z2523 49),Z3671⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u92 Z1029 92),(R (R Z5847 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1981,(R Z7457 u94 94),Z1981,Z1981⟩,Z2777⟩,⟨⟨Z323,(R (R Z4872 u56 56) u120 120),Z323,Z323⟩,⟨Z1204,Z6518,Z1204,Z1204⟩,⟨Z2176,(R Z7652 u94 94),Z2176,Z2176⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z542 107),Z5248,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z6864,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,(R u45 Z2332 45),Z3488⟩,⟨⟨Z811,(R Z5544 u87 87),Z811,Z811⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7316 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2555 113),Z3733⟩⟩,⟨⟨⟨Z159,Z4676,Z159,Z159⟩,⟨(R Z1091 u87 87),Z6014,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2029,Z7493,Z2029,Z2029⟩,(R u127 Z2827 127)⟩,⟨⟨Z363,Z4947,Z363,Z363⟩,⟨(R Z1248 u87 87),(R Z6755 u94 94),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2228 107),Z7728,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z596,(R (R Z5308 u56 56) u120 120),Z596,Z596⟩,⟨Z1506,(R Z7073 u94 94),Z1506,Z1506⟩,(R u45 (R u43 Z2395 43) 45),Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5584 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R Z7340 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2613 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u87 87),(R (R Z5734 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,(R Z7393 u16 16),Z1875,Z1875⟩,(R Z2676 u120 120)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4774,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1133 70),(R Z6270 u16 16),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2067,Z7547,Z2067,Z2067⟩,(R u90 Z2987 90)⟩,⟨⟨(R u70 Z395 70),Z5015,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z6795,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2270 107),Z7798,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3322⟩,⟨⟨(R u109 Z664 109),(R (R Z5412 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,(R Z7184 u16 16),Z1578,Z1578⟩,(R u113 Z2511 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1017 92),(R (R Z5798 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1924 109),Z7419,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4823 u87 87),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,Z6426,Z1160,Z1160⟩,⟨(R Z2098 u120 120),(R Z7601 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u78 Z496 78),Z5203,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z6833,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,(R u109 Z2315 109),Z3418⟩,⟨⟨Z764,Z5500,Z764,Z764⟩,⟨(R Z1619 u87 87),(R Z7296 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2527 49),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4500 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1033 92),(R (R Z5857 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u70 Z1989 70),Z7462,(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R Z2781 u120 120)⟩,⟨⟨Z333,(R (R Z4894 u56 56) u120 120),Z333,Z333⟩,⟨Z1212,(R Z6582 u94 94),Z1212,Z1212⟩,⟨Z2202,(R Z7656 u94 94),Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z551 107),Z5258,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1457 92),Z6871,(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨(R u78 Z816 78),(R Z5548 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1742,(R Z7321 u16 16),Z1742,Z1742⟩,Z2574,Z3759⟩⟩,⟨⟨⟨Z164,(R (R Z4694 u56 56) u120 120),Z164,Z164⟩,⟨Z1096,Z6122,Z1096,Z1096⟩,⟨Z2041,Z7504,Z2041,Z2041⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z378 u16 16),Z4961,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z6768 u16 16),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2233 107),(R Z7772 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u92 Z608 92),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1514 u94 94),(R Z7098 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2482 u111 111) u128 128),Z3547⟩,⟨⟨(R Z904 u26 26),(R (R Z5668 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1827 107),(R Z7349 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R (R Z5748 u56 56) u120 120),Z990,Z990⟩,⟨Z1880,(R Z7402 u94 94),Z1880,Z1880⟩,(R Z2680 u120 120)⟩,⟨⟨(R u65 Z232 65),(R Z4785 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u94 94),(R Z6314 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2076,(R Z7569 u94 94),Z2076,Z2076⟩,Z2993⟩,⟨⟨Z399,(R (R Z5032 u56 56) u120 120),Z399,Z399⟩,⟨Z1371,Z6804,Z1371,Z1371⟩,⟨(R u107 Z2274 107),Z7823,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3328⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5449,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1586,Z7215,Z1586,Z1586⟩,(R u113 Z2515 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,(R (R Z5812 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1943,Z7429,Z1943,Z1943⟩,Z2754⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4855 u56 56) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1164,Z6442,Z1164,Z1164⟩,⟨Z2102,Z7612,Z2102,Z2102⟩,(R u92 Z3093 92)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5217,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 Z1444 92),(R Z6850 u94 94),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u109 Z2323 109),Z3436⟩,⟨⟨(R Z774 u111 111),Z5506,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u64 Z1640 64),(R Z7302 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2531 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4540 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1044,(R (R Z5864 u56 56) u120 120),Z1044,Z1044⟩,⟨Z2017,Z7469,Z2017,Z2017⟩,Z2785⟩,⟨⟨Z348,(R (R Z4899 u56 56) u120 120),Z348,Z348⟩,⟨Z1222,Z6638,Z1222,Z1222⟩,⟨(R u43 Z2212 43),Z7663,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5273 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R Z7044 u94 94),Z1466,Z1466⟩,(R u109 Z2360 109),Z3501⟩,⟨⟨Z822,(R Z5563 u87 87),Z822,Z822⟩,⟨Z1768,(R Z7326 u16 16),Z1768,Z1768⟩,(R u49 Z2578 49),Z3763⟩⟩,⟨⟨⟨Z174,(R (R Z4710 u56 56) u120 120),Z174,Z174⟩,⟨Z1102,Z6162,Z1102,Z1102⟩,⟨(R Z2047 u111 111),Z7510,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u70 Z383 70),(R Z4972 u87 87),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1276 u26 26),(R Z6775 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2240 107),(R Z7777 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z618,Z5360,Z618,Z618⟩,⟨Z1521,(R Z7119 u94 94),Z1521,Z1521⟩,(R (R Z2486 u111 111) u128 128),Z3557⟩,⟨⟨(R Z908 u26 26),(R (R Z5689 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1849,(R (R Z7365 u16 16) u94 94),Z1849,Z1849⟩,(R Z2650 u56 56),Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26698 ok26698)
