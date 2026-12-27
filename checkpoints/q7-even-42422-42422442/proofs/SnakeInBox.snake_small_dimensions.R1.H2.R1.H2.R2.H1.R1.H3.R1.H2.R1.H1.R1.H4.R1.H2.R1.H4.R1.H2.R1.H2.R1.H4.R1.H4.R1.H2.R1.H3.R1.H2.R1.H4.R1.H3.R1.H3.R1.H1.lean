import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105000128748) (lf 855758700152324104) (lf 57349)) (node (lf 417827) (lf 1144006672784883747) (lf 1044931877552980016) (lf 417827)) (node (lf 140200686117051) (lf 9371864810638310735902) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 1044957718224109576) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 3408153) (lf 1098971775351734284) (lf 79791760605869320014209030)) (node (lf 792726454291169416) (lf 116559172206676) (lf 9003074071839315427408) (lf 792726454291169416)) (node (lf 13490512007) (lf 7084369473998944649260) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 14966587448) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3260741) (lf 1062937482922655764) (lf 44531361882121)) (node (lf 16040583339) (lf 7527136352371890192400) (lf 16040583339) (lf 16040583339)) (node (lf 44535523139655) (lf 9298086854736732602422) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 1004410480854859824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330573028832560988180) (lf 3195253) (lf 1098968476816998436) (lf 10330573028832560988180)) (node (lf 93696104730988573316399126) (lf 7600923333064909127704) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406036) (lf 7822347338732888768584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 936823494652559368) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 1148553160883421374) (lf 9002947931467330224136) (lf 1597579)) (node (lf 11611185285) (lf 1135014320695902262) (lf 9002947953457562779696) (lf 11611185285)) (node (lf 9371810785588751548574) (lf 7600833269868454576168) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826911) (lf 122607492284428) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793297612932) (lf 3162407) (lf 104457765879820) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 139651063988336) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 7527136367765052981292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1062965521542905892) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844690577) (lf 3359055) (lf 91270203015206) (lf 114910844690577)) (node (lf 62125695672337) (lf 927820695592353808) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 900822187572265018) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930598572) (lf 14160461880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302683) (lf 13087146019) (lf 936839987327336486) (lf 1302683)) (node (lf 1405158271937331240) (lf 9371873814539030609944) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777815) (lf 954875278705459276) (lf 1777815) (lf 1777815)) (node (lf 2007253) (lf 792721504474628104) (lf 2007253) (lf 2007253)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 1062930883167813644) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 927848738507571264) (lf 936853181466918968) (lf 8486322021408760414342)) (node (lf 106115624206496) (lf 8264979106917989695528) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714698912) (lf 134154579509260) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887652990688889487364) (lf 3326257) (lf 1071986461069115404) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 6346436645261274316816) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 8265069181109560524844) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 1062972118746890278) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1243039678052057092) (lf 3318163) (lf 747687702123823140) (lf 1243039678052057092)) (node (lf 97318390276241) (lf 711652311524687896) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843385361) (lf 1144016568390123578) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 122609505796156) (lf 16040943823) (lf 16040943823))) (node (node (lf 10551960965571011592206) (lf 878288798956634136) (lf 8781695105466144456742) (lf 10551960965571011592206)) (node (lf 105015911211163) (lf 8264898036627138740254) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 1144027563506401358) (lf 6510288921) (lf 6510288921)) (node (lf 16510779624) (lf 747672308692598792) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 11208417415) (lf 3260685) (lf 1062939679260966924) (lf 11208417415)) (node (lf 57728185999397) (lf 1135017068199903304) (lf 1098992666072973372) (lf 57728185999397)) (node (lf 117111747322053) (lf 8265060171711282511912) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1044957718626762766) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431687) (lf 3178813) (lf 7674647253467540111374) (lf 113809185431687)) (node (lf 129753983303844) (lf 774698308261478416) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344237589254090412032012) (lf 7527109351664846848054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 1044951123436044330) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563219) (lf 3309929) (lf 7674638258362913259556) (lf 2080563219)) (node (lf 12013838485) (lf 9297933715856727310360) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229322190992) (lf 927847083871420480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584194665) (lf 1062972121565462608) (lf 7584194665) (lf 7584194665))) (node (node (lf 12953329823) (lf 1135014318682636312) (lf 1062942977796046890) (lf 12953329823)) (node (lf 1423205656265465900) (lf 9371765731446508404766) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 104576584825608356753915930) (lf 950350789967396872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 7231916385199915925512) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 155659) (lf 139104597410012) (lf 1062924286098374664) (lf 155659)) (node (lf 1466531) (lf 918841537910636588) (lf 882802288551755824) (lf 1466531)) (node (lf 12953575583) (lf 9371900839435329765406) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 122605076070412) (lf 8389369941) (lf 8389369941))) (node (node (lf 110510650499207) (lf 3359007) (lf 855780690384781324) (lf 110510650499207)) (node (lf 1044931881915957384) (lf 1144030866671910996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 130856850292846) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750796) (lf 3342663) (lf 765693304540315668) (lf 10035389090457605750796)) (node (lf 16040386703) (lf 864770300809052176) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 9298167919530025418806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 1062972119417978928) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520954929289) (lf 3449251) (lf 8560226089090658467876) (lf 88520954929289)) (node (lf 100617327796375) (lf 9371810764144247308312) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 9371873840927309676616) (lf 729159) (lf 729159)) (node (lf 1675403390463279188) (lf 6272532570977943535624) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 872488965) (lf 8523849793) (lf 87970459795468) (lf 872488965)) (node (lf 10846928731713944436742) (lf 864793387533336634) (lf 9003074054247129382960) (lf 10846928731713944436742)) (node (lf 4362592317) (lf 9297933724652820332584) (lf 4362592317) (lf 4362592317)) (node (lf 778271) (lf 14965768204) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3309863) (lf 129749620326412) (lf 2885787659)) (node (lf 1417261) (lf 6862873421732043227152) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 864785693971841068) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 950356289538883622) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845490254913678) (lf 3539279) (lf 1044928582776586282) (lf 936845490254913678)) (node (lf 62126769446929) (lf 9298113855443775946768) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523123217) (lf 9371864826031473524794) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413527748780) (lf 122608700391480) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671579283) (lf 878307490117713936) (lf 855775192826740774) (lf 10671579283)) (node (lf 34638710399027) (lf 1008889886931681304) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 9298167931624653324364) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1062937482117349384) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3285391) (lf 10737909772) (lf 1105927)) (node (lf 22542605918217) (lf 1008913531800387648) (lf 1062963868517138488) (lf 22542605918217)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1004393985898496014) (lf 942181) (lf 942181))) (node (node (lf 9887797121270128132100) (lf 3277107) (lf 87970460172302) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 7527028265980833103888) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 8265096202707324796972) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960348811304) (lf 950356289807319082) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14295408787) (lf 3473761) (lf 8781397866791225835556) (lf 14295408787)) (node (lf 1466419) (lf 7084306412609045069848) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 7822320312737077985344) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 129757338239036) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572064459407374) (lf 878304192119652376) (lf 7231916403891613597738) (lf 86441664369572064459407374)) (node (lf 1126004372998078634) (lf 7084324430306089467934) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777877) (lf 9371954912317672259668) (lf 1777877) (lf 1777877)) (node (lf 16376463576) (lf 8707610875103090622472) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 13745036271623) (lf 3244303) (lf 855775192826560524) (lf 13745036271623)) (node (lf 57727649128457) (lf 1008918479804039244) (lf 1071986461069115452) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 8265069178910537269288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 950352989795991572) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3309885) (lf 882783596854083598) (lf 10671480967)) (node (lf 11879669903) (lf 7084369458605781860368) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 9371783759039157452854) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1071979318270083114) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3244397) (lf 801730897652367396) (lf 10268893319)) (node (lf 11946721428) (lf 7527091320773662916632) (lf 11946721428) (lf 11946721428)) (node (lf 1745107) (lf 954868681635692608) (lf 1745107) (lf 1745107)) (node (lf 7584194609) (lf 1071984269629177960) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805780625) (lf 878307491057238046) (lf 8560145027595900534826) (lf 10805780625)) (node (lf 69823350956091) (lf 837756399626174494) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 1004399483054063624) (lf 2056413) (lf 2056413)) (node (lf 9372081034555501134010) (lf 8781442887394336833544) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1204357) (lf 8523735103) (lf 7674701293364533772296) (lf 1204357)) (node (lf 10773096719422698307588) (lf 107213927350316) (lf 1071953475719888944) (lf 10773096719422698307588)) (node (lf 140200551866551) (lf 1134993975838375966) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980386013) (lf 122606552645644) (lf 16980386013) (lf 16980386013))) (node (node (lf 92918464454789) (lf 3490079) (lf 1062946276330831884) (lf 92918464454789)) (node (lf 10994520700901422022666) (lf 1135030264486920288) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877828) (lf 7084387488397454164012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1004399484933111844) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3539273) (lf 936830091722719252) (lf 97316511015049)) (node (lf 1071961176731336846) (lf 7600959357463881646096) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 9372080996614564446262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 1099000916437008432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972865490711134356) (lf 3416479) (lf 8781695104366632828964) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 9298059816646293913624) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974919) (lf 1008916275210747976) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 7010402333927667777544) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409392645) (lf 8389533793) (lf 78069352218636) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 107214866874426) (lf 8707718984583891894322) (lf 10847144912192639614982)) (node (lf 35738222010417) (lf 7379517376979811090472) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 122608700391436) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3244331) (lf 1044939574134423564) (lf 13624270987)) (node (lf 59926672416811) (lf 684626315713904656) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 8265042159511796252716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 122606687027238) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403094675) (lf 3391829) (lf 10737909816) (lf 10403094675)) (node (lf 11216124835161333628944) (lf 9371954874934276915216) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750395977) (lf 9371873833230728282170) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 130856849883192) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14832378005) (lf 1008895936393117712) (lf 1062940778772791334) (lf 14832378005)) (node (lf 33539064487979) (lf 1143997876692451352) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 9372081008709192351820) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 738665109437841416) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 765702099425329164) (lf 4765048839)) (node (lf 57727649128487) (lf 1135012670153392192) (lf 1062953972912341052) (lf 57727649128487)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1004399483456716814) (lf 942187) (lf 942187))) (node (node (lf 17043571204103) (lf 3178809) (lf 747675607495917582) (lf 17043571204103)) (node (lf 59927477723149) (lf 756683909751963664) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710733) (lf 1008900882047959084) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 122606955462698) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268876933) (lf 3195235) (lf 7010528450110397169700) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 9297915701458217795608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573265) (lf 9371846814931498893376) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 1044957721847988286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014166282383) (lf 918841536568459288) (lf 801734196187250730) (lf 105014166282383)) (node (lf 35738222026797) (lf 9297933719155262193694) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 1135030259722092640) (lf 15101272217) (lf 15101272217)) (node (lf 8523833403) (lf 765686707202113544) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 93462246801420) (lf 22541666230281)) (node (lf 128104447402149) (lf 1144026466477916236) (lf 8707800055974254477374) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 9371900844932887904296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 1004407180440879124) (lf 1597603) (lf 1597603))) (node (node (lf 1187857) (lf 3277119) (lf 1071934784022216718) (lf 1187857)) (node (lf 16040468647) (lf 7084387473004291375120) (lf 16040468647) (lf 16040468647)) (node (lf 130306960629957) (lf 864791191529979958) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 116010288349232) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3162479) (lf 1062939679261130788) (lf 10671546503)) (node (lf 16375906452) (lf 7084387477402337886232) (lf 16375906452) (lf 16375906452)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 87970057125896) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15100813457) (lf 1134996726899245086) (lf 8707908131370195288106) (lf 15100813457)) (node (lf 34638576148511) (lf 8265006123018195828766) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 74773166489608) (lf 1826971) (lf 1826971)) (node (lf 8389566525) (lf 74770817679368) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 8707745983091911983112) (lf 1204359)) (node (lf 10773348923200854310916) (lf 878307492667850806) (lf 7674728336952530599984) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 6862963506918730334248) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 122606955347980) (lf 1810645) (lf 1810645))) (node (node (lf 110512261243017) (lf 3227941) (lf 936846584397053964) (lf 110512261243017)) (node (lf 10994736881380117200906) (lf 138551552344176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 837764096207568940) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1004407181514620964) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3391821) (lf 1098959680723976212) (lf 114910844559503)) (node (lf 26941055115281) (lf 7600977371862391160848) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 8265006138411358617658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 950367285460631602) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 3506559) (lf 792724797909237798) (lf 1269787)) (node (lf 35737953558553) (lf 9371864807339775852568) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 9372081006510169096264) (lf 1777875) (lf 1777875)) (node (lf 16980549845) (lf 8781289765007005958152) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 1729451534465237056) (lf 1071934784021839884) (lf 4630683653)) (node (lf 127005875314855) (lf 900825489529700416) (lf 127550328635448) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 7084387486198430908456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709622460577) (lf 127558314950668) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 24740152582155) (lf 3178801) (lf 1062957271447273484) (lf 24740152582155)) (node (lf 33538124898317) (lf 7084261372214724771856) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 7822338316140471222316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 950367284655325222) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3424599) (lf 129753110380604) (lf 1220629)) (node (lf 12953460905) (lf 6198817661073102192664) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 1008908578629353530) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573198) (lf 122608297689148) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14765260954) (lf 1134996725959720976) (lf 7674728331454972461094) (lf 14765260954)) (node (lf 94905178124558541550600218) (lf 6862945487022662680606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288981) (lf 1008919573745631310) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 8560027915313891016712) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 855774093314916364) (lf 13355786375)) (node (lf 31339370061861) (lf 1144021520621748288) (lf 1071964470836232252) (lf 31339370061861)) (node (lf 46734143692805) (lf 8265042157312772997160) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 116008006680590) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067841052682) (lf 3326265) (lf 792711603501269006) (lf 9961593097067841052682)) (node (lf 130304007577765) (lf 7084324422609508073488) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 1144008871808729132) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638012073) (lf 1004407181917274154) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295408773) (lf 3178857) (lf 8781415881189735350308) (lf 14295408773)) (node (lf 16308953267) (lf 7379472332187444281368) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 9298077853035035983936) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 1044951125180874820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140627843072142) (lf 89620399128600) (lf 855777391849996330) (lf 8191210140627843072142)) (node (lf 1423172670715281452) (lf 7600878300367170224158) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761931) (lf 122606955683882) (lf 761931) (lf 761931)) (node (lf 16980599027) (lf 7674611221371986198536) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 936842186350477324) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 1135020366734786638) (lf 8707800059272789360708) (lf 97318121808009)) (node (lf 5302181895) (lf 1134999473396514856) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 116009886548010) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3547567) (lf 8707718964792682594318) (lf 26939175854089)) (node (lf 12819194023) (lf 837748703044780048) (lf 12819194023) (lf 12819194023)) (node (lf 1062970472298815690) (lf 9371846809433940754486) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15772246187) (lf 96763399077936) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3441009) (lf 936838887815741476) (lf 1253401)) (node (lf 34638441930791) (lf 837753101091291160) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 9372081002112122585152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 74770548883464) (lf 16443662515) (lf 16443662515))) (node (node (lf 8265006124671624741008) (lf 1008913530189774888) (lf 96761050234928) (lf 8265006124671624741008)) (node (lf 11732696719620923932726) (lf 7600959365160463040542) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056395) (lf 1004407179635572744) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 1044909887320424456) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 139105000128732) (lf 882780298319200264) (lf 90117)) (node (lf 1351843) (lf 1144021519011135528) (lf 1062946276330897456) (lf 1351843)) (node (lf 12953575607) (lf 8265069173412979130398) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 1062965519663857672) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 3424537) (lf 801737494051029004) (lf 79791760605869320014209028)) (node (lf 1044931881915957412) (lf 116561319690324) (lf 8781713156148537688168) (lf 1044931881915957412)) (node (lf 15503843527) (lf 7527091331768779194412) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 14161281084) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398541) (lf 3293509) (lf 6272631656766815633428) (lf 44533509398541)) (node (lf 16040419471) (lf 7600923328666862616592) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 9371873831031705026614) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 936845485086998576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252196339615170568) (lf 3228021) (lf 7674701308757696561188) (lf 84628054252196339615170568)) (node (lf 105015642841255) (lf 8265006119719660945432) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 8265069196502723313736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 1062924286097981448) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 8707908112678497615880) (lf 1597587)) (node (lf 15369347237) (lf 1144014371850010678) (lf 8707908134668730171440) (lf 15369347237)) (node (lf 1581121) (lf 7822194198753371848744) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 14160429068) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399558) (lf 3211559) (lf 107756703416332) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 1144052852273938467) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 7600923344060025405484) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 1071979317867429924) (lf 7047274567) (lf 7047274567))) (node (node (lf 792721505079378056) (lf 3408207) (lf 792727003643379754) (lf 792721505079378056)) (node (lf 35737416572945) (lf 9298086833846011674640) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 9298059835337991585850) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 14965768248) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269907) (lf 878285499884830736) (lf 1044926379994841126) (lf 1269907)) (node (lf 1405154423445192728) (lf 954846691403137048) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1728711) (lf 9298113888429124780108) (lf 1728711) (lf 1728711)) (node (lf 139104664461525) (lf 87970057519112) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 90170691190796) (lf 11074183301)) (node (lf 1384489) (lf 954868685058244672) (lf 1062953972912341048) (lf 1384489)) (node (lf 106115624206496) (lf 9297996775047603634216) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 134155384815628) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887797105876965343236) (lf 3162419) (lf 1099008059235991564) (lf 9887797105876965343236)) (node (lf 59926672416805) (lf 6715371526736136437776) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 927836088755142700) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 1071979318001647654) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1243039678253408260) (lf 3375457) (lf 7674593222366639472676) (lf 1243039678253408260)) (node (lf 106114751766673) (lf 9297870665461944008728) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 9372080998813587701818) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 127557509644348) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10551960982613777399830) (lf 774708756306296856) (lf 6567833617236861780010) (lf 10551960982613777399830)) (node (lf 138001528610987) (lf 756691606333358110) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 9372081009808703979598) (lf 5973286937) (lf 5973286937)) (node (lf 16510779608) (lf 747672308961034248) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 1071946878649925644) (lf 13356032135)) (node (lf 57727112224777) (lf 1135017070347386952) (lf 1062977062656868412) (lf 57727112224777)) (node (lf 125907840344261) (lf 918826690477129768) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1062972117136277518) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3195197) (lf 78069352562702) (lf 13892722831)) (node (lf 129754184655012) (lf 9297933711458680799248) (lf 129754184655012) (lf 129754184655012)) (node (lf 100344827885064449117683724) (lf 8264979114614571089974) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 1044957720505810986) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080563207) (lf 3342697) (lf 8560081973902582349860) (lf 2080563207)) (node (lf 16443138213) (lf 9371720692151699734552) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322158224) (lf 9298086860234290741312) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722695761) (lf 1071979320820219984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15100813471) (lf 1144021517937393688) (lf 1071950177185005610) (lf 15100813471)) (node (lf 1564735) (lf 7084387480700872769566) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 950352988990685192) (lf 1827037) (lf 1827037)) (node (lf 17114816699) (lf 7674638242969750470664) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 1071931485487333384) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008900885470511148) (lf 936845484885508144) (lf 1351717)) (node (lf 17114341567) (lf 1008893185466564638) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 122605478772748) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370119) (lf 3408159) (lf 882802288551657484) (lf 110511187370119)) (node (lf 1044931881915941000) (lf 123156241973344) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535120437257) (lf 819749697698054188) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1004393987374891044) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750792) (lf 3408201) (lf 792714902304587796) (lf 10035389090457605750792)) (node (lf 16040583311) (lf 9298023783451228373008) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 9371954895824997842998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 1071972721602969648) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88520954912905) (lf 3187075) (lf 8707800041680603316260) (lf 88520954912905)) (node (lf 855784546461073558) (lf 7822320290746845429784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729111) (lf 954873079682203720) (lf 729111) (lf 729111)) (node (lf 13724936101522781798484) (lf 6493893499862860808200) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1409359877) (lf 8523751521) (lf 738668406630367244) (lf 1409359877)) (node (lf 10847144912192706764834) (lf 878307492936286266) (lf 882803388063383602) (lf 10847144912192706764834)) (node (lf 35738356228145) (lf 9371720700947792756776) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 116011227922444) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3326247) (lf 130849266171916) (lf 2885804043)) (node (lf 26941055131685) (lf 7084234350616960499728) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 9298023798844391161900) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1004399485067329574) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845490254913672) (lf 3211601) (lf 1062942981286101034) (lf 936845490254913672)) (node (lf 11215908654132547092496) (lf 9371900831738748370960) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 62128917192783) (lf 8265069188806141919290) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 127558314950712) (lf 1957999) (lf 1957999))) (node (node (lf 10671579275) (lf 900827137522073616) (lf 882796790993616934) (lf 10671579275)) (node (lf 34638710399019) (lf 9298167903037351002136) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 2023667) (lf 6125057697579801018376) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 127554087092236) (lf 1006706695)) (node (lf 57727112241189) (lf 105564055928896) (lf 882809985133166652) (lf 57727112241189)) (node (lf 581699) (lf 7600923341861002149928) (lf 581699) (lf 581699)) (node (lf 827427) (lf 950352989393338382) (lf 827427) (lf 827427))) (node (node (lf 9887797121270329483268) (lf 3309875) (lf 6272631653468280750094) (lf 9887797121270329483268)) (node (lf 33538124849165) (lf 7600815242275805528080) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 954857686519414828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960214593576) (lf 1004399485335765034) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10268876933) (lf 3514795) (lf 6494019616045590200356) (lf 10268876933)) (node (lf 63225878437907) (lf 7822176175558769311768) (lf 63225878437907) (lf 63225878437907)) (node (lf 114912858316945) (lf 8265042170506912530496) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712696983758) (lf 130856044576828) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88521357615247) (lf 864780748853870616) (lf 8560081977201117233194) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 7600833264370896437278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 1135023662652325972) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 8781397851398063046664) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133315338247) (lf 3293455) (lf 936839987327189004) (lf 40133315338247)) (node (lf 57728185999369) (lf 112161125695564) (lf 1099008059235991612) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 927833889731887144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1004399483859370004) (lf 1925283) (lf 1925283))) (node (node (lf 13892706439) (lf 3326269) (lf 936826793187835918) (lf 13892706439)) (node (lf 16040468651) (lf 8264961079325340647440) (lf 16040468651) (lf 16040468651)) (node (lf 130305886871749) (lf 7379562420672666271798) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1098994318964588586) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3260781) (lf 90163980468260) (lf 12282175639)) (node (lf 16376021156) (lf 819738702581776408) (lf 16376021156) (lf 16376021156)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 7584161873) (lf 1099005866588143720) (lf 7584161873) (lf 7584161873))) (node (node (lf 12953329817) (lf 1008913529518686238) (lf 8707718980185845383210) (lf 12953329817)) (node (lf 35738356211743) (lf 9371783745845017919518) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 950357387037261832) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 801715504221143048) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 8707718961494147710984) (lf 1335429)) (node (lf 10773348923201055662114) (lf 1135001675037114412) (lf 1098975073886765104) (lf 10773348923201055662114)) (node (lf 12819325087) (lf 1144001175227334686) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 116009617113100) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370117) (lf 3522847) (lf 1098975073886666764) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 1144037461594194016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135164195684672269221896) (lf 7600896322462261133356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 122606552809508) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3244363) (lf 1044916484390223892) (lf 114908697059465)) (node (lf 1071961176328683662) (lf 7822320286348798918672) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 7379562422871689527354) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 116010422566962) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972861642219094152) (lf 3359103) (lf 8781713118765142343716) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 9371846792941266337816) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 581655) (lf 9298167929425630068808) (lf 581655) (lf 581655)) (node (lf 2007283) (lf 7231763262812585050120) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2483134469) (lf 8389533761) (lf 855761998686830604) (lf 2483134469)) (node (lf 12282306727) (lf 1135014320964337722) (lf 104457765879864) (lf 12282306727)) (node (lf 4362575929) (lf 7600878305864728363048) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 116012436029452) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3260715) (lf 1062953972912341004) (lf 11476885643)) (node (lf 33538124898341) (lf 9297843639466133225488) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 900814490990870572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 116009617293350) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3473749) (lf 129753110380600) (lf 12013707411)) (node (lf 11879686313) (lf 1134986279256981520) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418185) (lf 954865383100809274) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834702) (lf 134154579509304) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10738679956) (lf 1008913528579162128) (lf 1071947978161750054) (lf 10738679956)) (node (lf 67624059232307) (lf 9372080980121890029592) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023575) (lf 954876378217087054) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 738665109706276872) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 792723697592205324) (lf 9597689991)) (node (lf 31338833174537) (lf 1135012667535679552) (lf 936856480001851452) (lf 31338833174537)) (node (lf 1663171) (lf 9371810772940340330536) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 950357387439915022) (lf 876611) (lf 876611))) (node (node (lf 43432789811215) (lf 3211577) (lf 7674593210272011567118) (lf 43432789811215)) (node (lf 97318390292645) (lf 9297915697060171284496) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 9298167914032467279916) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 116009885728810) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295441557) (lf 3228003) (lf 7674611236765148987428) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 9371702677753190219800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 7822338327135587500096) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 1071979319612260414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191075032088930599054) (lf 954870333587488792) (lf 8707664936990316838954) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 9371720695450234617886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777865) (lf 1144037459111051360) (lf 1777865) (lf 1777865)) (node (lf 8255332411) (lf 765686707470549000) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 93462515236876) (lf 40133852274697)) (node (lf 97318121824393) (lf 1144026468625399884) (lf 8707908142365311565886) (lf 97318121824393)) (node (lf 1630279) (lf 1008898683024703528) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1044957719029415956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3350935) (lf 1098956382189092878) (lf 9346855575561)) (node (lf 12819243151) (lf 7379535378184181071888) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898132676) (lf 9298023804341949300790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 122607358115888) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3244399) (lf 1071946878650089508) (lf 12282224791)) (node (lf 1499191) (lf 7379535382582227583000) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9371954901322555981888) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 738665108095467528) (lf 1990771) (lf 1990771))) (node (node (lf 15101075617) (lf 1135014319085289502) (lf 8781695107665167712298) (lf 15101075617)) (node (lf 69823216705591) (lf 864777997390446622) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 122604673761288) (lf 1728715) (lf 1728715)) (node (lf 8389500989) (lf 855758700152291336) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 8560226073697495678984) (lf 1597575)) (node (lf 11611218085) (lf 927841589735833654) (lf 8707746005082144538672) (lf 11611218085)) (node (lf 17114325175) (lf 7084324435803647606824) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 116010288283660) (lf 16980353229) (lf 16980353229))) (node (node (lf 6198790635083801870468) (lf 3260709) (lf 4026990604) (lf 6198790635083801870468)) (node (lf 12550774955) (lf 139646433361955) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035271) (lf 9297996777246626889772) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1004410480049553444) (lf 16443547813) (lf 16443547813))) (node (node (lf 97317584773257) (lf 3440973) (lf 765702107344224292) (lf 97317584773257)) (node (lf 62125695672361) (lf 8265060158517142978576) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 864793390553235514) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 1044957721042681906) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080595987) (lf 3539327) (lf 7674638259462424887334) (lf 2080595987)) (node (lf 31339772715033) (lf 7822347312344609701912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 8265069198701746569292) (lf 1827033) (lf 1827033)) (node (lf 2072821) (lf 666607515399782408) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4630814725) (lf 1729450434148171840) (lf 765693303332175884) (lf 4630814725)) (node (lf 12282290311) (lf 900827140743299136) (lf 129749620326456) (lf 12282290311)) (node (lf 106115691323553) (lf 7379535391378320605224) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764496) (lf 129756532932620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42332338626571) (lf 3211569) (lf 1062963868517138444) (lf 42332338626571)) (node (lf 59927477723179) (lf 711647913478176784) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074131) (lf 3359067) (lf 936856485370658884) (lf 46730922074131)) (node (lf 11879653521) (lf 6862900447727854010392) (lf 11879653521) (lf 11879653521)) (node (lf 62127843418129) (lf 9298167921729048674362) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541540430) (lf 116011630624828) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14765211796) (lf 1135014318145765392) (lf 8560226090190170095654) (lf 14765211796)) (node (lf 94905178115550791936065562) (lf 7084306415907579953182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973385289) (lf 9298167932724164952142) (lf 5973385289) (lf 5973385289)) (node (lf 16577896681) (lf 8707601867903835865096) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 882795691481792524) (lf 10134610055)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 1044949469739221052) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 900812291967615016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 122605076447246) (lf 1990885) (lf 1990885))) (node (node (lf 9961593097067841052678) (lf 3359035) (lf 792711603769704462) (lf 9961593097067841052678)) (node (lf 96768634470564) (lf 7527046280379342618640) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928551661581) (lf 9372080991117006307372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 950367284923760682) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 3211625) (lf 792723698129174564) (lf 1237015)) (node (lf 16308986035) (lf 7822194189957278826520) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322191048) (lf 9371864829330008408128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211025) (lf 1062965523690389572) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191210140077751713934) (lf 83570400452632) (lf 882798990016872490) (lf 8191210140077751713934)) (node (lf 11658900736126696767532) (lf 8264961087021922041886) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761883) (lf 116007603634184) (lf 761883) (lf 761883)) (node (lf 16980599019) (lf 792708304966385672) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 1044928579017981964) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 1135020368882270286) (lf 8781587035567761784900) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 1144006672785473576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 122606956314666) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3178821) (lf 8781505941087655018510) (lf 44531361898505)) (node (lf 11476983951) (lf 9297996761853464100880) (lf 11476983951) (lf 11476983951)) (node (lf 1062970472097464516) (lf 918834387058524214) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 122607358148656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759285257) (lf 3457393) (lf 1044925280483246116) (lf 31337759285257)) (node (lf 34638307680295) (lf 9297996766251510611992) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 7600977402648716738632) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 74770817318920) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 92369916395560) (lf 855780690384846896) (lf 303139)) (node (lf 106115691405495) (lf 900806794409476126) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 950367282642059272) (lf 1663131) (lf 1663131)) (node (lf 139105067245805) (lf 1062924286098341896) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 90119) (lf 139105000063196) (lf 936823494652952584) (lf 90119)) (node (lf 1368227) (lf 864785697394393132) (lf 1071953475719856176) (lf 1368227)) (node (lf 106115691372703) (lf 9298086841542593069086) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 1071972718918615048) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3473689) (lf 96760781733900) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 7600878308063751618604) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 14966587452) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398537) (lf 3342661) (lf 738671706776043540) (lf 44533509398537)) (node (lf 12819161231) (lf 7822284257551779889168) (lf 12819161231) (lf 12819161231)) (node (lf 61028197556239) (lf 954863184077553718) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 1044957720908464176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 8707718976887310499876) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 864774698855563288) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 927851481917931592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300565) (lf 720654014831771656) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 7158066364012550996100) (lf 8523849841) (lf 8781695088973470040072) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1144021519950659638) (lf 8781695110963702595632) (lf 8412490009117514285188)) (node (lf 35738356260921) (lf 8264916056523206393896) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 14965735436) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399556) (lf 3227943) (lf 114354578489356) (lf 7379454317793767399556)) (node (lf 15771984011) (lf 1144052852273938499) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 7822284272944942678060) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 950352991003951142) (lf 7047274535) (lf 7047274535))) (node (node (lf 936836693155233928) (lf 3440975) (lf 93469226237994) (lf 936836693155233928)) (node (lf 62126769446953) (lf 8265096187314162008080) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 9371846811632964010042) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 122608297689144) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1269899) (lf 878304191582781456) (lf 1062940778772758566) (lf 1269899)) (node (lf 1405158271937216536) (lf 9298113859841822457880) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2023635) (lf 9371900864724097204300) (lf 2023635) (lf 2023635)) (node (lf 16980549845) (lf 882793497022201864) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 93469226123276) (lf 13221666949)) (node (lf 26940786663461) (lf 954870336271843392) (lf 936856480001851448) (lf 26940786663461)) (node (lf 12953452704) (lf 9371783751342576058408) (lf 12953452704) (lf 12953452704)) (node (lf 843877) (lf 122606285078542) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3195187) (lf 666610814203101198) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 6862945479326081286160) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 9298086849239174463532) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1098994318696153126) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876947) (lf 3408225) (lf 8560036937906308562980) (lf 10268876947)) (node (lf 106114751733905) (lf 6346436649659320827928) (lf 106114751733905) (lf 106114751733905)) (node (lf 101553901283135817486237712) (lf 7527172407557188288576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 127558314950716) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613777399822) (lf 878296495538143256) (lf 792726996664057898) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 9297915704756752678942) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 1008922872280514644) (lf 15101272277) (lf 15101272277)) (node (lf 135256306680024) (lf 7674593206973476683784) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 1098968476816801804) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1144024269602144328) (lf 1071984262045827132) (lf 31339370061833)) (node (lf 125908377215173) (lf 9298077839840896450600) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1071979316391034894) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3244349) (lf 855761998687174670) (lf 10671480971)) (node (lf 11879669927) (lf 9371720687753653223440) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 837769593765707830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 1062965521945559082) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691241495) (lf 3178861) (lf 8707655926492527198244) (lf 3691241495)) (node (lf 16443138197) (lf 6863008534118911098904) (lf 16443138197) (lf 16443138197)) (node (lf 1008921229187940496) (lf 9371873836529263165504) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129722695729) (lf 1062977069569114216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 106113677910169) (lf 878304192522305566) (lf 1098971775351881770) (lf 106113677910169)) (node (lf 35738356244535) (lf 7379535385880762466334) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 1004396184519131144) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 8560081958509419560968) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1106053) (lf 8523833455) (lf 1098953083654209544) (lf 1106053)) (node (lf 55528357437477) (lf 1008913530458210348) (lf 1044931877553012784) (lf 55528357437477)) (node (lf 140200686117023) (lf 9298167906335885885470) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 14966587404) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111943) (lf 3440927) (lf 936845484885409804) (lf 110512261111943)) (node (lf 1400875) (lf 123158389456992) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9297978762848117375020) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 950352990869733412) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605734408) (lf 3424585) (lf 8707655917696434176020) (lf 10035389090457605734408)) (node (lf 1071961176731369638) (lf 9371810759746200797200) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 1135007169977909302) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824868412175078228012) (lf 1071979318672736304) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119307817394313) (lf 3219847) (lf 9002947946860493013028) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 8265042148516679974936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680007) (lf 9298113886230101524552) (lf 680007) (lf 680007)) (node (lf 1675407238955302996) (lf 639585917635510280) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 2483101701) (lf 8523751489) (lf 765690004797243404) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 900827140340645946) (lf 1044932977064640562) (lf 10847144904496058220550)) (node (lf 4362592313) (lf 6863008542915004121128) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 122608297689100) (lf 1827023) (lf 1827023))) (node (node (lf 10403045515) (lf 3162411) (lf 134148203708428) (lf 10403045515)) (node (lf 33538393350187) (lf 7822104113566684741648) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 9371810775139363586092) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 950357389050527782) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3244369) (lf 96767761154096) (lf 1204243)) (node (lf 11216124835161333661736) (lf 1008885488885170192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412305) (lf 927843785336537146) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856929871) (lf 129756532932664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12550660251) (lf 954852740864573456) (lf 936839987327369254) (lf 12550660251)) (node (lf 34638710399003) (lf 9371954879332323426328) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826967) (lf 1135019264605814860) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 6272631650169745866760) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 129753110380556) (lf 2617319431)) (node (lf 31339370061863) (lf 107215269527616) (lf 936853181466918972) (lf 31339370061863)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1004396184921784334) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3359031) (lf 738668408241160206) (lf 1171471)) (node (lf 59927477723173) (lf 7822176171160722800656) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 9298113870836938735660) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 950357389318963242) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253525) (lf 3539297) (lf 765702100364902436) (lf 1253525)) (node (lf 11289668611578869858322) (lf 8264898033328603856920) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573321) (lf 900825486107148352) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 130856849883196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014166282395) (lf 878307490654584856) (lf 8707655929791062081578) (lf 105014166282395)) (node (lf 1126004372998013082) (lf 8264916051025648255006) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 1144030862041284692) (lf 15101272265) (lf 15101272265)) (node (lf 8523849851) (lf 9002758780282980319240) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40133315338245) (lf 3375377) (lf 792726996127137804) (lf 40133315338245)) (node (lf 97318121824421) (lf 112163273179212) (lf 1099009158747635772) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 9371873823335123632168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 122605479067668) (lf 1990851) (lf 1990851))) (node (node (lf 13892837519) (lf 3211583) (lf 1044913185855340558) (lf 13892837519)) (node (lf 12819243175) (lf 819734304535265296) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323589) (lf 7600923349557583544374) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 950357389721616432) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3309933) (lf 936838887815708708) (lf 10671546515)) (node (lf 16376021140) (lf 9297978751853001097240) (lf 16376021140) (lf 16376021140)) (node (lf 1990867) (lf 9371900858127027437632) (lf 1990867) (lf 1990867)) (node (lf 7584161841) (lf 1071986468652433516) (lf 7584161841) (lf 7584161841))) (node (node (lf 15100813465) (lf 89620801781790) (lf 7674728333653995716650) (lf 15100813465)) (node (lf 69823350956087) (lf 7379562407478526738462) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 74772361183240) (lf 1827019) (lf 1827019)) (node (lf 8389615677) (lf 801715504489578504) (lf 8389615677) (lf 8389615677))))) (node (node (node (node (lf 1597573) (lf 140204578889967) (lf 8781505937789120135176) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 7231979457584931782704) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 122606686879756) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187435657) (lf 3178789) (lf 97860561813516) (lf 110511187435657)) (node (lf 10994736873683535806474) (lf 1144037463741677664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 7822257251347178405932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 116009483075620) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773263) (lf 3342667) (lf 1062930883168141332) (lf 97317584773263)) (node (lf 1450033) (lf 8265042144118633463824) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 7600923351756606799930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 122607492333618) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972865490711134344) (lf 3383707) (lf 765703200144965670) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 918817894384107544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1135017065582559304) (lf 974871) (lf 974871)) (node (lf 139104664576213) (lf 7674485120582419595272) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 8389402689) (lf 936826793187459084) (lf 4630618117)) (node (lf 11342766215) (lf 1144016570873266234) (lf 107756703416376) (lf 11342766215)) (node (lf 4362575921) (lf 819747498674798632) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 122609505796108) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3309867) (lf 1071961172301299724) (lf 13624500363)) (node (lf 24741897609229) (lf 9371630615761105649680) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 9298059827641410191404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 122606687060006) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013756563) (lf 3539285) (lf 107762877497404) (lf 12013756563)) (node (lf 12953460909) (lf 1143993478645940240) (lf 12953460909) (lf 12953460909)) (node (lf 44535388905489) (lf 9298113878533520130106) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573222) (lf 134155384815672) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 120957017735316) (lf 89619862257680) (lf 7674701309857208188966) (lf 120957017735316)) (node (lf 34638576115755) (lf 6346436652957855711262) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 9298113889528636407886) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 7231862342004387381256) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 90163711868940) (lf 10134560903)) (node (lf 57728185999399) (lf 1135014321366990912) (lf 1044942872669356092) (lf 57728185999399)) (node (lf 1613893) (lf 7600959370658021179432) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 116008006647822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794823) (lf 3227961) (lf 765690006005432334) (lf 43432789794823)) (node (lf 130304007577771) (lf 9371702673355143708688) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 9371954890327439704108) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 122606955495466) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220741) (lf 3309923) (lf 8560054952304818077732) (lf 1220741)) (node (lf 12550856883) (lf 6862963498122637312024) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 8265060184905422045248) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211049) (lf 1099000917376532542) (lf 7584211049) (lf 7584211049))) (node (node (lf 8191210140627843104918) (lf 1008913529116033048) (lf 93462515351594) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 6863008537417445982238) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564270233) (lf 9372081019704308629600) (lf 14564270233) (lf 14564270233)) (node (lf 8255266875) (lf 7010528434717234380808) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 40134926016521) (lf 3522833) (lf 855777391849848844) (lf 40134926016521)) (node (lf 128104984289447) (lf 113260637323342) (lf 8781695118660283990078) (lf 128104984289447)) (node (lf 5302198343) (lf 9298167911833444024360) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 122606553661476) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3375425) (lf 7674701296663068655630) (lf 26939175854093)) (node (lf 16040583345) (lf 7600896307069098344464) (lf 16040583345) (lf 16040583345)) (node (lf 990906280989769924) (lf 9371810780636921724982) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943787) (lf 96762593771568) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3285391) (lf 855774093315112996) (lf 12282159239)) (node (lf 34638441930803) (lf 7600896311467144855576) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 1135012667536048192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 765686706262343688) (lf 7852679219) (lf 7852679219))) (node (node (lf 106113677861009) (lf 1144021518340046878) (lf 801737494722134064) (lf 106113677861009)) (node (lf 69823216705567) (lf 9298023791147809767454) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 116007604027400) (lf 2056403) (lf 2056403)) (node (lf 8389369917) (lf 882780298319167496) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 8707800026287440527368) (lf 1204363)) (node (lf 11342749829) (lf 100066497790006) (lf 8560226095687728234544) (lf 11342749829)) (node (lf 140200551833759) (lf 7379472340983537303592) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 122607358050316) (lf 1810637) (lf 1810637))) (node (node (lf 7379382255801213173892) (lf 3309861) (lf 104457765847052) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 139648916504688) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9371783753541599313964) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1004417077119418404) (lf 15369543845) (lf 15369543845))) (node (node (lf 114909770817673) (lf 3457357) (lf 90170691387428) (lf 114909770817673)) (node (lf 35737416605713) (lf 918813496337596432) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 9298023806540972556346) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 1062965522482430002) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080595979) (lf 3178881) (lf 8560081975002093977638) (lf 2080595979)) (node (lf 35737953443865) (lf 927825093638864920) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 927853680941187148) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 666607515668217864) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 792714901499052044) (lf 10000343173)) (node (lf 15503646887) (lf 918841539252813888) (lf 130849266171960) (lf 15503646887)) (node (lf 12953567408) (lf 7527109343968265453608) (lf 12953567408) (lf 12953567408)) (node (lf 8302034753247350751392) (lf 129757338238988) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42332338626565) (lf 3244337) (lf 1071971067906097164) (lf 42332338626565)) (node (lf 59926403964941) (lf 9297870661063897497616) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 918828889500385324) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1044957720237375526) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074117) (lf 3391835) (lf 6494001601647080685604) (lf 46730922074117)) (node (lf 12953460881) (lf 7084261376612771282968) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 9371954898024021098554) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 122608700391484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14765260948) (lf 1144003925214478352) (lf 9002947947960004640806) (lf 14765260948)) (node (lf 94905178124557991190806554) (lf 7379454321087469649950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385241) (lf 9371954909019137376334) (lf 5973385241) (lf 5973385241)) (node (lf 16443580633) (lf 8781388844198808289288) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 936838887815544844) (lf 11208351879)) (node (lf 57727649128485) (lf 109962102440008) (lf 1062963868517138492) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 9298059825442386935848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1004407180038225934) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431691) (lf 3391803) (lf 7010555459613533536270) (lf 113809185431691)) (node (lf 1062946280693907620) (lf 7822194185559232315408) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59929625468941) (lf 7084387493895012302902) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 950373881993625642) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3228009) (lf 792723698397610020) (lf 2080579607)) (node (lf 133603213631667) (lf 8264916047727113371672) (lf 133603213631667) (lf 133603213631667)) (node (lf 8265082710607389065360) (lf 7822347334334842257472) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584210993) (lf 1098994320709419076) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805829785) (lf 107212585173016) (lf 936842186350624810) (lf 10805829785)) (node (lf 1423205656265465914) (lf 819742001116659742) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 680011) (lf 122604673400840) (lf 680011) (lf 680011)) (node (lf 16980598971) (lf 792708305234821128) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605864921497911300) (lf 3326229) (lf 1062942977795899404) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 1144027568137027662) (lf 9003074065242245660740) (lf 128104447385737)) (node (lf 13893181639) (lf 9372080988917983051816) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 122607358967856) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 3195205) (lf 8781587005880947834894) (lf 44533509398543)) (node (lf 16040419495) (lf 9371783738148436525072) (lf 16040419495) (lf 16040419495)) (node (lf 1062970472298815684) (lf 8265069186607118663734) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1941613) (lf 1004407182319927344) (lf 1941613) (lf 1941613))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 1062939679261163556) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 9371783742546483036184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 8265060189303468556360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 855758700151930888) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 107213658914856) (lf 882802288551723056) (lf 319523)) (node (lf 12953575611) (lf 9298059819944828796958) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 950373879711924232) (lf 2056347) (lf 2056347)) (node (lf 139104664527069) (lf 1071931485487300616) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 155655) (lf 1139548161054703836) (lf 1044909887320457224) (lf 155655)) (node (lf 1400995) (lf 878307491996762156) (lf 855780690384879664) (lf 1400995)) (node (lf 140200686117047) (lf 9371873817837565493278) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1098994316682887176) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454791) (lf 3522841) (lf 96761050169356) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 1144030864524427348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 7822239236948668891180) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 122608298491966) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389073414974177288) (lf 3293511) (lf 6494019607249497178132) (lf 10035389073414974177288)) (node (lf 16040583335) (lf 8265006115321614434320) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 1008906379606097974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630988) (lf 1062965522348212272) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560971784) (lf 3252619) (lf 7674728330355460833316) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 9298023787849274884120) (lf 135802505322675) (lf 135802505322675)) (node (lf 729171) (lf 9298086864632337252424) (lf 729171) (lf 729171)) (node (lf 1675407238955417700) (lf 6051171642093026263048) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 1089541) (lf 8523849825) (lf 8781713103371979554824) (lf 1089541)) (node (lf 1368103) (lf 864793393975787578) (lf 8781713125362212110384) (lf 1368103)) (node (lf 35738356260913) (lf 774711502401011752) (lf 35738356260913) (lf 35738356260913)) (node (lf 1040479) (lf 14160461836) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3260711) (lf 127550328635404) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 1144052856904466556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1004396186532397094) (lf 7449927719) (lf 7449927719))) (node (node (lf 936845489248256136) (lf 3457359) (lf 93469226270762) (lf 936845489248256136)) (node (lf 62125695639569) (lf 954842293356625936) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434569) (lf 9298077849736501100602) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 116011630624824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1532059) (lf 864780748316999696) (lf 1071947978161717286) (lf 1532059)) (node (lf 1531963) (lf 9371900836136794882072) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1008918474234003532) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 936836692550746120) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 96767761055756) (lf 13221798021)) (node (lf 31338833174565) (lf 1008911880586788928) (lf 1044949469739221048) (lf 31338833174565)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 1004392886386851854) (lf 876645) (lf 876645))) (node (node (lf 9887797121270329483274) (lf 3227955) (lf 792721504877281294) (lf 9887797121270329483274)) (node (lf 59927477755949) (lf 7084306408210998558736) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 9371873825534146887724) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 1099000915765919782) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220755) (lf 3440993) (lf 8707610890496253411364) (lf 1220755)) (node (lf 864788446778294416) (lf 6862945483724127797272) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858317001) (lf 7600959383852160712768) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 129756532932668) (lf 16040911055) (lf 16040911055))) (node (node (lf 10551960982613777367054) (lf 878301993096364056) (lf 792726996932493354) (lf 10551960982613777367054)) (node (lf 855786745484361882) (lf 9371702681051725103134) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 9298167936022699835476) (lf 14564368585) (lf 14564368585)) (node (lf 16510681304) (lf 8560036922513145774088) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 1122313) (lf 3211535) (lf 91263491948556) (lf 1122313)) (node (lf 57728186064937) (lf 1008918477656555596) (lf 1099005860212703292) (lf 57728186064937)) (node (lf 125908377247941) (lf 9371864816135868874792) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891))) (node (node (lf 13892706443) (lf 3277117) (lf 855761998687207438) (lf 13892706443)) (node (lf 12819243179) (lf 6863008529720864587792) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114897932) (lf 9297996782744185028662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 1071972721200316458) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671562903) (lf 3195245) (lf 9002803831672416895012) (lf 10671562903)) (node (lf 16443023509) (lf 7379517368183718068248) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 8265096213702441074752) (lf 696403) (lf 696403)) (node (lf 7584194641) (lf 1062977070374420584) (lf 7584194641) (lf 7584194641))) (node (node (lf 106113677910161) (lf 864780749256523806) (lf 7674701312056231444522) (lf 106113677910161)) (node (lf 35738356244511) (lf 8264979101420431556638) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 950356287525617672) (lf 1810635) (lf 1810635)) (node (lf 16846250171) (lf 8707655911099364409352) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138821) (lf 8523800687) (lf 7231979435594699227144) (lf 1138821)) (node (lf 55528088969221) (lf 94568939651116) (lf 1062946276330930224) (lf 55528088969221)) (node (lf 12819325111) (lf 9371954882630858309662) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 116009482878988) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432581) (lf 3473695) (lf 1044931877552914444) (lf 84122371432581)) (node (lf 58827831877675) (lf 1135030262339436640) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874249) (lf 9371765739143089799212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 950356289404665892) (lf 15638241477) (lf 15638241477))) (node (node (lf 88520417992841) (lf 3457353) (lf 882786895388966932) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 7527172381168909221904) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 1144014369366868022) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623227781164) (lf 1098994319367241776) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 720660063086346376) (lf 3391869) (lf 8707908128071660404772) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 900803495874592792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 679959) (lf 9371900862525073948744) (lf 679959) (lf 679959)) (node (lf 16980549875) (lf 639585917903945736) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4630585349) (lf 8523620417) (lf 792711602964119564) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 1062947375842558002) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 7084369471799921393704) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 116011630624780) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3195179) (lf 936853181466918924) (lf 11476787339)) (node (lf 26941055131661) (lf 8264825971336519286800) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 7822320301741961707564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 116009617260582) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3375445) (lf 1062946279820984368) (lf 3422724115)) (node (lf 11216124826914660876304) (lf 9298167898639304491024) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 9298086856935755857978) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856897103) (lf 130856044576824) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805797013) (lf 954870333050617872) (lf 1044926379994873894) (lf 10805797013)) (node (lf 67624193466427) (lf 1134990677303492632) (lf 67624193466427) (lf 67624193466427)) (node (lf 2023623) (lf 1144026463994773580) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 6493992579054663139336) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 747687700647411724) (lf 2617368583)) (node (lf 26940786663433) (lf 1135012667535654947) (lf 1044939574134423612) (lf 26940786663433)) (node (lf 1614019) (lf 864783494948585512) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 950356287928270862) (lf 942183) (lf 942183))) (node (node (lf 17043571204107) (lf 3424567) (lf 8707601871202370748430) (lf 17043571204107)) (node (lf 59926403915789) (lf 8264898028930557345808) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9371900847131911159852) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 116009885696042) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295441557) (lf 3162467) (lf 765702100633337892) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 756688307798474776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858284177) (lf 9298059838636526469184) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584211053) (lf 1004410481794383934) (lf 7584211053) (lf 7584211053))) (node (node (lf 105014166282391) (lf 900827138058944536) (lf 9002803834970951778346) (lf 105014166282391)) (node (lf 1126002723126591642) (lf 774706004842872862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843417) (lf 9372081013107238862932) (lf 1843417) (lf 1843417)) (node (lf 8389615675) (lf 6494019600652427411464) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40133852209157) (lf 3408145) (lf 801734195516096524) (lf 40133852209157)) (node (lf 92919941079177) (lf 1135019269370642508) (lf 7674728344649111994430) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 954855487496159272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 116008409333780) (lf 1990819) (lf 1990819))) (node (node (lf 7600770206283894702214) (lf 3244351) (lf 1062927584633257998) (lf 7600770206283894702214)) (node (lf 11879637135) (lf 9371765723749927010320) (lf 11879637135) (lf 11879637135)) (node (lf 130306960662733) (lf 8265006136212335362102) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 1004400585250062384) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3342701) (lf 1044925280483213348) (lf 12282159251)) (node (lf 134152365310100) (lf 9371765728147973521432) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728659) (lf 1008911877164236864) (lf 1728659) (lf 1728659)) (node (lf 7583965233) (lf 639585914816921608) (lf 7583965233) (lf 7583965233))) (node (node (lf 12953329809) (lf 107212987826206) (lf 8707800044979138199594) (lf 12953329809)) (node (lf 69823350956063) (lf 7600923336363444011038) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 116007603994632) (lf 2056415) (lf 2056415)) (node (lf 8389566573) (lf 7674647250169005228040) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1138823) (lf 140204578824383) (lf 7674728314962298044424) (lf 1138823)) (node (lf 10773348921001831055364) (lf 864791194952532022) (lf 7674701315354766327856) (lf 10773348921001831055364)) (node (lf 140200551866527) (lf 6715389554328785485864) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353237) (lf 116009885581324) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261177481) (lf 3195173) (lf 855781789896425484) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 138549404860528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 8264979109117012951084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 122606552842276) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817679) (lf 3375437) (lf 1071938082557100052) (lf 114909770817679)) (node (lf 35737416605737) (lf 900799097828081680) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125265038) (lf 7822284280641524072506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590605) (lf 1004407182454145074) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 972865490711117960) (lf 3441023) (lf 792724797640802342) (lf 972865490711117960)) (node (lf 35737953558569) (lf 9298077831044803428376) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 1144024264971518024) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549861) (lf 8707502788712033533960) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 7584096321) (lf 1062927584632881164) (lf 2483200005)) (node (lf 15503532199) (lf 1144021520219095098) (lf 114354578489400) (lf 15503532199)) (node (lf 4362543153) (lf 9371765736944066543656) (lf 4362543153) (lf 4362543153)) (node (lf 123709890896033) (lf 127557509644300) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 909820593553129611) (lf 3326251) (lf 936856480001851404) (lf 909820593553129611)) (node (lf 59926403964965) (lf 6862900443329807499280) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 9371846803936382615596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1004407181648838694) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 127554087092284) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 9372080975723843518480) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 9371900854828492554298) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 116011227922492) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 120957017735316) (lf 107212048302096) (lf 8707718977986822127654) (lf 120957017735316)) (node (lf 94905178124558541550665754) (lf 6715371534432717832222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 9371900865823608832078) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 7674584199774221926408) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 90163980304396) (lf 11208302727)) (node (lf 57727112241161) (lf 1144019869408149568) (lf 1062957271447273532) (lf 57727112241161)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 122605076414478) (lf 1892581) (lf 1892581))) (node (node (lf 9961593089371192508422) (lf 3277113) (lf 7674611224670521081870) (lf 9961593089371192508422)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1135001672419770412) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 950363986388828202) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1745045) (lf 3342691) (lf 8707628904894762926116) (lf 1745045)) (node (lf 12282388627) (lf 7084324427007554584600) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 918839884616663104) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 950373883738456132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140627843104910) (lf 83570400190488) (lf 1062942977796014122) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 7084369466302363254814) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777817) (lf 1144052852273938544) (lf 1777817) (lf 1777817)) (node (lf 17114833147) (lf 7231889363602151653384) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 882798990016725004) (lf 40134926082057)) (node (lf 128104447402121) (lf 113262784806990) (lf 8560226106682844512324) (lf 128104447402121)) (node (lf 6912811079) (lf 9371954888128416448552) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 122606687879206) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3440961) (lf 8560145012202737745934) (lf 44531361898509)) (node (lf 16040468623) (lf 8264979093723850162192) (lf 16040468623) (lf 16040468623)) (node (lf 1062963875027697860) (lf 900819988549009462) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 116010288382000) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 882795691481989156) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 8264979098121896673304) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1144019866925006912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 792708304429219848) (lf 16846332147) (lf 16846332147))) (node (node (lf 123708011454617) (lf 878304193193394216) (lf 7674647272159237783600) (lf 123708011454617)) (node (lf 69823216672799) (lf 9371810767442782191646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 122604673794056) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 936823494652919816) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 8781587002582412951560) (lf 1335435)) (node (lf 15369314469) (lf 107214598438966) (lf 8707800048277673082928) (lf 15369314469)) (node (lf 17114325151) (lf 7527046293573482151976) (lf 17114325151) (lf 17114325151)) (node (lf 2072797) (lf 116010422517772) (lf 2072797) (lf 2072797))) (node (node (lf 7379454313395251101828) (lf 3326245) (lf 129749620293644) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 139646433361987) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 7379562415175108132908) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 1044957720103157796) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 3539277) (lf 1062939682751217700) (lf 114910844559497)) (node (lf 62126769446957) (lf 8265069165716397735952) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 9371810782835944980538) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598604) (lf 1071972721737187378) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3959676955) (lf 3342721) (lf 91263492096038) (lf 3959676955)) (node (lf 11511056563710617518104) (lf 9298086838244058185752) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023641) (lf 8265096220299510841420) (lf 2023641) (lf 2023641)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 81367887151116) (lf 11074084997)) (node (lf 15503515783) (lf 927847087293972544) (lf 134148203708472) (lf 15503515783)) (node (lf 12953567392) (lf 7600896320263237877800) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976714764448) (lf 130856849883148) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217707533) (lf 3309873) (lf 1062977062656868364) (lf 42334217707533)) (node (lf 33538393350181) (lf 9371657637358869921808) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291179273090748661770) (lf 9298077842039919706156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 1062965521677123622) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243006692703223812) (lf 3539291) (lf 747687701855387684) (lf 1243006692703223812)) (node (lf 106114751766697) (lf 7379409281792660979736) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 1135009369001164858) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 116012436029500) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302559) (lf 1144021517400522768) (lf 8707908129171172032550) (lf 1302559)) (node (lf 105015911276715) (lf 7600815249972386922526) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 1135020364117442638) (lf 6510288969) (lf 6510288969)) (node (lf 135256306680024) (lf 6494001586253917896712) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 1044925280483049484) (lf 13355835527)) (node (lf 31338833158153) (lf 109964249923656) (lf 1071971067906097212) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 9371846801737359360040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1004417075643023374) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3522875) (lf 7674638246268285353998) (lf 87420906365063)) (node (lf 129754184655018) (lf 8264916043329066860560) (lf 129754184655018) (lf 129754184655018)) (node (lf 100344827939109294114947140) (lf 7379535399074901999670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1004417077522071594) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691192343) (lf 3260777) (lf 7231916400593078714404) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 774702706307989528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 941365585509941392) (lf 8265069192104676802624) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856716849) (lf 1062965524495695952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805829777) (lf 1134996726496591896) (lf 1044928579018129450) (lf 10805829777)) (node (lf 1423205656064114732) (lf 9297978755151535980574) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 614427) (lf 1004392885984198664) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 7010555456314998652936) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 1071950177184858124) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 1008922877850550356) (lf 9003056057440805912656) (lf 128104984289417)) (node (lf 15503794375) (lf 6863008545114027376684) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 14161281080) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175837705) (lf 3227973) (lf 87970862825492) (lf 26939175837705)) (node (lf 12819193999) (lf 7379562399781945344016) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 927841586313281590) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 950367285326413872) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573011789929414664) (lf 3178869) (lf 1071946878650122276) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 918844282663174216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 882780298318807048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 1135014319756378152) (lf 936845484885475376) (lf 352291)) (node (lf 106115691405471) (lf 9298077834343338311710) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1004417075240370184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 1098953083654176776) (lf 1139548161054703836) (lf 1139548161054703836)))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa52427c84f12dd4bf64c588a08e53136c39452fba03a1da47f152f9908e22924abc655109e255a97bc6e105254bd638f92f38dd61bb42ff52ed800e4bb47f152f19142262c45c52ed9f024b7e05482af05213e9e45184b9931a22ba003c4b9000e0bb4808400789724b7c7d38006a5bf07fc47d4fa791f60f761d59004800f001c7cf92df097209b496b90171f4e40842b986851fee401421287f107ba1e36472884713061e327d3c4b9000e3e7c7fb83631f023fbc802812f07520dd4212834d118620fc47083d9057223ee1728fd8897312e480248ef825e0d3225cc8fb202212e481088ef07520d8c7f748ef9f8a23ec8088fa71fb23fdc212837903fa0bac174901f1f2a1a9c0278231114a211c47792eb90220fe2464c84911914b9e1b181a707953e9e7fb88fb202210947e281fd07563e0465cc0a905720f641488c1f9906238247dd00511f60b9c7ec82b91f0123ee96492e71f4e12e48108fc525be3fdc1b18fef06ee0ec4640840f192112e67e280071f3e4b7c10188fb0972406c13d869125ae089480b80270ae6307a3b9cc8310b512e680287f11fee19e40038f9f04aa1a943b986c7090e4bac3c68985109224044c1884711ca1b0c25c8fef0f0232e497652ef889e011c34e846ca5db4b7c976876120394bb634b87230dd21d5480f4cb9800e3e7c2668cb9202e112401c845e99734b7c101844f008e1a7423786150ec2407465c86670efa200c39052eb8ae215cc80b8981889e011c34e846e8ee74b7c7fb867906f2404425c8fef000e3e7c101895b1086238c4b389810f1a1e1c2b885730ca21dcc80b844f008e1a7423884cd200a32e480e870d05764b9e1738fd8997340141b98f8125920f741f083a705720d7c7ec801d0dde0a9a47dcfc5000e3e7c7fb88fb048609ec80d86790d4a32e42b88573202e113c023869d08de121c363895f1092235c96483a099733f1447d827b20363fdc33c8243200a4b241d088d3108626043f8878c91f7001c7cf92df1fee4b5c80b84490d0a00e42b98cb920361a9412a92e70f1a1fac97588a1107e23ec4ac845f0d86133437f872520394bae7fb82550d4a4ba60fe822aa5cf095435281fd12fe20fc450822a9973001c7cf92df25ae405c2b980390d22307e60f8f808b0b3e0480b8dfd203a13dc26d82d1197218642c24c83931622b260fd0050d0a112496487f10f1a260c4c288471092239448083e108be0b4415c84cd203a3f643778722897307f40038f9f25be3fdc097877506ee0d44461883f12fe12e496b90170d0a15cc3c444b99fee0ddc0fe8775000e3e7c0978351118a210c451824304f6406c352822a800f4b7c10180430972407434b822504f60d841b3901b200a3fbc81086790fe2001a27ec98d1189001e3ba8201000e3fda25ccf8109fa3f6402192df1fee0d841b390051fde408416887f704021dd433f8c1f25ae001e121826d04f63f1480d83770f0e25fc41f88a1118612e40038350983f3fbc37e92df1fee080c80b84f709b6307c112826d04f63f141bb8c830f620e442d087c4983f4b7c7fb8691043e406c60f825525c30b947e244fd81520af4970900489ef13f42f384f6a5cb4ac40dd52dfa5be405c34e82d9203a40147c082d31fb2088405486e105524b847cf88771fde0d8c810867f20421fdc7cf803101521b841548dfd25ca25b638680c912da218e4a08862a5cb113c266846d08e2171c971c6190b0121de018844f015207fc1d8812f052e22b441f885b10ee03240a084cd0ae211c2970c6e103fe0d841b38fef20420ec433f87f70eea0a5c456883f12fe1e1a96fcf8105a63f6405482d9203a1b840ff900505521a0426d803525be3fbc1d88297259f4b3c45652df806a11241b083631f3e40842b980c908be4b7642f92db930e23fa967c83f259d4b6605482bd01914b5e10180470d3a08927d3c43b1f4d4b564b492d3930e2262968c6f9016a0a9a967c85b0191254e42389530ca92b6e38588ad13162592394cf81062a3e5409380f515b51c9639286590e514b360ff804f04594b1e43692c5932a2222588cb11258e4b14299851d16412c4696692c5162e148458852cda59a35fc2918d84a59b14ec2978d7aa5974b2c9208429246d4b2e216843324994b2680284331fed4b1e2a085350a523672962cb19163a149c58752c3809a1a94116490f92fa243a0e9c62b0b9a156431e40df81be074a960c251048a3ee295fc62b2547173c31f41d38342074a252c62d2545126625284990b6938ae7158e2d0b694af61e792bb8fce1f9433941ab8356009225cc6a5045d12ce25c859d09654ae6227857b0d3211c295bc6790d8d4ad637986f10bfd4ace26385ff0de21462958c1a3034a0092957c5d503291b2e4c889308d931b2c32286c8a55b132428c52a18b9a18ac2a692a10bce18ea955c15303254aa6316847d0982151c28952a78fba4a9614d83cca54711f428b52a188fa18ac2a68512a53f1f8c40f529d8c56154c307863aa5373efc7ed82551fc94a660c2892b9112265443f41979122252c4cc418f832e16840c743c991fa263449543c7879217f41e352978e221c5c33952958e261c643395293835a0752948c7570ea2498a947c1a103a94a360b281c2a517407c80e87531fc54a260ff83ab05254a1e0fd8214a50b4a14019802d1efd4a1682d80291f69) (ReplayFast.packedGroup 6 0x864324834f0f170dd47fb43dd912a001c7db803303f619f410c43bf80c6090209fc0452571001e09f821b200a001c7f18ff708621e2c1df864d0c8e04fc138901b1306090c0038fe30eda221a1dfc13f0f1609c480d883f0d42407c80283bf07ba40423e0c7c10b3e1f2241fd005027e1e2c138901b1fee260c12180071fc610c441f8363204219e41df901107ba407c3ac8887865a1b0c3b2c8bd130e25721eec3070f150efe1df8fd907ba1d9241fc3bf1fb23fbc1d88765827e087c0038fe30f163fdc218827120360efc7ec81ff1306090c14988ad107e22e4470832d07b61d643b287eb203e4074421c6e90e411e2e1df8fc51fb207fc4c1813f04863fdc3c588871fde0ddc11588a3108622bc462900507624bb43288292910f04fc12183bf1fb207fc7e280070f163fdc443901106f208ac450883f11c23f8c215898306c60f749874887800e3fdc7f188870f160efc7e28fd9130604fc121900506c6408497d901d0dc21fdc98c883f11c20f8297dcdff040604fc00382890d224c5435586e925f61c8498d93130e454c6e2fc87d9102e19cc3a584510616144a98ad01f000e3f8c1df8ff7027e4c544c182431fb23f143c586e5263220fc45c930aa63307fc45088ad045a4c5e0028294a62b001c21b8fe2a6171d74196485d931a21723c5d0051f8a1a9c80f864d077e3f640ff89830f160a4c14a83dd01564c2c808478b800e3f8c7fb84310f1604fc12188ad107e23441d0478b877e3fdc3268fc50d4e407c1bc90111fb207fc4c1878b107e22b414a80ab26154c4e30d88028f173fdc7e283771fde40141b1902111c2001c7f1843113061e2a988d01f26170c2c7ca530587624012945c8b125f24b3256bc6e5203d238e47083d8907b20f400543bf800e3f8c7fb83bf110f10c480243bfa6164044443930b20224bec7fb8983027e090c0038fe304062b5c1bb8fef077e0d8c8029021260a0a9c18086dd0dde4074945867f0fee238a982cff703fa260c09f8243000e3f8c0578f811f2a03d419592f112d52b5e985901125f6260c0038fe3260a02bc7c081271f2a03d456c840315ad4c160fe930b20223fdc4c1813f0486001c7f1830105fe3e544b588a1107e22e4470832d260a4a2a985cff7027e090c985883f11424c444b48fc4a6230bec7c0813f04e2406c97d8983000e3f8c7ca812701ea2b8417e8759203d4c3e80290210fe20f6a985c8b92616260c09f8243000e3f8c0578f811f2a4c3607a832aa617238445c8983027e090c0038fe3260a4c2c37a928b06594c2e47092fb1306080c1539309874e0f648025305827e087c97d82030dde0a9c39087eb13060e9c1ed9004a5f7086c09f52ed83fa0ddc1a7496b92d2013c808896b04594b8e450898b11720caa420c84100154b3e34b8720930b07f4115822d06f6013c80882ff1f29260e003880990123f8a4b5c6a70602407a4b4c1fd06f208ac11486a7009e407c1818f9491871d64361488785f23f1243cc98712d12186978833090a31124342857308bd21262e38580827f001c7f1813f10133e0416290049003262c461478d830a1c3e4288886827f04fc7fb464b918e261c4584585900217a4404413fa00a04fc81080071fc610c47c085850e1e191c3258685202e4b5c16b8fd901520a54456883f11c24014810878b8fe20f82387d005027e40843f8870e80bf017c2da470f8b0a1a5c7c080071fc64014218813f20421c3c3c6887905ae0d847ec8f9f03fe02a401883e111c22394473883f108e2124456898310c20a540648651099a1e2c2b88573202e11c622784708f1b001c7f19005086204fc81080470086405c7cf85730f1a0f82387c13f1fde1c3c43c804306d91c3e1008585000e3f8c802843105ae4bb47ec45858e1e011c22780071fc64014218813f204240743fb8585044619fc4b584cd08e24bbc2b885c7130a0d847f78775259e1e2a4c2cdfd25c525ae0038fe3200a10c409f9021203a1fdc33f83e111ca239c4238849130625ac38686510f0d1c3e0038fe3200a10c409f9021203a1fdc2c282230cfe3e0480b8449006a136c97d8f9f06c23fbc3ba930508b6121c4c2884912d61c3c3b2928b20364c1e35586da930b405c7c0901d027e408433f80071fc6401421887f725f63e7c1b08fef0eea2612982c13f2042401480e87f70cfe24044248985930a1e1a981c97513094bee26d803508921fdc33f857307c2117c96d88e48b0b401409f902125ae21e480b80431f3e15cc2c252ed87624bb460f83daa59f260c56dc84711ca0f82471c709065a4bfc4b34879800e3f8c10182250d221a5c80d901d0eca099c61347298dc207fc05484db15b504fe80292cf000e1ca416b92fb1f024c0c0038fe306ce0d8c7cf8ff71fde00c42188201025e0f6447088e311ca20fc4218847118622ec43c88ef065a0e6c09f5303a59e3e040038fe306c63fdc7f784310752404417f82f91f2a049c7e280f5049a0ddc5618403158d4c0642e92ff931a22ea394d2cf0d36001c7f1820325ae08941b38363001e009c7cf8ff71fde10c497f8f81202e001c7f18203074e0ea415390110dde0bfc80e84f70e514bfe100812f07b22384472883f108e230c43c88ef027e0dd41cd901118320ff460d52cf800e3f8c7ec81ff06c63fdc7f790051f0210c41d88cb895b72b6c14a496fa59e)) (q (ReplayFast.packedGroup 6 0x1f260038fb703f61e2c7e2864d00c63fbc107901106f61b947ec82e91f2a013c11888a3131a2314328834e8f170b941788ad71fb10866107901100c63fbc10c878b041e40440318fef000e3edc0fd88ad203e0bac17882f71fb23f147ca83b5009e02ac14c88b1130e22943e48228915b193c107901100c63fbc0038fb703f61a9c7e282e505de3f647ca83b501560a6445889871133231c1a743dd914a261c4b983dc9013083c80880631fde0dd499a842d1fb20ed41fc43dd90221d3c39a422b90221d5439a42199306001c7db9005263e018c7f780071f6e083c80883a903f6086444a898b114222b414983dd1fb23f14174837b263a3e52107c0071f6e08ac7ec9323041d08ae11580071f6e0b9c17c8fe3048a3f12107c22b000e3edc0fd820f130e22c447d8fe3048a3f1418383052635083e1078899000e3edc0fd895c841f231c0318fef000e3edc0fd8649041e3e7c097930506a5083e0038fb70d0e408434490170456083c32381fb008a4ae42668f81015225ba115c0071f6e07ec1158fc505da0be418383051fc63f6480f8f9505564b24458898711324cfa115c80904563f640038fb7267e4d0444a8f9513160c2c98c901e901308ac7ec800726463eda115c0631fde001c7db82e706023f8c80f86a7130a22844c5889525f64cfa031c0071f6e07ec7fb80631fc609644048b55112a262c45092e11f8a08ac80889691fb20bfc4b58f9492d308ac80892e11f8a20245aa889513163fdc0038fb700c63f8c12c931926824c42115d2e11f8a20245aa8895131622b44508ff7000e3edc0318fe304b207ec1bc8969045608a47ec864d262d4bae2e987c2a5c34b84808880916aa22544c588ad000e3edc0fd82f9060e0c1498d8fd89013018c40452e19fee018c7f1842b25d63f6417d8f951f023fdc0038fb700c63f8c12c92e0a5d73fdc0318fe30856001c7db825905562d5444b898d11760cb419592eb06123e5407a8f80a5d73f8c3ae901ea5c30b0407a8b55065637fe97f88969bfb0de4353933696ab3fdc0038fb700c63f8c12c933e80c74014990806291e302cc2ff406380c60b9c7ec88f1267e22544c588ad00c623ee17a8ad7000e3edc0fd82f3268d23c60318ff7000e3edc12382ed1f8920fe349880280c74d24031477b91e225d445943dd85ca4a247ec406380c6108c3bd83a707ba401441f933e87bb0e9c7fb80071f6e091c7e282e51fb22d54456898b11c20f72423c5d30b690f76211930880c740441ee8ff70412001c7db8dfd1bfe211c47d9005084a320460d839b06f209845ab8fc52036175c358824105e2018c030901f0b6a1eb44088cac96ab3fdc0038fb703f6091c7e282ef1f2a02ac14848fb86aa1dea423c77b074e001c7db81fb04864d147ec8b551f8a23ec4234b5584864d147ec877b074e001c7db81fb04ea406c33e82f1261e407a3bdd01107ba3fdc3bd8243200a1094990933f112a262c450833919220eac9a1477b8ef640441ee8ff7000e3edc0fd934b048e4b847e28fd905de3e540559005084a4c841d58b5505220e6c45782f1131a407c47692eaa69740441ee934b1fb2401499083ab18314d2e9a29349a642401247dc98b112a4cfa3bdd011200a4c8447d877b1fb24d14970cff7000e3edc12392e08ef74c847fb842507ba001c7db81fb1bfa37fc1d58c19048e09847e2901b0d620bbc7ca80ab05220bc4457901f131a23b43bd837325d51dee10482410032018c030835f0bae1dec2da48fb867240149908ff7202210941ee8c9107563f6447d8243268b4cfc44a898b11424d1247dcff707ba4c8421280071f6e306c6488247075623ec7e2495d92ba08629a3d33d1f290e7e216839ea68b4cd47fb5343a66a3f6298cc6e526314c6e80f8f9525931b9499e43dda6363f141778f9525923f64055931b1f8a401417683dca67f001c7db81fb267d0f7615480071f6e07ec80883ab052222b44c583dd1f014c6e9648fd905523fdc0038fb7048e4c6c1798f952683013c0fd9341045a19143268213265e4cf29a0c1fb1142228c4c5898d112a22bc109864726794c6e0038fb7048e0aa40fd901106f2401498d898b112a4cfe4c1821095b72b6c44c48e792ea239a99ec0ab05294c663539318a67718342c053398ba61b643e252c99f02401415482d5203a1fcc0038fb703f61a0c0199005043222644c388e525920f8299bc1fb048e08aa99ac0071f6e0b941738fc52022091c4b453338c3e200a998c61710054c6e45088ad26354a260038fb7056607ec9448291203e02ac17b8f94a65f320c44a49039282240a996d2fd11294cae0fd8218a65322644c388e507bd4c9e23f84b6a64b092c7e25323856a3e02990c0071f6e4c7e1658f80a63b013c118531b87560a4c148864d000a08c298ac0a901911176224857308b94c3e37282931162261c44c8212a5131b9494452fb85823e024c1c0071f6e25760198f80910f029c07a80c0908f22b4450829305221934002822c907f22644c388e507b10f7605480071f6e00cc0fd889507ba0a54323821887bb22540038fb7006607ec4588847118e0f747e282110f93091c7fb43dd912a001c7db803320220f7480d87c91fde1ac410280071f6e07ec6fe8dff0432084433a86870d12090c81090170db61eec24c838900c209023e4c895000e3edc01981fb076a) (q (ReplayFast.packedGroup 6 0x57c2e08623030a2ed4429532382ba4c8a9d0c7d7105632b29cfc11d014523ee3db88fa811f18642b48157011d4e7635e8496a73723744455399893a16d29cbc39b02be25a247fc7ad104a32b243cc70b10f223fa9cac7810f814e4e34886da892324c424853918c1e152427947ff8f7e1ffc35e86fd0ee14e3e314815d03854e364418184a7174e0c64553898fb61f64339490d931224329c3c67311a61eac3df53858b860612463c987118d4e0e3d893818f361f0a9bfc7b10f8d4df63cd87c082a7172c0a945778ace15da2bec57d262e1194391537b8dd24d1a9bcc475092930862e48c20a6134c242c2537784060daa9bac7c70d5e16d29b9c7ad0f854a36314936f251a32b41f19354a6d70dac9b5836ca6e31eb4656484b8016250442541538f4a054a9b7c62907ee4a32208c62f08214db62b381390af14dae0218224a6d3243c4425367821a21d647c8874a6cb220c4385363a04a3ef41258fcaa6c32654490535f8fba4d763cd880296b30c941918ae0830f22b40518fdb00e201d45ac417d830e162c0be535b910623da610c56918414c5e2b4931692f725f44bd53598b4216cc3e1535784923f6a9aac62f0f5a2072424c5690c2e1e944244c218f3230820a9c5690c2e054a94dd19d04d64a6a9a9c56902a505660aa8024829305640a4438d8b6216bc1c7438b871616cc1c653318c5e4cc29a8c5e90bd60f2a047c7a50b010216047808500494d3e31787d70f72101c40e48dd932223729a6c56708ae15d2466c99511994d2e39f9346a69311d449bc995126e165a9a3c7b30f6e19ca493c97d124d4cc63eb881ca52701cc0c24c2b8f4a4cc2613c631082e4a4a0a9c1530b0110160d08404984b15b42ff4c198d621b6a456cc190d7230944568c2b1056309a9a2c7d910054d0e3d887c2a67f164c0bf533b80e605fa611c5bf0a7e18d2610c6170b01307607192a8983715a499d489391f2224a60ccc1b115a30ac4168c26982f17f440148cf9312233a5dac947110726244414b458f5e1eac339414982920092560c61f12d71f7440148ad92d618bc3d688ad1836252c60c87c30b42175c2e485cf0ba62d146118c25183a1804311933f182e214c4a18995111207840f78bb51582067c0ae81c318420f8c4104c178c464cdc60b8bb5033e05740e18fd910a54cfe29e8c26982f4cdc5da862f07c60fc441084432042305a99bc62f081a07542fe881ca66b18bc206928e9fb33f6444453238b82188c0cf892b03854c863f087df0ce54c7e2b687df0efd4c7631787e3082e208a98dc5690c2a160298cc5690b014c5e230857ca62318742a584c109e94ae63458720985315a42be48ad92d64ae4456933318514ae63d692b8a61f07c431f53098c364c163748674a5ff1f5c401492b92560602240c15d15ad029624085b48147028c00680a4a5f71f5c970c61110054ae63eb8c2912d620d43e185cf18494a8e35592898d161b6a810c2f10725407635e87c69f8b1cfc3a2867292d71e6c614896b115a306a7c0c7930f3e19ca4b5cf8112d630ac3d6862f1296306480e882107c610342038bb5182e18a40cf928d11121ae40f581ef132a30945a28fc5158140767c0901d03c22ed280ec96b1856252c60c8f810c521ae40f581ef184a2d14560815d184222244ca8fc59286309c2a18853106218047e24c21833e18a40e080d30e9230827c0c96b185618bc80e8f811849407e1aa83c6a03b1e6c6148831184d405e30f88049fdf0d541e54fe38bae06427ecc99512851016318840502e6075206fc17101bd3f166118799185125be0f68f9492d725bc4b58fc492d316f42b3896892d71ae44b58c248d7318ac2e786b8932726544c9498386aa0e3a35cc1f31305104620886b89f8b20a460d48c58c5623127cfc62b13053e563158f818c264a8a5aac47d096d263e4c8898e95af18a41f3819f0385261619e84429307184c31f493192622644485496f8f3630a24b5c79b104e30a24b4c5790302257649889911101252e3f187ad0c5e100440e48c58b9e231247dc6ab103523b6069810a8f3b15a43ce92b50ce5234e3c787970ce522464a58890918b184431f48af9112265447a48ad9066309a452c7ad11431e8444cc5c90f85214e2e08634842b00ec10a480980fa22844c588528d731f8c3dc881c877f19e43614219840a1ae41df420f800e3edc10c8fe325f63fdc107901104323f8c802842700c63fbc0038fb706ea096499f8897131a234c1d047c9900222523c5c20f2022018c4568fee8ceb1a2c3914219841e40440318fef000e3edc0fd878b043219d43228683203a1f2417482e505aa1bbc7ca8fc50e420dec02787eb04623e0480288a105960ea4214898b11c20f6a3e4c78b0432083c80880631fde001c7db8fd9076a1f247ca82ef1f8a22641bd88b1130e202244cc20f2022018c7f783b5000e3edc3c581fb26460a4a404c64903f622623e4c20f2022018c7f78fd9076a1f2480f80071f6e1e2c0fd80ab053222c44578987131a3fdc45288ed102220223e4c78b04321914107901100c63fbc0038fb703f60bac17882f71fb23f147ca83b506f6013c05582311f4e0a623c5c20f2022018c7f780071f6e07ec326878b1f8a0dec3e4901f05d60bdc7ec8f95076a013c11888a3131a22bc94490048f93018c7f7820f20221f24456c3a92009) (ReplayFast.packedGroup 6 0x4efc9f98ca111fe4f7c50286370c5632a428d8ad90b7a181c0c38c9f00e6115c65185a50f4e1ec43d68c81195a0fdc6538c91033e1f44946888d112224344cc84970eaa204a653c1a70fba4fa2651cb57277e2b6403985bd27be18e428d93ea830f4fcc6508b5702ba4f7c50286391952146c9df8ad9030e153436c8ca30f8e12f406987b10f5a320465683f70e62329a9f9ca0503c64f7c5028553193e1524651847516ae170c9df8ad900e623fc28d8bc902ba034c9ed890d092a1af49be53f180a602729f7c15d27db034c4be48ff940a078c47f53a1882e2632655c7a10f8526363f1881c91ff4e8465593df140a32a45e488ff19461524650860b104a32b43d6898d19422d5c64f85c3277e2b6403993df0c72146c22b93eb8f8e1af40b787810f8523fe5ab815d2742327c2e193bf15b201cc65593df140a18e4654851b08ea034c9ed88ff121a407424a53a1830e1b649ef8a05195632a431c88ff0f8d4dc640e881b07c61cac653c1c70a12281e493888e814b016c0524a0599524f7c9df8ca703f218c40d089870c3e4dc42b18565098228142cc93a10bfd281630f8187140a281c3cd87c10f861b3c36a85a5271217fa9f4c805100617fc34986ed0e454f9e3ed85850d2a1c8a9b6c78126d94f9665c84b4a7c725740be53e188324bda9e5c61127954f7e9ec93a89263115427a416f892e24c42ba413782de04da9eec59727b72234492897ca7b3184c9e553d78b9230843cc8139185205fc22a859309254f562e3808ea7a711f428953d1a712200a9b8c5d3030e1b646538ca910564dc43e353cf8d261c829e6c4c30bfd1e760ba879ca797173c31d53c9827206ea5dac0970ba61b645da53c78c3a4b929e2c4570aee137c9e1c91912654f0620f8fe68923181c22b84910aed4efe9d493bd8b9e258e3098962a77705b401253b98c3e06f2960c5d30db24b0425a53b7816e009209bc357026d4ed649e86c2930f261c65453b3898214429d8c6130c814ebe2ef8506a74705b409b533d8fae207a031c063000e0daa99ac5cd0c754c7e347846ca61f25740bf52f784660e4a3d2c61902ae1e9460b81baa5bf1f5c40d52c386aa0e2a960c5af0f894a36946936f0fae32b2959c6d90f8132e62d787c6984701142364b5984660e2a4cfc4e90bfd2656307863a93231a3c234498d8b0232924c4c5c91311214e1cd8852931701642da49898c1a18ea4c3ccab1062329a3cec16f00491e463c8879c92fb18949d1457d8ad215f24bbc1ff197108ae350822a8e530af439449758c5a4aca4b8c31716b1259e3118c22842b1a2410a49638c564c3a4aac1fd267923be12792c084030804477495184ae4b0a4a7c1ff25bd23e60ff92f6838b18a40e2422983fa08a21a8c20106a10d3e100834e86a708041a9434d84020d32116c1fd045908c60fe8230852b07fc14a429183fe0a4214bc1ff052d0a4e0ff8292853307fc14c445b8892116a22fc44908bd084e0fd82128a0f189428345798ace15e22bac5670ae9072631481c8838318a40e041c78c52071a409c6271025142e312850a8a131894284421783f6085a108c1fb0421237e47c88de908b261c4224855930e215246ac98711a924564c689149083263442048fd931a23f244bc98d112d24764c68966923325f448e487392fa21ca2cbc9890b2d24264c889089227264448c4907932a244a46dc99511b523ce4798906909b23cc426494191e6267a49fc8f312ed24f64798962920b23cc482447b928211ea435c94110d5215e4a0885691af25d446b487b92ea21ea32ac98b0ca920f64c5883c9277262c4b84655929e195249cc9550ca924564a886548bc324fc2f0491392761782484c93d0bc1165e49c8596897f244c25f4907922a12fa23dc90708f52136484847a801721340054845908a002a98bc6a5045f07f411752d182ca070e31481c2a593170431ac6230c6918562e38615262d23ee31788faa55b175c9bf529f83c24cd2428c03910a14a760ff92c881bf18c406f528f8c5a4ab2234c44f08d111be227846e8eff15b43bf41378ade04da112c2030449090610282408c8318ac320463f8c5618fa31ec62b0c7918ee315863a8aff15a42bf45838ad2160a265c453099511ae227846a88db113c23645138c5a144a321c62b0c850a9e10382a68a2b18b428a45118c5a144228bc62d0a2d14663168518904718bc411481b8c5e206a40fc62f103d3ede0038fb686bf08241af41d98c6207627f4c631251d075631881d483af18c40eb481d8c5e2072410c62f104110160f084049fcf1f5c9aa47b38f664c7a490c20725a122262e6929c830f4ea45ab86130c56173c31f81e317920574456930f15b201c431d8ca9068e0c9c4448c9f01461afc7f28187073632049c187b10f861a3436d86610d561c847f4874f1fcd061e45686130c56173c9878ad919520c9c5ab8071068e18ec31f81e3179205740c388898c52146c315929d0a9a328465184bd01a6042c4368995111224840e081c70a12067c1f1872b1022324494f8caca75b010427a53ab9f021f020edc63103b54ea66538ca9106220ac6558cad25ff187c3cd92fe8b0317242c053a78c3e174c3cd87c30f82200c3d786d32711160630c856902ae16029d2c5e90bfa06ea0dac61d03694e8e0e085df0a0d2ed623e854f096d16063d0858090a7)))) (q (q (ReplayFast.packedGroup 6 0x1ab42da542fa85e144aa20c6010af150f62dc85bd0b762e32a17c30b0a2132de3468cb6a84b151c27a418182be0602a0dc4570aed4e2e05f90a8a18f02ac1485029897222ea7c2d0291f0a03fc8634c87990e12ba9a7cfd9282d4b3e038810a999302bc0124cb78d161612657c6d9196d32563eb87ad1006206c30d8ca893331bbc9674411830e07cc20848d5940e142a448c5e70c751046208818711aa33445af8891199607bc0f08601269e0dcc5708bcf19b24dec64c8ca3258a250c4b38cb30ba64e2a448cb5b25fe33445af8ccb03c22f3c0f7937b02ba18042b3862315c233646458c990f521f441fb8ca3033e222c44692c5112224242cb8943133212ec23994171026146c296872b0a22330a643c04108e1321622985fe91ab104446a8b5e95bb01d408549c3880610f246ac8d50822334420889c2938b0ff421e49c399b2209c66b48d5830e07845ad841111aa101c4e18bcf19961eb40f78ae119a2271429f8cb2938b505c0ae8947110632cc039817f027232124e1c5d3141e2844a1748d5830e078420888d5179e061c4a589c5199a332456e8caf190e325430289c3277d27160c381ef15c227146455419881610f2a0bc6010c6927160c3894b138931fe3008966938b326466b8cd119664efc30489c3a58a250c4b348d583de07845ad8ae1179e322c0ae85d312961eb43e38c990db24efc456888d00e20e6c9c64411830e07cc20846d7887a0ce40514411830e2d6c4e1841118fe2d746649417196207845e689c5030e32249a78cd502ba150403987eb0dae325c651819f07ea1f44445888d111e2374486888310e605fc0c28139027a1e6c1b687c106921af41db849711aa0f824e2c07303c22f340ae861f141628344e28cd526be325c651888d110606141cd88ad0f361f0440186d527ff1b3c9c44c7f8822270c0c38c7f269e4ffc2088187138631fc9a794191056333aa0cc1870822270c63f934f16b618044159425196e50640398967128e220ca0d48d588ae2352a0dc61f02ba05fc09c81bb0bfa4d7263fcb5b18fd4ffe4158b6298ff20ac9bd92ff284a32dc6678c9d191e14f430093ff277d10464e18b5b030e10445068b5d1416334ca0b8cb103c201cc5e6882519aa31fc3d68c89080e50bc21e88210b4240829d4c6d50f8131fe0ae87ad1296325c9df888d110605fc09c840b190910464e18b5b030e506c2cf93a9106220ac3008b61196a336c29e81e103de252c31a8bd115c6250c9629361082231fa649c45724a532169d2881c98ff05749f68c9318fe32140cf938f07c650f2649d3bf192650fe205943d8e922082a0dc9c316b6061c9d488311056180465a8cdb0a7a07844a5863528362f4464d8943191a4b149df542f8f6250baa1dc6ab264150be20388e9903a20849b987c70fc21f7c355868d0ce5235647288e911aa218ca1783a0a837101c3dc87c70f862084355868d28661b6a998d32110354b461f8819f12864b1496849c38ba6270a4c1c5a10b3e0fec4c149c396b6061ca0d89c316ba3324a0b81e10c3e2f344e28cd526624e0c644533182ba18a42b387a907ee4d7c64b8ca30fa2223444788910b2e21cc4cc847310261cac3ad875d0e6233043cd88030b0a17e43ed85190a2203342a3810b0e46019c3698695096927165058a0d2661270e41593832876270c4e28b632663102c998543b96b64dec97f8ccf283250946478c9d0c02150c0cf83f10c6a3f649c7537b8c3e4d7a36bc3fb034e1f747f746d18da21b5c3395331a8721f5c30f88050d264cc49bd881ea8731f5c99954378dd219caa0dcb5b030e506c6698a13142a20ac66d87ad0f8e1b34369932108162072a0dc831104a28345ae8a0b282e33540f087ad12962f343e38c9702ba1b6436686d3033e22b4a0d807119120fc41cd929925a150d61f19433867210f2208c15d080e1ee420888211936067c0e080d30e9233129e3c00f278d50c696e845aa85f0c9c038810b021a029c064530f81a64c3c284542d8db21f1aa15c6d9115950a60e09427833206eaa12c1e117a5508e2ef84e4a8430a8c1e6541f81a60702a0ec61d0bfd506e20393211039328e0cf8ca2a83307bc5724b5ba8322d6c2e08cc8a83316f42dc8b5ca82f07bc56f53a9999a20c4664485380e2214a7cfc0710c0a214a56ec1ef15b9061e9d481870ba23e7c0c381ed275150563a1873d0ce5504e34a846ca8231f3c48353dfa7be0702a07c69908d150363f18822a81711f428854098f561dfaa03c5fb09f1501606981c481c30384012540388de1a5427c540183b6039607280e900494fb623a93eca7ff3f6431a53fd8fae4fee3d6881aa7f31b5433953f78bae064a9fac69d08e14fce29c8634a7d7249c4a453e7a7ce15e29f4c57727cf1b2c4a28634a7bf164c28353db829a063a9dfc3f1276b067c968533f8e62142c2848593261f177c0e0528d88fa1582656c7450e7e234a654c6e90e45329e3ee8804994b16bc28c4987883a07520c3c187130e23149d44ca387ea4e3a650c61f0371327e0ae80d302fe324644193da9903184c0dc4b5788ea034c5ab93da97934c3c2bc4987830e3e544c34b57921a125256cc497092a15cc99f4a058b9a18fa47fc593030923662fc84fa8c6f4ed446c4187940a078c9f988ff27be281431c8637030e32943cc8c2927ce200a0c3cb571792) (q (ReplayFast.packedGroup 6 0xfd45db54efa9de3872a78c1fb055208541088213005a00dc33e86871c7238c46ee8e0b2616390aa77c62f0c620ccc19a8e191c520eaca75cc391772538e1f78c44a61715eca6152ab809e08b271ec0d51c213886317862b1aee35d44138d6e98871aac316862f187f1ba43a54c3d886a4c2a5e0c6a7045925ce38a8672872b013c352822c81ab0aa42d5862f0b5a18c410d8e0d18860b5ca71839517822f1c06a8e3f06020bf471683f1072630da06ac62f0c5a31b43188bc71c7a38a436f875301aa385417c82fb1c5a38241d480d30a06388456a8e35023a53ba06ac62f0c5a31b43188bc70d4e1cd44b9893b25f222e411692e9065e03549554bc18552086c62194e305ae38f41ca8bc10b5216ac2d6859b07ea38ac17f82f90602382470a8e3f009e1a9c11686df0ea622aca68893f01a61cda1cacc43043618ac1ca829b18810e5662194e305ae383410d82a9053638f461e8c3f29de30fc6ee839501e2045c704804b29d60be41808e151c7e1a9c3a994d0a9d718bc6228631177216ac2d68e2d07ee0e3c61643958c5e31143188bb90b5616b456280f91c120bec17f83951c5a0fdc6164c3f8c5a18c408e8ac529d6382405794e4987b18b461f85ed0bc638d427c8c3c9887383410d85f10bde18bc3188e191886019c71494f502720d840c583cf1c4253c41d88bb9188a2d1c0ae85c102fe221443994f7158a20bc0f78c38a9ef18b461f94eb0a5a041aa7ac5f10bc606eaa79c52d0a8631aa621ce19043617c42f785ab0b3638a4a7a94f306c20f3c71083b12702310aa79ce2529e637742f785ad0bc6166c705819302f6200c5a854f5a9e6390c3f88e28a9e738a46ee8e190be217bc2d6859b06c60d9c0c98e25079e3884705817b07622d1aa77ce291c7a37742f785ad0bc6166c1b083631c16201c721819329de3892a78ce291c3217c42f7862b079e38841d88c40987b147c61e54ef8fee05ec5a854ed92862f12a0bc40307254aae317862b18ee18b4636852d0b5a166c9df888f258a21cc4a1810700ce2f1463894170b824aac5a954178c5e18ac63b862d18da14b42f785e30c6a18144028c7c978b16e4a0b4bc18c6218ac5e0862f178e17bc2f18827100a2f12a75c62d0c622ee40698c3ea9d31b14a73c93d1155539602980eea9c70b4c70e54e18b5216ac2d6859b1c3a38fc17a8e2aa05302ac814832aa9bf05340d954dd8066084274fce9f1e563bcc12e8e92a9b7175c3e34e9f9d3e3c141308e909d3f09641338e9ea9b3174c2eb80a0a9af00d422d94d5a5ba030a980c0a926014a1e0199286a9a7128c97753018dca0cbc814d0290529031619793010189534619792f1045921664828858a99f07ac0d954cba99635fc2928d9c9af714dc6bd54cd8a42149c6be4d7b8a5614f46bd54cb8a3e14c46c254c98dd21c7aa63c5110a32044c2b254c58b92185c3cc8c28a987129c347804108dd530634586930f7d04c609880ad004952fe2c485930c6a3f640e154bd8c3a06eaa5dd08722ba0b3c90754b98daa1f12976c77525d952de020868f094e11b2a5ac6ef0d2e0b5c39154b3823a13d2a58c1eb087d053e0a7857ea95f52bc8b7914504a63ee2a57d4af048e097c7e354af9ff209248d1513d8b5e167c89e54ad8d2a1a642c2513d896a12bc08e85609f7f3efc12e825104d23eaa7dfd13d04c6092c7df513da27a3ebaa55d1670596424aa54d4a922f6429c160920ca95352a484782bf20bd52a616582c522c5529ea539179056a4292a53c2b905664172a52d1dd20f20b2c8a954a386e25286099835ea9075284a419073056e415aa41c2bd29055286854917d056a4782a4fd49f05720b2c8ab549fa0fa0acc830549d857a4972a4dc24b04a24572a4cc7d7202d525ea4b949923d60ae4859549985760b4483a5497a4a2476415e90a0a92b062c04d54938ed61b12a48c33f08791c1e3b086770e0d4f9e2dc93e6a3d347a41da83a923bd47a692783b123d1523e086948d90ea25320eac1e503a9522e9df934f8b724d3aa44c5490c75521e82282b3208552168bc90a50582482aa41c2cf229d44f612b913ca9030784a36547f8a1251f62ec86348f6f078422046a3903e20843db932088f7112c351847b12c21b12a3dc619185151e60d381ba8bbb223c493888d0c52034c23a85970bba141aa3bc1a7037151d694a8804a8e717a42f583cca8e308dc35d546f89920092a36c1a1037106ae345828482e305b40ec81d702e206aa0ded347104102460d281a30122021c01241b3836617ac0de546ba6424d2e40e934b103d51a649e889ea8cf06b40eb53a388b623f44334fe9868a518a0d4c1a9274505b60b68fe8a8cb06840db546383de1102a30cdbd01a62cc2a2fc85712c151762878560a8b712f4284545985360f1aa2bc5f9103d4eee0b893baa8a3183ca2854558b3e168499b5453881a20729a4c625269151462ab8640a89f199c39148d591aa072264fc475193d5136969885ea88b511469e5447a88e513ca2691c7059641b2a27c2ab05820afc839544d85660ad48435447a88e457482982b92295511ea239051058a453aa25c2ab05860afc8f0544985660adc9075447855e0ab482b51cfa426424c15c91cea88b0fc4607492b82ba24ac9c753c5808a11c2248c607097a12443b093c4993f01cc64f44a98952126c2da54438d5e) (ReplayFast.packedGroup 6 0x39b67918e6d1cae3b4478a864b825e4a741d8864b06993ac675e8eb104a23caa75ec24d04ce3af273ecf2504ce3d42042c0852a2d398e7318e7ca9ff199411f8024a9d71ac412054e18bde17c414d83cf29ea53461b082daa683015c029830e812f17c42f783e3254a025c7b483e30be216ac2d685e3261a0e4c1c7820504760d5c0dd836102aa009414e82da810b17c42f68084a61b18bc3188a2b14b20fd44f44fef957e0f9c57e4f6d81a639127b4c62f0c6254947b494f11c7b38f45fb4f69aa4a18bc3188bd719ea3cd61fa8cdc9e133a2c7798e91048e3aaa745cf091d1609647584f09849a091474947298d021ca2763ceb71bf23b06358805704813a8e37082949d371a0c9954e679cda09347334e759ed2099c7984c1f983e0f7a1edd29d1166239c1ed83ab07623bf41c18eee9cc739dc1268e809c8f16ac2d683929c433cd41268ec69c0338847238e009c4309a41328f2a9c171fac317862b1cc6382c71088351ba5382e317862b1066382a731c7eb104a20a47104e4784ce09a46f94e3f8be217bc7f74e0b906235ca6ffc0f301810d06079804b00f1021e19a843c806f021c19a803705b60cae2f885ab0bc6166c0dd80d586ce1f0a01bc087066a108c01b82a9053a0354705821b06560bfc17c83011bfe3a447288eab06823c32195c32b1df9382e06a829d010e0cd401b82a91c1638fc7488efd29fe537271fc4231bfe0cae31686311d32537444b88bb261a0cac72e80f101fe03bc0298df89bff108c17f82f9060237fc3ae8e3f065a3a2c45e92d329b937fe7518e6529ba37fc9864e3f8eba0cb445e92d325f25374a7e8e469c1703540438335084600dc15482d7087a0bfc17c83010bde178c4028e0b1df63c3478487f30e9e31e2705c5e30bde20147058e631eda3b0407a804f0eba1a9ca684e0b8ed20cb445e92f918f21fcc7058e5b29fa3772213c5e30b360d841b1931881ab021c19a83e30879021e04384270666025c06a44278be217bc21383e3254a53aa213d5050552035419b95171d0e39d417982e705da391473d93411ced03560439505006e0aa416d829b01aa0be418082ff2a12109c71f84311d2e396c1a08ddc9c7f3a4471f932d29b9109e7498e571d620d06a6e8235a65a53f206ac0d5010d025e2138efb084a3bca043d4e106820824a828037055217c42f685e306660b8c16d829b053a5444a8b80f1037605540a38157046a0a0c1408c43021e025c04394c306220094a599521148a28ec51e84571d3508d61048233046a52843368024aa2b1cc42958e8902423d8a1a0d51529c25454a8295112a2e0d0417182db0dde081ca8f862b14920dac7c086cf2a4f08dc141551faa0a5444a8b834105b6081c17186ef2a2a18b4317951f1aca54a46bc871d1ab6180ca935529aa2a18bc316951f1aca5414a88951706820b6c10382e30dde1814a93ca5906d20dac09c87810f423e046b686cf27ce0a2c29280971aa1547e4139515105616ac2cd87c30f3635d2a8ac5f10bde5444a8b951f2a2a0f2c19b80d52a4b18c4a928bd587de0fb41f48bd4aa4b18bc318952519d20f9c5f055258c5e18c41f283eb17d5035606a8efcaa47218c44355218066537444a889d25fa218c71f80c1110e00147248bc11cc9547ea8285ab0b5a0e3c1c882ed2a3b0be416d55178be2178ca8b81baaa3723843f883deaa3310cc21a8ef2aa2f18ac318814d03f154562f885ef0c5e18c4210829b079d54462f185f103715416a8285f10bde54441e7836129e9544e7428e7d08623a02a88c29b2a09543e1b081baaa1b006c33955099e9a3c342188f30aa0b086ca8294e18bde178c9ae94e0aa0b086c11095092a09542e79184371df502160878085053a02daa84c2030be217b42d5862f0c5616b42f181bb028e0d841c7839129f20be411d80b7004a280c41789f8aa0b541410d94eb0be218bc31885e308423ce40dd83611e4a3c5c21883b11dfa0b4c76c5505843618bc3158c41105e3112a75c62f0c6253ac31786312a0a2eeca83c3f518a55416317863107ce540e1f48bc6a9f316ac31785ad0c6210841828390a9e30fdc1f98be2a9c318bc3158c5118a6209c626530b98a220c46264e43809a2f0271fc62f0c62108417c837329f23aaa71ec3f11a3d38e621082ed072138c61bc92e89c4b1db41974e1581560a52109c837105a20cc6ea40d5886a3ce201bce25062a035416d80371c7a0aa47188e3f188638e433e8213112a4bf472182fd1c29390e352822d009e0c0c7044e319c4a0c5406a82e29c5712ac2b14e0b9e9a0c0479c4ddd9d6a0be479c4427884e10ac7914c3d8dca0a52108c7590d421b1201bce251c7a0aa47148e2b006e30f410840378d0e390c33e8e390d1238c401680371bba4c2c7054e2b9c52084c61ec897117630f2712c5a90b5616b42cd8e251c3a53841738e2aa9c338f470e8e2529c253c444a8c8325fa0aa470c86e5253a0a540028bc12a03540417982ed1c91540672e82ef1d6d53be36f94eea9ff225497e82ff05f20c047288eab1e1a53f60278bc0a9f7015c01254ef8e9e1fcc3844e258be217bc1f192a51c7a53bc70e94f1112a4bf471282e505d23854704804f045138961728e1506f23892a7cd2e904521a9c0278f0d060639425ecc62d0c5e18c4a7c8c0707e62f62a7cc62d0c5e0fd41f88d02a9ef))) (q (ReplayFast.packedGroup 6 0x20ac5ee4cfd902233f2695ce8106f239da575c33d17860f8c31685f10bde18ac3188d2b1c7e0f3417582e905ca36f45758c0b18062f6c3988cfd9d860de47984aeb8c5a18ac1fb8d0719fa2bac39880d31cc936f6316862f0c5618c46078b311b7a342c0698e099c920de472b4d2b867a0f8c316862f0c5618c46958c0f166251146de8d0b01a6391c17782e51c9934ae1f1862d0c5618c46958be71816300c1f9873117b6391c17882e51dd134ae19e83e30c5a18ac1fa83f715ee34e46958ce30e62034c72382f105de39925e1c3e3006e18b42f885ef0c5e18ac14683cd1d760cf45e183ab1cb63c2469e8af71a56325c1fb80d319c63bf47044f098be217bc1f1828d079a2f0c1d585ab0c5e166c7848d4110624e046a14f09978600dc2f885ef07c60a341e68ebb067a0eac72d8f091e22382478a8f1b90562be278ac62d01a620ac6964f1187ee0f8c1778e471e1b20ac6724f098c5e3c1664c882b19393bf61778e469cb718bc315863117d62fa44158be697873bf472d8ebb067a18b4317862b1e462f0c75a8f01a8c23bce2d5862f0b363bcc0698b3510624e0459b4ef38c5a16ac317859b1b8220c49c08dc29d6b16ac317862b0c62166c6098c0f1d0b20c49c08c14978717c42f783e3051a0f347428eb505e220447a64bbf8c5a18c45e18731177d3ad61f180370c62391c75a83791de653dc6164efd8be217bc1f1828d079a3a1401b862d0c5e0bdc1778f4d1c8e3ad479183791de630d461b873118653bce129824704aa37dc74b8e751e893aee2f885ef07c60a341e685ab0b5a3da475d83929d8f0ad47144ebb806e38840c385f10bde0f8c14683cd05e20bbc7048ec707563d3475d88111ddf18b4317863117ee35940698b0c9d7718b43178eef1d763592777c62d0c620fd45f7873117e53b1e316862f0c5618c468f8be31a3234540698af12a2a346a704ce5b05723822742c3e30b5616b419c92f71ed1383670682b91d093b0621d8e889d7b09ec1124ebb8a063a140908f409d630c1c1444eab8412081c1e74e9f8df619ca4a8c1fd12a13a4e99682168f931f241a94e9180ae026a745c207054e19a40124e119c72387471482bf1c2138e671c8e91058a3a5a71cc2c105963bea710ce391c41398642a88b09c7339842d5859b29ea38e41b287c29c73108c2f885ef1c720b9c1e74e7d833e4e3a73ac69104fa39ce01f82249cd709dc7604e398b5618bc2d686311c71399e49d89589cc7227442b80789cc3398479c84331e493986214842d1e45394636d8e0b8cc21c8a700d4b525ae13d26f4c2af2601377e2d5859b0f85377613f83468c97375c4178dd0806f00dca8844279c1618bc3158d711af220ac6ba4037806e0cd419b951687b70a7c14e94ff2a1a09021c1c6b504810cae7c087c2806f0cac01b40858c5a18ac25581130ac500de042803704863a7c78486b10706015c4e1824087070e0c1ed8e9104be37a21edc26504b2377a1c1cef31d26096c6f943578956027a04bc2f908790216a7086310c5e025c1ab8efd08423bec0429513006e0aa4315864b1e120be4182830707063b2c7288f0d07b63bba1abd4e1012e00dc1ab864b084d0d5e317863108420d5c73e464b810a544c04b8ddd0c963a1a6eec0851cc600da325c5ab0b3608ec17c83050f86088410185f10bda0d9c09b8e67276d109e04b80371e12547479282591d310216a708097006e18bc31894f5010a109c21083571cfa3bf2042c08529ea18c40aa814729c2025c01b85f10bda18bc102864b1df63bf4779842107060be4182823b1dde3b2c05b83b1004a27241ce8a2a8c97081404294f50c5618c40aa81470272538404b80370be217b42d585ad1bba38041ab823b0c960e3ca7c82f9016e009473383251cc227744f78a3126462a326eec2a9006e025c3158631010a53d40ab8ddd040a05540a381f9048617c42f685a90b3639ac08e8057014239cc73e84af05f2113c9db4e7380ae0814a708097006e0d5c739829d05f2009479284311ccd39ce01b809729c20d5c2f885ed016e00947108e678c5e18ac2cd8e669bbb089c7918f391bba38a41338265060a0c1c76a8f451bee396c7a6929d298622d479e88631ce300d444340859c420212735c10f2a2d398621882651bed3886a8c950a8c970d841c18e991e4a097c6fc44278b5616b4784836107210d5e121862f0c6210841ab8efc810b0aa401b809729c2192c121862f0c623984042842106af3c9412682651d8d021601b8e6b04120d5c7108f2504b2099474c8df9084e0d8c1b08085298629147aa8e710ae63d3a735c5ad0b3639ac736c14d032539ae2d685ab072208142f8862f0c56166c0c58137010a399e52c8a49104e4e0c52a4e21806e16b42cd820907060d5c745842706c60d8471081931cce530c7368f29049a3aea730c2a9006e025ca70864b0c5e16b4318859b1df63bf42108e6104120e0c1ab8f09084e0d8c1b08f11032639aca618f011cdb15cc52280849cc318c43178efd084216ac31585ad072253e477782f9060e39447658f0d07b70f6c1d88d19104e347a325c62f0c62398477d8efd1de63c14210825504d60dcc7558de9060a0be41838383031639447658f0d1dde192c7354e618c5e18c4700818b1cfa10841b98eb1060a0be418383831cea39b41338f451e363b8c739864b1cc1) (q (ReplayFast.packedGroup 6 0x29f2510c19f14b507d622794c4831f295455387ad11422a140c785a10ba6298c29e81f5253e27ca0fac94b14661eb45e2894308164b1441093bf14420e4c178843c831f2a144a58a330c5e1eb42b5802308a2006c2da93730f0238044f981f5031e05dc203843e831f18042dc8a9114424efc44592c50d96250c2bc8635027214f42a1818f14c602544dd41f593e6056c542894b146618bc3d68023003607d40bb840703de20844dd872b0a862f144a18749258a4d849878a7a83eb07d454889bb1442150ca454e01881a37e60f0843e9bcb172467ec6190afd2a462eb856b08a21ec4534c16b0b69296e9a781c2867f19cc19f8cfc945f187c4d949f985aa1c8a4d9c7dd034e17fa19fca69152220cc4128a49152a07ac524833f03c227aa19fca49067e07bc4d9433f837e2754524894b145e1eb43178a91002a15ac0118451003603c42c08de5067e27e404d83271bf2296c2e985b502ee101c0434a5b93f2296c36d86bf066a3f9219fc7ad067e1b6404e8df90816524219fc7c70ba6027419f8df988221c8438083d520110cfe10d833f05153796039807114b627e46ecc5d3285929a622794c50f3629fc30f8ac11006161451785fd0fae2a544168a4903c207bc0f587c113d626cc4ea815d194616f4445888d0d96220c5348de5027205fc03380731bb1379600a802306da0dc41af822504f6270a534c61f089e531453f879b0e3a29a49e486070b7a113c2bb817f08ae019c6ecc07114b64b044fc4cfd8ce633f4524882d10662a5497f8a909b7b1e6c9994d2b8f36175c9b94cfd8ce6111467e8023087e36f454a882515220cd46954dbd9296101c1af4d2b887e008c3cd85850e46186c9af840306bd33f63398445087e0cd419c840b26d62a543cd8825152132ae51e8457148931ae95d83ca986f086c1b54c09a9921c7c375881a980715440f886408af715ec2374bd9882a26325e5c6cf27f12f0e35586f10ce52efe2e787ad11d12bae18282828be3109c1d684450be20eb4213862183d611122f8c0370be238842d5859b195610422f8c3ad1c21178e27692ee8b5b293452c882b14910eb61d6833d084d0eb61d682f50b5a3b042f145ad875a0bcc17385ad006e178c21d85f10c5a18ac722862115d517c61d685e308760b9c2d680370c6217c4310882b179d17c6316862b0c62302c3988c028bc700dc1d682e71c42061ca8b8620875b0eb4213ce210bde178c9ae8426875b16b41d680370c5a18c419c8bc31e4a2efc2f88eb705e20b947a98c09179e1cc45e54bbf915a2efc60482eb1ea52f0e19c833d075a16b401b8bd918120bac17482e51ea6397475b8bc30c5a18ac61b80d318d220ac6354c3795961cc45684c099e723b6415c8e2c97b30ce401b88ad17860cf4316862b2a023adc1788f5315d72bac398882b19812bae66180d315c116b62d6833d075a00dc575843b05e6391475a862d0c5e18ac7804aeb95d60ce419e862d0c5e18c476c8f391c5a0ae44568bd315ca331c0699501178717c47924aeb86720cf4316862f0c620b9c17482e51cba3adc79285f115aa31b40698bc68be3095412382531ea23a6473a8df88b5b0eb471080370c5a18bc0c38d650b5a17c417382eb1cba3d4c77785030676302474345f18b5a3884317862d1aca18ac6b98037030e17c46bb852b0c42048476f8e3505723d02310ce0d1cf517c6710862f0c5a35943188bf7161a545c7b645ad806e38840c383ad0be217bc31785e305e60ba476c8f39079a0acc68f8e9907620f5478b8d790a0b0d8c40143ad9c4217c42f785ab0b5a0f8c5e183ad0a0a18845ec82e915d52f66710862f075a18b42828d650c622fdc5e18bd9161a545c72d4bd997b230dc710862f075a18b42828d650c5635cc01b8187067635dc2958c091c8930de71083ad0a0a18bc3168d650c5635cc01b81870be2178c777833b1aee14ac0dc8c098bda178c0908e351e820b441658f611c023a725ecce2117860eb4282862107c617c42f785ab0b5a2bae1e683931ed11886317862d1aca0bc417782e51c9a3ba477785031cf6048476f4505978614141d683e31c4218b42f885ef0c6218845f78aeb1ed22f5c1e682eb17b22cf4604833b17762fcc1cd87311e613026318862b03f234aa5ecc14d0b5a166c0c981910236545a575c3e31c8d18861d683e31c4216ac2d6839307ee0f8c2f885ef1ed20f3417582e919e218ac1fb8cef0c5a33b4398852b1d1239947b180d302422ba21d6cbc307c62bac71f83ad0a0a391c31083f507ee3c32310c3e30a0a391c31082eb19f918861f18e470c623a9c76883791b79141617882e510223ba21d6ce3f15d60cf45e180370c5a188431786310b362f6417882ef05ca3b546ec8ee91c9a3bcc5f58c0717a60eb41d783d50a0a140c60a808f18121804484894517892f6619e83e30c5e391c7248bd915de14b470483390c5e0ba476f8ed11d4e0de461b825304aa37940428ee295df2bf41f88aee9cb73db41748e7a97b318b43178bd91a61392631786311cb538fe575862f0c62392471f8e5b982616ac31786310b363a1271fce490be217bc1f183cd05ca0ba471f8aeb067a38262d5862f0b363824687883127023442704cef31c1139262f885ef07c60f3417282e905d638fc575833d19fa0fdc31688111056399467f80d315d933f63188cfd1b7b) (ReplayFast.packedGroup 6 0x12f49efc0d327bd51fe44792c5124e250ca3f872b2aa5556606995578382555644792c5124e250ca3f555388162082aa8c61902ae51e2aa5c53d2a95406e80d9189049246eaaa7c52b1a8d065e0cb81c8aa9b0cdc0c3534f8a6e4d3aaa5c5251ac111c634a8470aa930adc893554789f615ee022857aaa8b24fc45554e387ce538aaa1d297100d3f667ec8e7caa8305941f581c697c30fbc5f0553f829a4ee2a9ec3e707de3492a9dc24f1c8554e623e8f22aa6f082410383c6aa6b01741204c298d2a1a4c614536983064da49bc55339252224c0e055318d2a1c82a97c21b05360b72a96c6610e4154ae0d38e98a99f0534a6753ad8c3a17ec9d692b0aa5317ec0dc54e18cd61c829cdd39b0771500ea0184f4a2c74b1c0855093a9c207124b8c97122c6424c568435386a619249955525833e29caa90c6892655547e230814eaa3b168c2ff551988ce3a02a8bd361261d54567b183469e6b0fdc79a5513833e020aa80c0d3097a5402a88c61f28f1247e97c885e89cb14ec05f891f09c9528e2e694a2aa03071c503950089971be4265550d81a220f2a85c0d3097a182c314819f07ce1f3c0e2858d1116163c4845509a4a6136c852550581a60422a80c5230a0d53fe2d2881a9837171460d54f98b9a11f42a684b0a9ef14d4086491f821221d448f54f58fba0f3495382a30e452136116884d1155321e2a6847d0b9a321c5aa54f184660a02272c53b017e1c0c27254e1a58e0422a66c333030d3d561998f54a997505440d458d8c5216328a2c7b91035163625e80d30a4645140e0858d294b242444554a38a9a18eaa4ac4bd010552464a8804d10113d561198f54a91717ec0dd54898a9e1292a37c07703092d2e071855a955b2d2c03a8aaca7eb011c9fa5461a95a11a2a27d3650215512634989f8a88b528c1b554358cb2196c3f454238cbe19ac391541b8e060c8405f9090a823196ca2745d98dde0a9a273c203040e0b6a271c4e30bb2139aa02d40507ea0fc468554059a7a0fdc67153f984360b6a9f4c59f0b420e429f3c19f0f9e0ef298fc4a1263d44ce377871e95df1ddc3f44ae795de0fd41fb8ae6a203014c04d4fa9a26644040bd8fa8a7b70b6439253c582ba507a1c3c7cf0f9a35021c2c387070a16d29dbc7b910412dde1ea8b769e7312f49b840e18c523ce206ec0dd01c14e462428518a71f18642ff4a2187e2288267cc47f0d75337e66f8ca319f104de0d18136a6cf508c9c7536395fa034c698535d834e0d549a881baa69f147c6b0528d896a4a34259532d819a146298cc1eb27b54c0634a93c4a5ef015c04f52c1929a14e49b352a58a2a146423e8564a53f2b440398c5aa51f0f545bc51d384060da28e0c531162d46760ae8139285146460f789848afb171c2be4325864a0ca45694ce99ec211aa5f0c3eb07ce33a25eacbd517c22faa5aac5cd0a9a2d528b1c971063a22b28a2c4bd01a607045038506a1270c9418f88ac8aff184c2e2857e9f7f136c90c4cc797a6331c0698ae4811f17140474f69a2ca12fc8e64f63882a1f8c0d392a49ec305540d94f5584360a027a9cf5323d648c41d892509ea73d4c8f083a923a53d4e1da83ab245d3d46228856b0b693d3e17882ed10453d1617382e507253d068498573207913260d284c9016d3cf610482050721395e90492130ae6442a5f0c3e717c1395672b8e550b692c7e29d85370a422c7a041c5670c0e2422040c0810002020a79cc19f28213cc620d87b902d64bda795c37106d21de41af4f2981ce4a3a792c54f27a53c5e3098f169e47038c3a485169e2f17140ab93189e2b181ca0d4be187ca0fa45f049f98dde27e2788c20529fd377608f8ddc9e1b0fb4a784f099af6532a780c52b29993bf601e94949de718049f344bf85565122226c44d097d23ce22688f2909b112c4264ec18c5e3b02601c613180515ee34c857a9ddf183ca4441d582ce0752774c61f28ed3b8e2e79372930f05cc4c3421583f6085276fc5b90c024fa276cc61303a5037e0ef80de8f670d6c3d94ed18a2e1454242946e83a707c40e94ec3835a18c43ee861b0bfd15fe0ab857e9d8315ac22885d70f5a16d275dd23b2136136c91a4eb783de0cf42224eb58a32156a753c79b0b0929fe2e085bd14fd3a760f794de9d3318740dc4e8983de38fa504ca09142a29bc3818a98982f187c60b81b89413282437f870514212826536870114113a1e30e8e76829f18640a74e85889e114c9c84e818b8a18346144e7b88a611442a880e30a2523be477936304ae098c8a44e77889e114c27d4e658c5a26ca72ec0150cba396e13c82249c9b17f440248efa04a4704124919083eb3efc0fa88ef228a096c7e34e49889e11442ea84b49c8f529ca524e45866a270a71fc343088938d62fe93329c5b082ca4182cd293d0f061e085fe9c4318bc2b5845114d31ee453449b38c3e114c2b589b294e70fd4a02414f8b96053a19fc7d70c5e114c2b5861f034217fa04ac44f08a202542ea84b083eb3efc7f29163049246720c7c673067e20c441b882b031e07d497f8a5883eb19cc0fa92ff14e62a22706c5d72705380613d936a94e71e6c30f88030bfa29cc70089f51c1307840dc4e018f36187c40185ef158228dc0cf879b0f822f144a192c5277e28949c18a910ba6278c36d9435271d29ce22785430a6e14ac4df8a732622))))) (q (q (q (ReplayFast.packedGroup 6 0x16040058163174616e430084592b6e2e7222cc3f5033e034c2968a7282c7002c2e9846110562df42c083f50fa2328c449899b02c6558c39588130f4e4e020b1c1630a5a29dc53a93a682c705742e983f5033e187452d8a8115061e6c2c288030e2e4e243d7806d8d9a1efa005c46110562df42c083f50fa2067c26686291262276c4eb8ba3171e159c2dc86010a7e31144b394bf14b6250c4a3859502c605849628993120e243440981c50dc6033c479800b08b201b42494931905605742e08ca3111a220c49880732b6524c6651888b0d9617040ae83f50fa2067c3148d8b0ace180452d89090a3612ec3cd933312624e92539ca73297e141a5becb7d2a9d31162df819f08ce29ca5bec82708c20fd43e8882b033e187431485c11946222c96288930d96250c4cd8a971532160463f8dcb0ba6159c3008bc51212146c29684bb0896558c39588130f4e1f0c51ac7c70f021e4c3cf86cd2ae219cc22a86e909e5243e2df84668b23164440944678a7e034cad24461837e18cc07881f9033a18742308b7d0b82119c69285d3121e350c6a0854319be34dc5e295b11a624aa423e8547019a31148ce490f90623502233c19d08c22df42e0815d146a28dc30e853f00e635044188d4308ce56d469b4467984217243cc94c50272200c22a846702fe4e2444287af121e4e743df4461833a20ac5bc8827105606fc31980f103f206740ae8d2108c234cc9878943178a56dcad6530f90564c3c69695b7a552558c61295a9861610f2230c461298a34fa690c5c102ba209c415819d0b02348469f95a91a6601ccadacbc5128e220cad9c17f02721e6cad5d3a526654cb626186fa99bf1e6430a4ba1a7da07049968ba098bf01cc0388cdf2abe317aac4c5430a7e365a9f7c5c92b553116ac4806727de3112ad8c9432b460f8c069958928663112ad7c6d9096956b62a1852d1a595436067950cab571e649a155a98a8614fc6904cb98b3a32e2755ceab105e20dc59a4eab961a20ac58445ab834e1f74755861d0b4a16ac3d787ab0bfe26cc94b84c32b51550e3a3874111a6550aad4c8d3100d06760ce861d26bd569ead3882b0a863594a768d6cab4f35846b4852d29db568ca765533906e2cca284c0d32a6614229f5c72b27d5566ead18942833b207c0ce53eb903a0f8c069852d27d6162c2c493710bbe23520cec19d03d6566c0ce81eb106a1002ad2c4750a0d568e2969586ab43069ca5e559f9b9620dc6b5559d9b7e20dc6b1559b880220bc41b8dd6ab331d1c28c55979a9e20bc6cc55958a5a3702a06c4152819564e1649056ab231ebc3e34c5797960a2a566cacd00e6315aac7c6cd0f8d563681a80ff21bd067640f819d0c3a20bc41b883526be375aac5c69104e230629e4c781279106760ce881f8f5a2f620cec19d03de4dec200c4011af220c46bb44019056209c6ba419d834e18cc0df81f9033a1f8c20083cd103e10f2aa7c82b2a97209c5d753ef8db212da987c52d258a4d84ac38811261d4f2622a9570833b18740ce935f267f0a8423cc83110562eca150cbaf104e2ec20cec1bf0c6607e41fe94332a6e18742c0935f087a11e418a93c9033a112c1508c2518ff31fc418882b0a862f146e74c7fa67e372c63f8d94a67f181441389671b2d309695482f72ac50a862e0815d128e220c99f883110560a84688807318494cfe2e08a01104e34344be8c78940331ec4be8d0e833b1704296819d0c6a2f143028dcf1056372a225c44b106220ac6e1444b9b82209c6df419d92864d84962815d2b1614b49f7933f18e2112c5008c7b033a31f29e4d3c9106220ac59b53c99666209c59a539189824e42636cc6d2a963532636c53d2a9d25f60388c6c9273172498d472d8c3a4f240bf447987f60d541e3838b05ca10f2037c06f027a05fa150c61d2b1906762dc894d10ea2514365894326c24b14069930f12fa1cbc39682a10216070423c8029033a066ca3c884b027224e4a204c6d87360612612c15d128e220c0d3861d184a06148ce839b019a31b49548c5e984b019c0388c6d1406317c31684c10ba6558c23e85470e8e1d0425b86d3184924e63c1878512714cfeac39361258a0fdc99f8c34a33b05744a3888312864b148ce558d82fe04e4a3c558b81a656262e0815d128e220c4a192c500e24672ac3d361258a034c9d7c1c7038a164c9d7558582ba071aac1c155037554e62a79538ab031a5c10d8722a6cf4b144899366aaff131405b557d8e3a0b82642c56b190955ee18e8108aaef55dc57f85431a9955e627d84f70982158aabbc53f0a7a2c22abad56d0375474e10491d2aae7038c2a589018982145243dc87b120155c63008574aa3b1304a8e8518aa0b150c2968cfe854314b4a82415985420562a14c0d328514cfe069933eaadf04e4779556d8c3a17ec27d49318c3a04e44988576aad723f44ad481f85d6207a987c52d261d55a60699566826f051c09b5567a61e164c285519da33a05faab2c073041d558e2608547281555860cf93bf16d64f1467f555f880650caaa3c4c10c3e1c74402858509f2151caa3547d80e6042a283c88f258a249c4a1947d0a0d551e2fe85f92a8e06ea9f5c81b103a1cac1f19555038a176c2ef863527d61422aa9c52d0c0618d44a192c526c2554a9f9c60327e5309633992bb184955762ed8634aab71ee42038820aaa7) (ReplayFast.packedGroup 6 0x56c2c7841b1fce0e3c6b183490c0a1f3c07083bd076e1b9c1ea88f2921f07ac1f18fe71ac620c46b041c1833a05fc43b81eb1a2a20dc696417f920e1eb443b81eb01a605fc0e0819f07ce0714ac3890f107a250c3958bc5106a206c3eb8a812a3e567a540c7ad10361f5c2c08d8c838305fc06989070f5a21dc0ce8a812b0e250c5e28993106a243c41e872b10361f5c0e04a8182fe241c0ce83e31fce290e41a88371a7d0706691951f1a6905fe06989070f5a21dc2eb81eb02fe067c0e09587038a250c487883d178a1cac40d8581148a290c6a48a7394021f1a0e0c17f033e034c48387ad10ee07ac1f18fe714e62f14410872b107a07042c586350c0a16046b5417f90ee07ac0ce8a73178a345c0a9951f1a3a05fc6894a73920e1eb4396894294031b4c366932093b735740a9951f1ac605fc6a3490790ee07ac48389db105e20dc6e048f391e622dc14a49db9aca20ac6b0493192620fd41f38d64926334541f78d30920f21dc0f5819d1262054c4838bc51402276cad3882f146b20dc6e64a019a6e20bc68b490781a621dc2eb81eb12862534962958710ea0f8c483819f277e54941f381c119ea056c3d883930466314c6bb83270216019c73649d79a3e1cc468d493181a621dc0f58931178a275c4ed8993121e2804a8f8a23944620bc41a8dce944735ac4138d6c9403565c41388351aa1276e1fa83e70b0235b24ebc931178a034c43b81eb033a275c2c08d3707de345a4ebc993121e275ca8f8d371a2e20a469a49d79a4a209cacb4993838e07142c5955c926321dc0f589432b0e241c1f38400920f250cac383e3128e243496288770bae07ac0ce861d120e05ac3d88f3d071e0e4c95687c30d7a0d940c9836300ce015c2f894291522162c9bc92e5012624c24b3d361258a55a2498d53d1a25241e5f08f351a3d21de1dd88770a5a150c5ce487780164bfc1dd8877173e20c45ce487780161eb443b87d727d64fea43bc00b0f5a1cb44a18bc5077616045d28831174520f64479555124e1624285472d81a64b149b0958707c620843959566877705e400592ff02f2002c31981bf01e207e43d6943f07751b8e5f08bd48daf16e4a2045dd8b763c522dfc61727ad0f6e10283da8b2b170c56c44918a4e1242279c2b910ed118e29485dc88c314a49f6416f8b7605ba226c5bd17910eee00581bf0c6603c40fc85c10c3a0eec962894308c211342e987ad0c5e102c410881d0e8a17e42fe87df0b2a146c2a18a7714ea3f1423194c109e5165631a8bc50c0a36d453c8a7b0f221852226c7ad089911861dd92c51286002c3d681bf0c6603c40fc85c1089a118431a8bc50c0a16046da444d81a614b4a3f43bb80161eb40ae819d077611340cf8e7d03820f8c0698821103a1f7c2ca85d30f5a29e453d8fc50da61f1a2cac1bf0c6603c40fc800b0f5a06741dd85d3089a39f41f1815d033e070406985950f8e1b4c21e87ad10421d1440e82f107160824990883114ed16564189560889b1eb422643bb80161eb40df863301e207e40ae819d089a067c9df8e7d03820f8c06983bb08c3150c29f8d84877718cc078856308c2361c68080730775118631980f10ac6118403986d7041d119ea9884f488c320c46c2444dab5a113469788311a5911360ae80d30382071c2ed83e3259220844a1872b2a2d05fe302896680df3294410400b837e18cc07881f908c2002c0378bb11062150c5d9817f19be174c5d38bc512864b149df938316dd05fe5d885430c3a05fc9628943178a16045d3417f972616fc5d88543033e03c431993bf16de100caaf843d01462d4c18a80750d7e083c2b184c127de2e9c5e28943128e25249b0890d12f6125c24a845508e6164cabc8ba10dfa1cac3b8406f801611840df863301e207e4037817f19be1134adb84670a0f150caca4467a58a250c44788730ba617045e28dcd1b6e034c283955508e61d743aa874f0216019c0388c710db20ce425b84b509da488a226c5d302ba067c9df81c1019a034c95493831a0505fe0df863301e207e403785c102ba002c2308423033a1874ac48581089a223444792c5110621cc4a18bc51b1e37345448a8700e6119c0bf8db702721304aa384110642042c06693a5100a200c388878f11a6550c23b444dab1205740cf80f10c3a18cc9df8e7d0382317c1f180cd01a611342608ea70f3610f4388871710061f043ec85950f624e0c2ce85a1204214622caca25144619cc5e1847789061462226c5631a060eeeaaf81638146083a037c5c102ba002c230819f0c3a01bc2e9858107760704445888d258a1b2c441894302c6146c2a1852d153a2a846e6844b0982558c23e844d14021b6425793c90f8111362e987b1146a4d0a1ddc0cd01a64aa4225406f8b8205740058461033e06fc31980f103f2108c26695890b2a01cc2c08c7f1286251c9629361121a220c9df8e7d03824fb40bf818507c6033406780d1089613041dd8aa51546373c6eb806f027620f442088d1114650cc1d0843d01461cb435f833515b2125424b847308ee115428c82312ada1d0417893cf1f990eee2e0815d258a39f41f1817f277e236c0cf86050f9e20c454d8a9f1b9a159c037813b01c22114425844d119610f432886e7066a0d4466c83d5077516566cc88311b2d058e5e286350c0a373a005c461037e18cc07881f91056)) (q (ReplayFast.packedGroup 6 0x51f4682950514b516fe2e0853f00e62f142df8d04a8fb558c18592a8a8970ff49ef53eba8824fac687544188164f7aa14c5d30f5a4dcc3e3879f0f262804a6553dfa7ae2f74a678b6b0d72341c9ef83bb087d4f7e35c8d0727be34347f38d0f27ae2f74a678b6b19f62e9c4a192c5194633940d392a711b62b0434989930e454f7e9f58d0f1b0e1d249ef53ed8ba61f1a9f5c82727c71ae468353dfa7ae2f7467f80d3299e2dac0ae86b91296361c6838ce50e561704a82819f2aad4f5e0f08409087d4f3630e9480a793174c25b539d8c3a54a427d47ff8c3e1ffa9a9c363078d4cde104820507154c3e415882518e9071633d81c4882f06b43f1841707992f8635386e517c1255697e8c83259a19344aa45a98b5216742d885a3288609fc24e86daa5bb4b748a1825720354b76105826320354b5611694e70d854a160179284a5871a2c38f52afa88e0b6c0c352999d822962478c9210dde23c41534c958f363a9c6c78bcf105632545e952938822110a30ac5610c2a158a948d44d0191261e0d0898692e30c744db431992e2061c18c8c4f06422b1a18cc31906362c227d0d04701e63e82945d2dd019129a63178a68a33b06844f489e7256105a60b4898aa2cb02b40d080eea2970af48a54df98cae54b224cc6ad288612642e4846e908f1b6c3d888468ec71d8c948925b0e9a49723b1d25f24ca1d8c93444bf9bf2512c25f91c69bf345748be82b1229d31ae2e486171cd92cae03885bd253239f2594c01106bd2c9e12f825322812c9635586e9031d2c168d6824722f105be29a845702dd235623a852901a623524d7c67325761e4c1ad9408935b26b48c58681230d26b6344868324f1260e1fe943287f70fec96187b106aa260c9a187c70f3e069c3588c6a83cb0ffc6fc41d583aa2c944d686b9160907564d78b2b164e20c497f8b28832310340f2816703aa076499b859f032126be4158b268f6f10243db49ad935a2c9441b8b26935b26b45948833164d26b64d68b2b105a2c9a4d6c9af135a1f5c9fd8cad25f5451610d8fe397960a0a7e6d3cd0ce53c563098f149f4b184c798c5cf1e2b078c31f4e9f82ce05347f14ba188322e82736c8030f821f0c35693889c9b05a404592ae9c43187c7264e158e3a3a9a6dbc84b116936d6308935e9b67173c3d687be9b1f1e7c34587c09b1b0ff41534d8ba51625526c3c7ad10411f2632386510f924caa5c5c56b0ada17cc2fa8e9e962728044114acd880235bc6b988251ae12ab65568acd00ee01c45894aad955a2e2a6aec68f08dd34de3708e149a6b134c245845a8c87128423445d18ba2190a699c2a90e4534c6281875b1a4934ae3a885030a890d4e45892d3118e0d4a692cd611b7220bc6e04d238cc21b6a690c83519a1340e3418d0284331b8414b40618432090403085b49a070b34a7792d5265508d611a82169a0344b4122912099d3520ca4f82d105764142652d20922ee09148d54c7f81564a7406b886b1169317e33e8216988b091c10b4be1845a001414a4181873206025eac165038d2f262e19292974f180c29c92c8974305cc07681a103b52e76266857108ae33a47d24b93a7c617725bec1e929bd2dbe56c928d0ac92d4e23f84b495b3174c2e78564898f131c28c4a9f8432090435884b49537523408448598c9e0d420cac85908b506460ca819100a600f4098490f809600a4079807c91e719ec4a8845b11fa228a2c9c90f11e5162e2c585930929172e2e59352951309347184a878dee0a9a540c1eb2a7d289e28d8a5a943718c40d08c84942f101c3dc85c911d1276e309863a93271bbc37583cc92f7175c3e1494980ae09bc050490f921e252415f82c1215125264879091059652ea487c2cd059e0b0c84348f391e6243c82982d12975243e163959291e7459483082c522f90dfe3d4837e91b7187c653483d8342077c65047ffa74a2012373d361258a4f7a2c7c53f28f9141e29695a3107a250c4c943b78c2607cc31f41c5891a116a0bfc0f12aee352c2a08d6e82a7185c3cc896a801705fc07080f1033a002c0f58507033e163c0a98605178a150cabb8d772552558c3e883f5019a1cac0e288931336204c3d387a90dce05ac1db46059ada20ac6b4458f801607ac200417f81c203c44a192c502fe07ac2c793bf0c0a1ffc3d688f3120e05ac1db88da920f33c44188cf291e703843ff87d70e924fea46dc5d71c4205ac3d684c10c3a1d24798841b228a21dc1c987df0fc2053411e81930ce6027c02094c109f521de07593908fff05fc0f58943258a163c9df85d708024e0c373ccf5105633c2302ca1702d61ec479e458f82fe175c0f5894912f603840ce8a2b144e163c68d85430c0a20c468e46058f5a18743eb954727f6061c395873d0e860c8446987fe8b1f06740bf81eb0a0f347c4158d1a876f4aa4ab1830906160e4a0e0c7b90e92106c410417f801618cc0df80f103f203843d6943e81c321dc0f580e10a5a150c0bf882f106a141c695959c82ff07ac6b040e190ee05fc07081c1178a20d441b83b702a636ca1dbc1eb2b3907060e080e102fe241c43b85d703d618744a18949258a25ec9df8ad702b63b0441a959d1fce106c3eb93fb0e561eb450d8cff195a0ca43ff40e1838205fc483887703d6133448780e112862f144ed40e1833e1eb496288db277e07140e18ced019e) (q (ReplayFast.packedGroup 6 0x323c2108329111a0e648fd8883068e2f24657497d997a20cc65f48ad93123a0434784a10db5104635c8152832332dc36d415382a610440c8480d8a72296a0f3c4ab0ac906460f3819102a654fc456880c88230644456953e8323064420848ad83d6054a0c8c19112f9096612c91ff234209148b6425984b24584126914284b3091c12c919a82a706440a988ad12fb25f4413883119b125f666d882b19ad25360f7844491d33f6c7e082451f6122b60a9841199a6064466a882519a1054e2088153101b061c0c88cd5105a33420f3c1870322079a208c19102a6061c0f3c82f106e33620a9c4230822079c0a98a0b088a0dcc3cd8ea70f82363c3dc84431582163ea50835f06e2004475e44439c020daa0a9c44503ce0dcc0c884430f363a9c3e087b9101a17040a98c210b1e5284456827b06d520360c8879b1d4e1ee43e0844503ce0dcc5ad858f115a09ec1b8836b158252823dcc7d9262650422c7c445067a110c1cd815f087e0f8c222840905ce0ff464a8f05277e44c4892888d0762220c467897d06fa1ea457241e78846079c64493ef0b1d10463d2841083cf079c3dc819127de333c4158cca8f73108c2b8858f8822101a221cb6310562d7a203c403087d079e0c88c8f03af20ac0474191a5fe322c64b87b9032234840c34191942628543d6819115c6075c5e8840d03ce515447441d799ae075c5098a150a5614f466294291969075e0c88ae31296326c5098a150ae22f144a192c5277e32342038423101a0cf4949419199ae1eb430085710a8606445e88bc512861cb4a1f8cc483231eb42118a13142a10340c8945316c2104453992c903ae110c65a894d019a0c5443a858e992f1ee497f9440838b00bc0e24c8b8f724bfc6694bcd8036008c0bb8f5096bb17243e34adf873233fc5e44a738f5a174c5394a21964e3f0a50bc55509f128363d68d87287620723dcc7b9141a20c441a818708161eb42eb8a0f142223a2506c7b90fd628345058d21030e20363d6880c8f731fac510841b0f724edc99b8d21030e2b7c5068a1695bf061c20d9337276e1ee44188a11142f285c47484110b4240842214a2195be20c441a818708162d7c6458a0f14221eb44a5815f11d250fc64c85d30b92330c659841119961494a2a8a21179d2b7e3f58a0b141a32245ae815f1a42061c4a5840b0f5a325c6c388e9287e1cac2e985c9198232c4208945508862f3419e819f07e2235456f538580ee4e12a20c581199950b60cf892a83b3057c4be41d783b2075c2d985fd28a505be303816e830725740c14d219a42334c41b8cd69a4320cc69053ff80e6513c5e453e58c0618d23abc04b091a01f4a2f86c88d8319ec244875708b655ac36053d78dd24f3a015c17b005601fa9d7c37725d14e8612b86a5091a00bc34088f312a21c0ca74445d807211729adc6fd1a19050e42880390ae6050a822ce930459306613a8c189a1b343482490450576413288dd11b223e0aec88e52d585ea4b7a895d12b059a5522895d12b056644e2894c96f0ac9449e35292d49cb700fc72d46c58d8a256c44b8c5ea247448c88d82cb224d448e15c82b522393aa6a7386c69a1f44a415c91369a1b343489582b92271343616882bd224d21ee43d8d0d058a0abc8934d0da0920ab4822487ba246411c15c912c828721ec0a14d07890e0272682d2d70b050a1e04c828699ff4d6c21c4cfb86660b6a2e8c1ed0ba122462e6854d1122502a491c92311164eba67bc5d327c933c62e987b1285933963d693730fae4ff43c787c7100a1ba45e54cdf817e1c142714c3588ea14a42854bdd9de23bb41bb8ea896d73bdc3fb8f0e931b1eb44c6406fa8ae01ba576c60f0a9213d250fc323021528763d693a0931f185c2ff4975a52a3a9a457c7af0f564a522e5c7a10b95203620585d711d116fe1649008811f4f5c3d6808e877310e44578480811f343c2df8cf1131e2f74417808f0bfa0ee46de8d0c811f341c4068aed27ae16bc2d2859f0772343430f85bf19e2287450f808f019a034c67f897512de18ec5b5854d0f5e057467b88d315823394240888d11062f241ce93e3186920361dc8d0d08c707c4462408f9a0e337c0f881ed15da2dac2318cfb0b7e33c41f7815d038e223c4398927111a220c445862727ae167c1dc8d0d0c3e18ec28d93df19ee153467f84bd28b62034047937b1a0a544c67253df80e62f2421b810a88c716fc67883ef02ba071c9eb87a70b3e22247778cf719fe170c231498fa7be341c0f1898ea7bf4f7c6874e9f83ba3a7a9f1c79b0b0a4ccc6c793ff0f814f7e2df882f19e14f5e9eb8d07077234342df8cf10f364ccc3eb882f1a1d4f5e1dc8d0d0f361fe24c7c3b9118a34323fcc5cf0f850ee61dc8ce50b7e33c4414881f1a1d0ee62df8cf127ae0ee41f387f917b90ee69eb85bf19e20ee43fcc1e327bd0ee69f18aed0b7e33c41e987cf143a287c5ee8629033e20d44148d071a1e173c4b787ad0b022dac68284810ace182444588dd131e24241dc84bb051a4fac61a93730f8e1e043cf87930d9e1fe43398fc526421bf437d53eb82ba0e7459553e3a7ae16fc67881f127bf20d468353d78b7e33c441a8cdf9f2a341a2dfc5bf1d6e2bb22dfd3e32882343c9ef83e327ae2f74a678b6b02ba4fac686944b19ca067c651888d258a24344418943174e33ec2df8cf719be) (ReplayFast.packedGroup 6 0x63c202815315323a9c38e8a6c880b0e9c20289e10b82249c2c089f3150a180422c440585520e9c22794c513ba2a0c2e0860108b227bc33680230ce210140f0835f141d249e334866d0fd2249c5374a459432118c41389229437286404a8463124620ac5268a191482118c0a789a31246180c25e882b0a5a1f4431289dd0b824b2422c894513de209c54c89bb0106066430f8e089433118c51349d581a61f44297832493a7067c9e249238cd219b433886650cba248a4e8c18f13b9268e4d18eb7139f02544e3c4630a15268e23188d4924f187450d4923831e2a8246ac6690cda19c4332865d031e26da2c8c6690cda19c4332865d0b1b063c4f745878816021a0eec15302cf38b4674414fa99e161c2c68463012a290400a801b149226a40a789e9233a07740b38ca114a9053e524852d089e067c0b283f114b6053c52245878b1a175c2318095074e29042b584510042006ca678a49135228640b58a691522322c94c930d13d203bc3e88f6d0b0e002c51e409981321b6472445878c0612f42968625033e034c49195530b0e24222c6c463012a3a74285416782ce209c94c450b8cd219b433886650cba063c526446392de025423186b91f4a27a2231c0951482142c2c693cb0a361ae44e6859108c626a22c8c44f298a2914303815d097a067c29285090f961f4439593fb14b1163635c8a55033e27343e7860b0a4a4ef44d4452582ba1632285c19f012a29042c880d30a4a1ae44e68a4d02ba14bca0f888f124e21cc444850a8b2314942e7860f0d722f3c4d445258d7228f2285ca3b08ea01cc285875d02150c96449899b111e249c39883f50b22142a04aca41089e0c944ea852507ce067c04a85cf152a321453f89e1138e53149e587b114ee274c28d815b15ae222c4b189a301a6273c46a89d0939f067c31284bd01061f2c3e8937113c5235644489dd139e20b446a89e30e564ff2642c32513aa02544b783730b9e18ac5e687ad13c620b44ee4a95864a29fc54a4bcf8aae18ea54ac83313b929fe4b78094922f245c49784df0fde15d204ac095144f322454649d5812a0c9474f8fa513a927fe41989e093d720b44198aa6938320b44fa4525812a27ac192896f138102564ff8095106e27ba04aca27106a0f9c0cf882f106e02544dd8a5b02b605947608a251c1a2a9a04aca410a3614942968a5f012a26da513c835064a27fc4e0819f07ce113c4f08a27298a20bc4e989e314b63f9c0b2841b138d298e30e84fa944f290429589dc93ff20d419289ff067e27840b38ec093ff20bc1928e9f13c50c96334866d0ce2199432e83251f4a063c4ff882f154227fc41a866d0ce219743348665064a3e940c7833f153127fe33686710cba19a433283251f4a063c54649bb889e2a0ca628a98864b0c9441989ef064a20cc41a8a41151a12044478873111a220c445819f0f9e20cc31285cf27b2258c28d89ff097a020c4dd49ff936e2f3c536888914bd26eea85858103a90c9664b8481258a250c0cf83e702ba2904642844f0cd219b433886650cba0c940c78a99298a29fc51389bb13fd289e97f8a9493ff29b430f844f298a114c5418a2709e926ee28f93e4864b325c240888f10e622344418a41190a05e431585cf27b2258c28d8c99154e26ec3d680d3179e2f345318cf1153227fc19292ce9933325c00d80210b9e258c07783e71482321421183a725fe26fc0699383084228941cc90e4992f290464289f325fe27d2642c82f105a1f444f78481033e222c446888f110621cc5468829105a189422785cf27b2258c28d8a99136e53145e78a8314be2224a4a8a6c979f057406993de94fb01cc52f4a7b8c56184c0d38c8494ef1ec46474a41979e290453d8a7d105a29da53dcbcf14824bfc53d883314ed32560d38420992318ac4d94c8f8c56173c7a84c8da256446a5e7c6b90cd219b433886650cba2f3a645c7b10c6205cc7a84c898cda19c432e866917a319940c74bcf831e29da2f7c5f50bde16d254dcb351826034c6e0473b953618d239cc7390c9a1cea4bec3e71a810fe61da83f88ef705744be43f987f21dec14c4b638c2218ea5b0c93f116d2d7e97992b896b70bfc21e4b579a1e412a0c1c5bb03061772572c0f51ee12b8e9bb936a92af07f4353895694233ecc1279140941f1e6c75387c11b1e110c22244118b9e4e0a1dbc1df1d31061e0b987b127c1054e20881530b9e0edc0c38829105a335c0a986130822173c1db8187105a283c508879b0f8232dc7364ae18b864cea50ac0d30a5211d40ae8c911791282e2e683b692fb170c0398b5688231044505897d02a6284e3cd8ee292fb061c0a985cf1e2a25f45e88833179d25f60a98ee30b9e1eb43e386bd0f02061c4b793d912c6284c777854d12fa28544198b6115c632d4039816f0f42333250ac18702a6173c777897d27b215344b1896f1dc61eb43e386bd0f022b845af8cb300e605bc3d08cca9427284c0a9896f0b9e258c9ec851b0f5a28545088ae116be330c0ae80d30e5a21b443f93df196622245398f39197928560a9896f0b9e258c9ec851b0f5a1f1c4198b6115c633140ae832901a61cb4436887f02164f7c038942b1969284e5098833141d282e20881871416336c4198cd89417054c2e78f1517a625bc5b1815d0822061c4b18ae526fa1e6c56087c3193a1ec466c83e70902)))) (q (q (ReplayFast.packedGroup 6 0x8bc44e885704521a24343867d1db63bac77094c31c2e378c019804d0c9e01f403c848702f615ec7344229844e0d04179822f04520ddc766856d06e615bc1af8ed3074e226c4738644868308bc11483771d9a15b41b9856f06be3b4c1d3889b11ce0d04322cec908620afc1ec4341848e08bc1a08edb0076392c11a8ee705ea089a114c22f112a4bf4113824725d208a4353804f1dce0c2c7254341913e24f444e885710c6089c123820b0ad2385c01983411da60b2c3228de3009a193c03e848708d6133406546458ad2530c77086a5188a3b743228487292519162f985690bca1912622c569094611ac27682e102a5193e079864e8683089c1238041008a378c734804d02f615141a0864f81fe392c1798ec88c8b500c235422f848e08ba113c247044e228c44b822f9c2e53741658ed2844f3b5c1bc82470ad2089c40088950c9e4c5c1178ee10c8a311401d802d1db6530c6f1464f848e15a4000804d188a317c6f186891dc2530c76d42279da63b5c1bc85a50b4e089c1c982470bee17d42b6856f079a0d7c76692e90752193c1a74cc399863a8415d8e8c99870b341598ee4998339bc0bd8df48a8b0924016817b1cc631121e4c45b0792151265fd5450e6d32f62818cb5a9fa22a443580d699670ab485442c3858632cc83682bb210d32ce16882bd238d0b0e84891cd0572483a155c2ab05820b24157915685570b0c83082ab20f90b0e15882c320a1059e1b381669963136c7ab4caf89ae3d6a64fc53f0a8635fa64ec569271d326e2dd934c99331874a014c97992e14ec29b8b14992f2c3c2a18d7c903316bc40c85109923187427c4c8b9a9e115c6b54c859a9a14d45844c27aaf215925e7c647052d2cae307861129912a9e3728aa695b71b940548aa79c863e9c14a43c187860f0254ad0ab22fe0b3c9344a859e82422a541ca83244a1d849134a838e9e1d549114a7fa82a4ff253dcadb265523ce01788f2892311d4248434180520d024e3c2ad138d06b62e181ac94ef1a0469a450781a6141a00fc021003d117e344845e93330b5c4cc4a6f8dd24ae2534c1ef1ec12926033928488bb1a1422e4949807e2522522ce7b0129132e05a84ca94833a1404a4a2d8b864da2272c32109c912462dd8490944f18b4a8e401f803e4f1a50fc3ef1e69117e01d845e9437164c1718152943302a49454a05a2de095c89f49f798e64c3c63b49f593ea27dc8b08251231127de1258245243927d68dd919b04ba450a4f9c9f313ea4a6c13382651f8d27d64f98fc1232e09a48d149f393e627d412782511ff127d64f98fdb04ae48024f9c24d04aa094c7f249e58a3e2c824e7c00f054d272645d832c938f1b941d882929367309c2d9931c934b0ccca97406f883e1d24076806e924f16bc9e441e587fa26120d6c529193d02560d686b903ca02544d289e5035a249c4fa89e90c5626cc41489f2934b06b44d289c7139e27244938a58939f26944e481ad138e18ac52289a5104a29324e4c6b90359271e4d281ad012a1ae451549a5835a025452089cf140a271c51b8a310c562a444e485cf13ee258c4d249f78f62034c29783290e5a21b4085807100e627dc6788a2c940b06b431589cf012a20b44148a0513662a62502c5cf270628ca4e7c1ad03ca271c4e78095146e20b451849cf8b9e18ac3d6896f1799271e40f81ad0c56273c4e38c91105a2a624e7c7eb105227ac55049278fc629ea2c8c0bf217507967d281ad944e06b431986690cda19c4332865d031e079404a881f1461079604a892714622a844178a4d07fa46420d6c1e5035a290450d86330cd219b433886650cba1644069858c8b2316443198561003600840778a41143614b404a86690cda19c4332865d1cbe063c4d98a308b2316444938a4d106a2a622c8c633012a19a433686710cca19744f086330ac2006c01080ef1482286c334866512961d2c4e780d30b21273e29686330cd219b433886650cba43f40c789ef14322a820d6c1e5143e28144e78a49035a0ffc32e94f51d4d29263198a48948b26cc52a49cf940a18c44d98a45139d29266448a98948b28745024a1f940a287c4a58831104e2a8250fc8351062293250dc927136d2866398852d104e2044a7689ba938f26cc55341e5940a271c229856b14323b0c0f289ce9433281431986690cda19c4332865d143206742c64a19aa562812507c40b1b0d281604a866d0ce2197431986690cca27860c78a3093a31afc9bc49cf939e20bc41a8aa6939f29544138a58938f1f8c31784530ad6069ca0e49a380e2287a493c6690cda19c4332865d0c66063a491c15d1655118e2fe81b888b3184c502440d8ac6500a202c3991791053e03984050ba628ea04ac095029e271a202c44f08a2019c03995af1475053e202814f08c6248a202c9a301e2053c00a801b080a02745208a190a5a118c334866d0ce2199432e818f01e2158cab28a5e880b10143d6862f029e174c7a884590819248e334866d0ce2199432e89d0881b008c00d955b104210340bb4459880a1eb431785d31ea2268c231814f1bb2290450c84590cd219b433886650cba1cac4e8815b0cd219b433886650cba248c2c685c10a5a067caac49238a5a19a433686710cca1974645818f153227f47cf808e88b34bfc202c9a3029e118c52086690cda19c4332865d1246286450d89cf148a) (q (ReplayFast.packedGroup 6 0x206364945f010147ee92d9179049646b261bc21b186e47a69b68368a39f15249d951cd86664fe267dc21b053633ea325c20504060a0211cc2390505084e109864aa3770e645d8464b8c9620d44148dd2a3471afc24b49738e3625ca8d0d2df0e264d1a16ec2df02a50aae16e82aa8d831a843604fc58e9202547e2519da6424fea8cdc33302a546464198b2ea31320cc69d516fa35e1d848d8516d90662aca8b3c399011d452e2e987bea103149c8404e69a29639a24cac5571329455e41b8835175d452e41b8835182139a67348c0ca287023c41b88331a112446290945a8f6b09148bc478da10201dc3c68910871f1ed41c7513f8e06054a895c55f0c7544963d68f45a982302262fd2a50ac130d62fc85fb079524962f388758bf2200a0cbc19f0fa20fd40cb44958a82170c03980d30ef61d542a08475186a2494494890d10ea12543b6810a930b102c4c24a358d22317a302c6051469369628c80948c0b20bc3024da38e2a368614f82de87271e6c9ac8392946b28d46b64d9fab3e20d44188d6887271ec49c1879b1d4e1f0421e83930ba6354e6c78c1882b336840ac8d9f1aa620ac6d24d5382b2367c97f8da310623682320c61303c619020acc1590d72354a11dc16b1e8905666d0882d1b4a368441992ff1b4504de207813704764d740ac901ea237446c892917b05a2417a892c2cd059e429a88dd0bf231e0b2c93150e584963f02848c4cb0781421604881b8a103170c03b89d0a0fb081c10483fd078d41b62e9809ca0cb234c2c250619446359a829d05320c20afc16090aca0c352ac9095053a302459c1629064a0a319e473c503da07a3ddc0bd9084a0971f741e74757805e1d5a810ca6904491d963b283309fcb3f4c8f1953b23293f1e7bd90ab2a76419a765c2710d6254d2435c86b117d38a622884530a220252155c2ab02a50ac615881529c3b38747149085058e427a714c2d1058a480a70ed1f921360b2491d4be7950e20125edd40517b62f9c1f98c0e9937181c64d47958d1208d230bc6170fb21e544014cff90c233fa312c625292932ce8e78cb3215a0abc8f24cb3858a0ab484042c385863bec70e82b91d950b0e1618ed5058a3862161c2af055a38a2158c2c305623f1c1578cb29f8f0ac48f082c520f90ac616382c9056241ca4c7c569131d05c6072817089c72d143e144198a66115c27142ab855610627d3c7b126b20e4a7cfc50f1d41106620c8f9f059e452a7cfd053056e41b27b8c19f27364efa7b6c5a70b4a0e3a7b5c4570a623b7a7b4c315020a03e4ac64f618536054a7afc7ad27d92ef60398bbc9eb72b4456a882b159d3d5e22b8c5a9ea320ac56a4f4f98ce31ec37f8c7c9e833d04568853715913d062a1853918c53ce694f8b4e93ef27dc63c882718f5205e4188c7c837b195c33081bc84770d5411d838a8eff17e440b851886b70d6c3bf41978a22144c39580cd032e204a79ac5cf1ddd10661558f6882e705cc20c94009e0b234c775d38926653b9e5e587c098473a046118c1a91ff175c9c044938b86243444188ff09253b96340803508b53b7634b82d91cb613b476e4ee190ba030a76ec2d913024b5c13d84b69db70ad415c8e949c17195c7054ed784ae3b22769c0a904920ad45534ecf9b22115c6e24ecd8f1e1dfa764c02929213b06348827b0db53af67c093729d4b186c27a44b18ba612c2750c09528d61d2a74fd0011fa60ed47f644659d025464232855e9d3b1f7c3f08fc503793a36418808e9c9339247e14e85851a0ad4aa692ae9d07004404f4e7b81e63f0a733c6770dbe1b0c73387349cf3013c8934e6f8f5a173c771868d0f8d392672491ae9cd320cc6054e65a3d248b2731c2db1cbf511c0a941ab8d2e06aa25fc2dd097e054a233c4670e49392e7ee82572419392613191409c5b399404a4cb188362efa657ccaf19623d7a321c68f0c85385e6278c791c1320a463d4e0181ea0cba3a9c2d702a51c2e3a986df09b61c2a6f1c7f71ed537662f985690bca4fd44c084a109f135fe14f81529afb09441ca4caf89aa32ba69ac6a10cf2099c4614d218d0e4caa687c24d06ee33fe35392e899e309349d74ce9987a548c45a4cdb8bea53fa3e4c22302a50d4e3e48353052d3366110815299af1fdc6fa4cd583163a0a482c90510ca032a669c5a50b32333e1b387c4999b086c0a94ccbaa76093c971420b84163a34663c5a50b3203545e94c2f849a0ddc6174cc5821e440262fc69b0f89311625184f88417082c7674bd38bee17940dd49d7890e028a479c0050181089e35582268c9f092411a4645891a23ca1a0c81b05ea2072113c56d0ad61a2ca1b420b844e3b2476982bf041608be16d8152844f089c75285f70bea17cc2d185a50b4e0bc47a782ef05da3b9c28c8e4b1dae076c1e6822f067a1914327834117d5193e40893628c8b08bc19e83350bee17d41138ea505da169c17781db1dae392c2d185f305e214642d28f4f1da6193c1fa8645198d193e11783350b4e089c75282ef0bee0bb40ed85a50bea3d3c769834117a619161658e168683089c75282f11dce0bb44088ed6845f3b4c1138ea505da3b5c21285f70bea0f342d382ef03b6392c2d185f305e2146477385a51e9e08bc1a0881117ed0d0649883f51cf2140c0698edd02422c32117c9d71a2908a602580f900f9089e11382470ad2) (ReplayFast.packedGroup 6 0xdc13e803f04063a9c0fb84ab297507de73a803704fa00fc34886db013e028c35680550bae25eca21836717a505a625593932696027c051844500b206340fb855d098e14642f98b4502d116fe2df894d123e16fc0788a1b28aa52940ab93f529ce548c38554a5836607c45644865853e2d12385d09b1c3a3fc491e923b1d7648d401480cb0d022194427870aa8af515c0bd9516a8af445481f84db221d247e36c85bf129a16fc0788a1b04e24bbc48f84370d22515410186cf149a467480b93bd14ed2b263ff9528923f3fc484d8e1d247a3aec8cf80292a76247c06545bf943616fc43cc58127e916fe43c843d1592121ca8c82b128aa16fc452952504ca2b42564ca1b25de21e4a8c86910562515421e88a50db62b4435894a504ca2b22452c2ff05bd21e6a8c8a1b0562515c04a9505090e1a44101951d27ea21e4452551da8aa16fca8e80ff2136548e21b8265189d541650d92ef2a320ac4a8e82df05f65412a2bd51914360ac427f95231122515aa94ca77274a4feaa2bc6910406515c22793f5114b22946358a76aa4713fc15892ef28af515ca8ed51d1ef640247f89003086e136c580551daa4610dc91382f91591515ea2a82df05f6515ca8e4879a7ea12844c445bf9ef6402480585bf20061f9436f84db0d0221e2a92d09b2476241491a5523958e2c041328ebaaa3f10dc5634ac9a33e3aec1278ac8aa3b3dec8048fc31fe2400c126843709b63122a8cc2b128aa286c13886d925de541421e93f90aca544c27f8b1105fe429492e925305be136c58e55179ef6402426d9002aa274bbc2b29513163a2c5c5968531214a497426d9252aa27515ca85cf7b0206001aa82d45529ce53fca2b810501fe13fc2af90a4a9ff2c7458484371d75539e7bd90091fe2400c21b84db1aad515e07f90ab2152515c83342dfa9ce3dec07a8f8e85630b7c15854ef81fe2412a76c4371d764a622dfc5bf1ef553a62ce8518a9cf03e407f9030a9bb03fc80554d781fe42a2a65c58506ce1ffa913c42f244d282e4b78a0b014552fe4698b450f8e167435d54bb9c524f6453b93fb0f5a17d450094b9813e028c2eb816884d309a412791aea957016c07754a59f8652861268ff0a93f16743df549583a207e2a49cfd320163f0c19688bd11724be45f0cc8317c15246a48900704ca48e2a48c26904ce3fc2508c1a72579096e508825b048a3f0aa46c2ff24a1520e35086a7235d272621b89c8a25344a404e52f1a5e22f026d2c4511b4951fe11a91b0a8fb0bec8d8546b890e11b2a2fc10501f243aaa2dc4ff197f1a9c65f8e42805b00b43ca54578dbe3b42a2ac7690eba49a2a29ccb7202f4e2480b5315856a4c52a25c02901e6512aa27c04b01f6035a98ac0332629512ea7e891f01854e4e0299392a88312ac8e0543f860e3a82615cc2b27e950ee25092eea86f21a442a807aa82312aca084b0f961e327e29c8c9e93cb279458e4ed1aa765514768543181f20cba687d2fd1a1d50ae34b82d91cb550a601a810309aa50c4065541f92aa225410a528b806a4a2c22d4905806a0b2426d89050fc9507608084d529ad4e4e089809ea3831aac13e9392961f2c3c29b91c0a823047c2b24b0f963a14f45874dff814e37fa9fcc1f308894fbe354805104594fb66aa8d6708ae352a89fc071227d4fae15483469e033c046c185331b354f962998b1aa43b355429d8b06977b487469e83e51a152cfe5558b7f00ea2d2259ccbbd167e01d459c4bbd80e22ef29e2cb1500ee2b3a89fc07318b1449e03b8b14971b2abc03a8b8c9e8b3f1417a84e6956f1eb456c8f4487d30fa455b497da27e449c4be8d76a27f2fcc60983e917d1449e1f783f51a352ffe5ff8db09a4f067ca524cbb9976374489f8da899a319dc8934cbba78a334437f8cba97ff349c1fa8bfea7c31c043828daea7bf196c33387208fd31bdc3f453c9a6b644e29e3d09b22d60ad48ea5203a272480c88e53c58e021c146d353af89ee13d42fd922ca7374e6c5d7870517294e6e3808703172d4e3e9c787010e0635629c7cd750e0a355a9bccd4d08ae355a9b8d17f21560ad48f149118e6224429b6d36b158e01dc57f536b80e601c46234c3786aa30da9b4cfdd2416122c904531b9fba03cc86d52dd8dca0134772c6a7045a551439a44c5801e13125b4d31b25dd2d9e5b3845716d1131626294029da31a9c39b4ecd9c523b42566c79f297108ee3d8823a94ef084c56647e589b63b921adc7e506b5195e3d58ecc805f00bc53b401f802e007a24cc657093131ae3cc8c6a973b121c5ce4c578c96315a192c7d106492c4e3d68b12964b1a2c59247b98f7216127d0c06725b93e161f393ea8ef714a43bd4ae59f0a3e8407c8ae4a6c705ac0c9535d883e3a729a5c45108a6369274ece9d26952cae3d685cf29822caa9a6c0dd29114cee60993379052304298ec7c30f821ebc36d531787d63442989cfc527f51ece3d9929b9f8a5032511ca2325354c363a48094a5c701c41ce8184a5bf20d4a994fcda5763f32967c8291b95288e4148a231b8d4abe3d887c4a53f15a461492f4a537288c6e45299a53220dc41a8daca533369c4198da8a527108c6cf8dc51066371a942c513012946268c48d38a45b4bcc39051e9a3d20daa913c437246548967148b448ff31ec43fc522381e6426a90ec3ed07d2338a901c2cf2091))) (q (ReplayFast.packedGroup 6 0x483c3f7921324221d3c36c82b107861ddc3c988a48eef187477b8efb040619a426185ff2ada06bc27c80470ac621dc97243c38eee0f0c3f449379ba2002c60846c19d4e29dc24ec097294900e67538a1b006e00e42e793d9277a1ae44b7920f24221d3c24e86c127f61eb410191f926e61f1c1b3943b19fa482449b8b8f073a29346b48a7326f12e3e4ee8b95174629cc22b8b8e926f27f46318c6f14e63d5a360d2110e9e1b048fc8733241a50ec904893714fa0d9c8858cfd188a0e740bd8d691fba12ac9bc4c45970a20a45d74a7da3f2484c3e187ef0f622ebc8b38d74926f35dc1ce8bb08d83313c63c88291e9d127601c93bd12de483c908874f0486127440593fb0fc21f7c36088a584061b6413e8bcb1fba26dc53e89dc893b483c3a786df0c261ae49de93d90b9e3c5424e896f23f21f1c3e087b1011e203c408920708420d9ca3c480fa37635da24ec2430db209f4138855f1fba516c8cc4039a41e3a9c01c447b949a2a844178a8c807348443a78039114a11ec90691f9129a11140f5849d0e6709ac12a8fdd23321c2601f8e9088f74844452920d0d4219dc01c86df0e9e090c361894d088a10f44ac895b03d607841f1893b123a1c2423d880b27f61ccc62284ff01291c2610d8cba88f71d3c11086a10cee1b7c77a8ef91c12203c4138dad175e30443848539174e180c2e0815d017e482c4a1873b0aca568c49b80d1090e11ea704cdaf1762304c399959b174d2296908874f007238244a68445087a07ac20592110e9e27dc1108e67210a22946d35085a4221d3c4138daf114b22948434e679b5a37445d788a50a722e9c038948e9c131b644a692ef0aca482490584d3161e369a01cd2110e9e29dc9fd8949188a372c704920d27f617e43d69211040647e453987c7007209ac2ce94c71fb938262fe85f90bd2080c3488a0126424bbc35792091c12144428c8565022e06e2704c55b24163c242698da69b97313c639883518f131163ef87e11016080c1218aef97961b0690686a11ccd00e6906820314e6539c977855b22164824905803909a61b024a4ca4d153220d45464939891a48223cec79d0721229626d84d7241250ec905463fa1b61576053944a8197473c2ce8eee818f011c27d4003818e000c06541f7815e017e07794ab00bd05a60f89450806f00dc50d81f729962534222843d03d607cc158863f0f821874a2a94a502d215741b380a3037617ec622956c82d32534222843d03d607cc158863f0f82187473b9455040608840b4803f16b62294046836725c9229630e9579013a15ec9c881bb0ac6501a31fd4cb012e5154110863f0b020bfc16f80a3298612ac27b463f84fa22920b4c1690511088659a8b33104e2cb20fbc0370c3a286c1018e7703ee222411085cf0f821f1c34d8b45098625c427d4221911218743158691277a173c31f893906324c742c0822106ce11bcaba4939812e1a44448861d1cee0ac410186cf129224e41b3861d037655b44b8c581130124e630e8e7704061f0c2d28b45098613ec2ff8981035e24e24a4d2bb0dee2bbc27148918c3a16143ff88050af623620fbca1b03ee00dc50d8097299629da04bc6910c3a39dc10193fb1402025a2cfcb09166a11664148b3281bf25c452640978c3a17e49d284fb0086055c2374037943600dc04b803f1b9638244b7861308b2258c76c81f10b3e16840508949036651dc0dc805301be0d842fe839110361114210831088b33824309896f0c56372c01f82b11416028c880809b08b222442e6805703c60c443e385a50f5a1ec48484e099c1225340fb4e099b960ac40fb803f040611145ad81eb2696028c04d80590f82174c34d87c70b022d149fa84c72279372e1018dcb129a07dc60181f10c2602548424dcb8562372c01f938b0c2625bc9fc862b04de080c2e787c10f8e3c5434d85a50b5e1eb43d88b451c12131c1889091a12210829c5c01b012a38a42a691289c1302bc02993f1112203ba6e5d45503ee10f422294cb03c207ac1f194a50436054c6e58b2d1b4e32ec9c54dcb8436054c2c094ed0b7e36b45d78c111b9614e40ae898314b6067c69f45bf904e4f849c58dae83ef539c5644097806e286c04b81f7277a16fa0fbc097006e0ac450d81f727f216fea6594550abb524424ec7c118f231cc1b38827274a4fec63d41f7a99651540fb85cf29221f1c6278c790f5a38220fbc5bf0aba127204bc037056207dc04b8288a9db2ccc4138b35294b4feca7393a4976b00a403e41f7806e286c0fb82b1294a3a9c9de820314ee53b43d68bb50ba602543df869b027e2d4c8ce54ed840629dc9fd8d870f5a17e417f81272696156c28c859d09061efc34d919ca9cf0d9c3e053b788364eda48fc59d0b3e219635d933083ef00dc50d81f710f233da2dfc5d3159229dc94687ad027e1efa0fbc03714364bbca2a81f68abb13fca2a8a772a260be46c3449da5de2c442af925b24a6429492e8007091a53ba0fbc2b1051253fc0b4c2fb05bd00de50d85bf0aba253450d82b10b7e157473a8037055252dc13e803f0d22080c0b48e29285207dc24384ad093a247c43285b4a853015404d81890889247e7138f471e763cfc34094288abb157475394b704fa1a442c094a502720d9c48f84ad1db252ee9b98a76923f515498e85cf29da1c2e6ab8d691a9a3dac6b7455d9cea) (q (ReplayFast.packedGroup 6 0x81c01b82e705d2361c9a585bf053e0cd453b85850f2e41945a2870b11221b3467c470b806e077417485bf066e0b9c6c3833514ee187c40285f9254a317c2c287970f322b2409c829f06664d2c10394bf13f62c44965870a8b7f00dc0ee82e71b0e054c54a92131022374c7538a771bae0cf4a588b35176216fc30e920329020eec6094bad84ea0bc47a643c386720bb46c394b104420f0c4fb447988f22eac4128bac9e9b517ca524f499e921d3c7a64cc199823c82a52d2630e9e499236ac6d5294a369633684531f8a3692a52c6cf0daa283417a919ca91f094c8035469a4761d8491c545f8eaa1d84934545b8bf2317a1e1c0710786552c5d44ef59b0e3bd2582cb05246d2dbe2b286cd16dd4fc69f89004a8af44847d1824922392a3ea2b8833106e2a3aa2bca471062294264bca8b149620bc54e4b278a82325a510cb271442467a593d45704922c9c8b554579f66091c7f85453a8161d3c8be91b104924022a05d1b322fe09248054a6b952e2a2c41a8a4a8ecf1d9c92f874f24b927ee01b861f293220143ed85f90d9a27ec17b93d30e9527eea4c86cd0c3e20142fc940b1c52514c535925f24ba48dc3a78b0513f529ae53587678eb61d9c9344a6b9a4a26d42918a6aa8ab00dca28c2e503b9459ea7381baa0c3459c8309239048e45eaa25d0cd049243429f8d179049246b29f0d0051ef603dc7c751cfa39e402a9ddd2632757477c15e90a6a7174e2c92a848f20054e2e244848b200d4c76848931d01ee43b412590cca63b415c12590a6a37746ec890531ba23a44841259136a5430bac0ee5061a0c2459a842d1d922ea0adc928506184aa092c8b544638bd2118a170d08524ba0b848544a239446418294cd0a3057a476a394d1952362419c39491aaa50f475484d923b0e5248d2927c0f31f6546ee824911d0d4a19f43619469250d39268dd8e48a44f43bc81882cf2199484e8ba925123eb0b3c85041bda76e0bb40de8240a37746ec12582571f65473e7e9929d1f1d46ee8bd9007049246ba8b3d1af228209848cf513da49e46a412b900085c3135492b41dd85c20772894d25d22f20b3c8525091a0ce03dc8685085aa12135c26990a2a02f20447724e918fb232dc5e14c4586023a725cacb950e952bbe4148dac897f3114412882d170d110617e9199293639e21d2d1f9087a09541839198806f11041d28036888300dc2208a1b241e12fc80b920d0ec23bd4a4c87ad0e8a1d2439f908705623a44180861d103a2bbc7505017806e110450d8ef71df612fc3558691202e36cc158501794ee38842c2861f0f1e405c95a8c6e874b0e941584e919d223ce27abc18f12913d3e30e89712af13ce694c8d569df34a646ab8d591062355277acea714ed3af626d928a9d631a943614e9189b621e49044e6984923f72733d31b210d385e18082b09c1309bc31f45b581f6436a0c6c18d031216d225fc203040e12fa6d9c749012a081c1808a0c99fb005c00780a0971f1274a854441971e1102637c18f08f52e3ea658a1a90ef21dc122825122f521de8a0825d235d110601b8877088129067348bf290ef21dc52085cf1dde286c15882030dea31bc1808e9d0d222e3a637c74b17471aac5cac6b30f8d2e3e34d8db290ef187450d82b11cee080c18088770f5a3a7440e8aef8d3a2362220c441006e286c1588749012a080c1808a7d9d3a257e348891d8d361f02256c2032756080c8e084ad1d79203e6ca88351b211b0659692df1611110601b8a1b056224744af880f088225bc35c93bd0b3e0c0c16f803f0136015c3608e16888329dc4fb82fd06020c0c360844103de08824afc6f50d561a443a5930706020c0c9508876923b0ac437a8a1b04062474407895f0b9e1ae49de93d90606167c16f803f0f821f1c34d86b3168a1d2c00d92a12251257e1d28a76923b09f41808303087a489c16f8a77277a2c24452cb0d104a2c2a1f9c3f307ee2fa243bc43d14ed203e3b4876d24c51dde490950f18691ccea2b8eba8e0f24c45f741dba776076a360c70701ea1b02383d0a704a2419a360d0ed04a2434231fceb10879127608280ff2149116618182b0874b0c0421e41f7a8be401407e8f8e81974504866917b20a2460201cc3c50efa0d7a01bcea7074a286c01b8039277a1ae44b78889241e48443a780cb01463f7479c81f7093a0f0e5d88071166907de79c8c4526da01c422c40cb874a286c01b80391482483c908874f0406090c065880b27f61f843ef8aee8197090c1d28a1b006e00e435c896f099a483c90886df0e9e032c90686770d421b0c4ad891d0e0e1fbc909836722161fbc909874f241a1a8433b82430d86257c46b85cf23f21f1c3d8808f101e20a41d040cb848600e41d28a1b006e173c78a93bd0d7225bc06584cd241e48443a78ef71df609f41388a7d1fba46643dd9087056207dc31f43a5807200dc50d8ea70d8248441d2849d241e1d3c4fb84230c3a483c8fc894d088a08840f581e1126e1ccc3f7920d24261a441b38581037617ecab684f9008e128423743a58d82108c90792110e9e090c8fc894d088a10f40f581e1074a4fec3f087df114a48343e094e70cee1a84361910b12be235c1d043a58486483c908874f044224dc3f792130786483433b86a10d86257c46b836722160e861218363074a0e848fa817b06ee3f7413791988787) (ReplayFast.packedGroup 6 0xdc38c871d0e26146c71489b1212236ac98790609b5720b429d8daaa61f325c4fb85350c3e364436692b591a64f42848c837212139ee39b840105e6044473d924f9b0e29da088c1150222515a73dc2f3267a1cdc01b83470e3a39ec90ecbad160939ee28d8e291cf6493c2a1921ca49f35bc848c53913ed2d860dd81a103f1100639b840121a2433412390e28e6f1ccc254829f853e1cdc41b882d18ed1cde639882f18f5100639b88150e6e0cdc0a98401006e3944510811f1c8e4dc4281875b1a4a36e425488351b7d1cde39b9060936326c438c92df23221b0239bc037068e0aa4200934b0d1626c451088b7160a03dc39b875b215522de34585a9116d1cde07b9091215641cc35385030dca4a745b087369363473c4198837105a2cbc4d891a11661473e3608b2d136a4684755440188024182742c79b26661c74a2d4e7b868e4c3c5848b070e322c2e4188b0a8803100439ad1b322fe091c91e4401806e3a1407883470d1610043ad8a210b5222dc582440181e21a2c20085a90e6a22dea0884ab09d22c4239ac517256a2c12200c0f11e721cd4200924f20ad1cd673d9066880335bc15486a704923f4c8e786e5116e24fc39a8737101613fc200871d0ac13a1601b868b26964c3c98d917f23c63a14855531b806e4d2c345930f066e39440a992b51c8e377444852b58eb64ad2728c68b2ae65224728530f868e2c244d38b0710623aac8d08b0aa61b435486682b520614c2e255939ea56b140c6b052879826209c6054a9f801a2a7a911c7931f89484ea48920d23f209ac7ee47579fba436c9048757241916d6904848d241907de0fb85b51fb945be3488271044a0034021936329d5450e13884ab007e4bda79ccf3927c141961359064a26353643e35065a446438a733c2df1ccd2186430953aa05319ec36145b58b6a482a2d9c5b329b540868ee949d21493d3e24385649e9319dc73c4f399dea3bee85280f321d53bd608080fb20613aee07c9028931701544c54d299df63bdc6944e698f761ef49cc94b89c97392c128824f200d372e6e5824f2941372e7ee825323f134a60c6912c9a1b091c12291f899f3096c734915c99df01345da4cc1831e27f23b3c7672241313601f94410956158c04f93932721247672d8e7512392ffe8d9923d04a6402a5d6ca2128224182588c5190ac517b62f694429593112c6dc4a95a23a44841239130951f0b9c6864a6b8b92174c4c043418f5a0d0246cc5e911b127de6d78d57105e369a448c12128ad2056724811b263517ae2f594068f2f047c7244777822a34323b3d13704ae3e8a39fc73f13ed1d065478a6a8e6733e46e544a9a7fa0bd47f3429f989e31344158c52812f4ad435988150e9500de01b829f09522eb4254803705e2025c39981dd09520a7c01b8f4d0ece1ac417783431d82174c24d833526961ac43488205044a003402194eb274a4d0c7c084c7265a1582399c4a905ca00da37dc4fb18bd1bce2b193910ac90d0e3488343204112a63cb8203012e0a7c01b833506720cf4a6586f305ce0bac17494b11b0e10fc7a687671e924d2c23c81e10d2239d454a8225001a00440218cc109521ec43d58b450f760a8c2c7836c8de700dc3cb809706721bec4488797006e025c19a94cb0672054c14f873f0eee025c01b86fb05ea52c414f8797066a532c23c8339087e078496b833d04061a4473a9307044a0eb40068011002a010c6608733159212a45a286f30e82298c2b044a98ba61f0c2548363071605da564c5d302a6525c96b84b109ee16bc3e1836326a62ffc38088251ea634a237dc0370f2e025c19c8335067a080c14f8f4d0ece1a44112800d001e005402193a5036610ec0f0831301de143437d8b45152a174c366832a952b3d3c2b248179f4e511239fd30f0e7d1e5e0ee8097053e00dc19a8339067a0b9c175815329623d343b38d87152a484c75388110e7e514c25580a28e7f205c63b409795920a7c01b94cb14ee025c588930d0f2d025ea658a77040600dc04b82f50e7e1d243a2895f1d41025e14f80371e9a1d9c6c393fb012e0bcca2d4907a286241c6774cf9a61620cc41b8c7496231d9c9fd812108c52b260ee803705ce0bac77a4777a77645bc12a9468853f00dc14f877704da51423bbc03715920cf401b829f0eee532c53e4ac9806e0a7c3bb94cb14fa0b9417882ed066a0f0ca5881530e12201253eca7713f70bc440ec2ed1b0d1ddea2a829e8b7f1f1c170c5d301450a7e01b829f05c216fc1a1834503de06cc0218367044a1c2e34887c08b7f0b8401b833905c20a7c01b94cb0b7e3d3c2e9870b0f5a2074394c36726e51c2e4fb861d066a4b5c9ce84fb2ada1c2c21d87768b7f0b8414f80370b7e1ca4448c7ad103a0d9c9b987c10ba621e63489306903b4e940d9843b10391ca601b829f0b7e0bac43c94cb05c21c2c4fb45bf806e0b8414f94cb10f20cd45078153044227dc2df80bf1d761ca483382551cea429a394c0bf1d76545c12990668e170cd40a98729250e1c2c1298e75100b3f4c80482bd1ef51c2e19a815325ae4eec3948255250d0b8601b829f05c21c2c53b89490f2f080c17a8a7c8e17532c14f42e1853e00dc56494cb14ee4fec6c385e90bf217f40dc814d0e16048427c8f3910f20b82385c41f03f10a7e01b81dd05d60a7a2dfcda71b5a209c6d7429f83ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc3688b5e8b6316c44158cf88da306cc8b2843b062516ae30e93ae850f4df40c38819010a09ec4a6828686634d2c9c488d3168a200c3e185e729d10a1e40c86d9010a09ec01b82870e3a4bbc2b294c5171e20fc59681d5162e2c745878c92850f206436786d9010a09ec0c38243084600dc34b820302a6267419885650ac616ac38884ff050e270c3688bd086631a5c1018e29171e20fc6359297162e0cc49fa936890334df40c38f51129a3d4401b80851da21c7438980370d2e080c6808f5b171e50ec56c8b6f27021eac6608b448b9746648e392111fba2b6c8434187806e021434b82031d86061c40c803f061e29dc9a0862f19b61eb49fd8c090bd217e42fe922d129209f443281131c5213d450094c30b9602824a4c7ad0436247e01f913090cb4fec01f820304fa027c6268e2914e520660c38ec3006e021434b8203061e29dc40587ad27f630242f485f90bfa1bac40c8b4b1c56372c4a48865233a247ca5e8e9908fe1efc08b857b09e92d2e53b87df04062d2c68087329033061c53b93fb1d8620625a5c6cf1eae2f2a40cc30d10320c3a0c3c18726f909a67258269233118c65b081b2830f4ff47618085006e0c3c318871d1dce09f436c86cf030e2d2c04286311dce1b3c01b87130d2e080c7e3ce291e09061e01b871d0d2e061c2b2866d171e20fc8e74ee79d860c3c7e38ee7021e3f963cd8c169f8f00dc31887130e3a3b0c18780850d2e080c773803f2202079c91288fe9dcf4ff414f8ec31a0118c6761830f27fa00dc04286970406054c73a899d1da2090c36c86cf030e03c4071809518d64a5c9fa855b107e156c4fb86311dce0cc4157843723a93b9e90484d5241518c62ad90a3214a3c2476741878d2e080c7738631031e1c442b281869dcf080c54a847b171e4a5c2b24ed1806e3b9c0424ec3810a00dc7688a77006e02147688ec306763d4601b808505b23b9e34b82250f363b4e02195aa90eb186c43a8ea49da30b6434b862f19b64ff49fd85e90bfa48b2761ca77010a3b0c13d937c9d87021401b82d9068d39ee9088755241938ae8cc91c724223f749068e4b0eaa4b726e5c75d0eda4992134ce4b04d10cc6198875d23c60abc8554c5ba9ba42aa368cc5b0da131661578fd28da3023c1019067213631641bb84ff212a02542b183630f721b426d5c21d004909a61348fc29a4b40fc851857321590cc619888bd25f23f1c1578fe49a03372c7e1919f04ca4662461cc71055e478c8ed91df290619ec4614c71a156428c8539483205131a663491af04ce467a634c24d04a248e2631cbd118b2316e15780ff1fa53166855906720e63dec3728ed097a346648e392111fba1b9465f4b8f971e3f748438101241520662fe85e9274a06e40a694948a23144440c848326612f1e91c948f235d2ef67598df504a63c8249dc1e1036521969a3886480b3016428c483f830e18c63ad876f2421061e905875d24bd021673180850676061a2d8cb37106233e22d5cd8f133a1c445e881cc850f26dc4da81cd9dce2f2ca5f4187839a0bcc6c381cd05e602141998153067200dc53b899d26e2289c3f588110b62391c14384e90e2220fc21687351276061c0fc94db255a16ac371418794ee186c31880ed030e072c7618095177a17fc41b87fb192e316249dc27f21363fc48cf916b1da6475241fca571aee29645e5893a850f15842b280ed0db21cd414381f88b631d6c54a8d771ba6424429f852d1b2e558c69241cd810a0ccc0a98037144e073431784a906821eb42f485f90bfa1bac9168467298216742e98b10839b02141998153144e0c4c19c803714ee267441f8bc70e7613a42d881cd03f2536c95685ab0841073630d8631039a17fc3fd87c098b31c4438b9297168a527c35d4a2784163b6c71345b18c361c44274934b0db22f2c2b185190b3a16c42d787c31e7a1fec51381cd19292f1e042833914ee0ccc0a99371269600dc723875b192e2a5479c827f1b1e32e43e08517297e3494388852313ed2a567558b2c907f0214199873502a51cee62f873b0c3e17e441f499d8f1e1ee239dc7230dda317a042c0851cc50446a498fdc810b044419e8111066a054c9b88085141e112c39f80370e6a10ec18980cd0fd6204463d8c770e7624ee3aa8839a2f6429c15a91de8e772b5421d84230e76186c0059481178d1fae8ba91d9056a428239dc68b02a60c54a1186750cd231ac3f5882b15aa319c63880bf0e751fae5688c7b18c6204405f90a08897112c6398acf0a5e14ec2a08c6918c2309462c444b8896150c7a8444b9e822b44a79853f184a316a042ce630896021239ad1232091112e510811b1529021683087eb022200dc510893b0e6a2a5421d80851b0e340458288110eb6374c59a83350a7e14b43928d972ac6112a3f5c11114424ff43f58423006e2a5421d8d0112761cd44088085160a1d6c41c8dd2810b1a2c2d488b70956021498592890d5a063241cc811107124ee7598e95048e3c8241ccb351072267449d873909fe14b47158b049a0348cc8d4824722e933e65988b2d104a2cba4d8c8d31cd921de54080a28f6b340488e473b8c0616e439d4737a4161ed48d642db90ee4664a4d920c8223044416d873684b733e412d91988e6f044472f44018e324682088c40105e6493c73d873708020444179933d0e6e00dc1a3871d243a) (ReplayFast.packedGroup 6 0xcd414f803700aa1a2c6548337066a091416c86e90e3e1aac3a582f7175a028458285130b96179c29d854314ce4ad2170d00701e643b2042c08506620b8208dcc69074a4832065d4a9288e0b6c08d9053019619e422090da86570abc85241cda3be0abc853418d84d24664843920d1d923f72094c3031cc5046e16d81cd295104460d08c94814311442299284810b132c81840558222283c0888cdb0c5e021401b805505ae361ca5a89990c361f5c20a88f080ab04440428d8705fe044408d8037010a1bbc103934b00aa4fec3ef8fe280ab4d2c08d811119b618bc01b80850dde081c195873305b64b0c12d87ad27f61a2c50085e90bf24c8435785190a1a18dc357812909ea0634020849900aa0282286d4b90082158c27a432ba7fa0442170d0db01ee482a08dc08502220b9c6c34111806e0214088811b133252d430d82d70dde0b840578d8d0bb21f74973896a85c300dc042811105c22662088c32b02220a0c088832b05b6044423dd37d0e7d046e088832b03a200dc04286ef040e29dc23d811a81970b0406544cba10e03f485241cd839a414a195c085006e0b54377832b070f363c390432b810a00dc17482e1a696044437782070237363c08d4245952a3aac583882d1661085690482c122ed07368339051206106268dd9136830f28bc096c50d0995046ea5f87c0822300dc04286ef040e1a2c08882d7023604b44cc861b0312061c21e8d8d004226740e6418785ae1bbc112800f030d06264cc82d70d161bbc14386cf044a4d7c4e7412d806e0444a5a80848237021401b811105ae1a2c13d8999044a003c02195110bb1044601b868b023606243108111025a1b64367894d010a2d6c9a580370dde081c5a2821509d2158c28c859d065508560428b5b107e240414d80370e3a088421e84450e3a0f8c211828d279a24dc9438387080603840478f711a7104b601b868b010a1bbc38f8189023604445ad934b040e1b3c78241118c4204b408d82450222047471f4111848a00dc042812d0236062408882070d1617b410a4245806e0214096811b03121884088871d0e7e091417084ab09d2158c94486af16b61462170c73f107e1cdc110810305c1044608d8189129a04b401b868b010a1bbc38f82070221188601b80850236062434586ef02a61c843918e110b56186c21e8d8d0806007405a80b3007317fc3fd803906d517b633280952ac61b6a0c4c11b067a0214096811b006e0ba49a5868b0dde0b54390867504fe081c45b82e7133a19cc36680a30bae31ac21f94c303123a942f985ec8663040c07a90ea85c34664686915c842b07bc170411b825a00dc34580850dde081c53b811b0e3a085431086d90d9e1b442ad811306611b463678a77006e1a2c7e34621842a04b453b803702361c74a5b808505aa0a7c65282450c4218de08e87b48c4320fc39b84d513ed08560968a77006e046c38e94b7010a0b54154868b0dde079c714883f152a172c39b91792416494c10a8897139248da2e5c9f714ee14e4987411b94ee04b401b868b010a1bbc39182870d9e1b343d786af0236172c30d86ef093a07a467e935f0bb1172e18c8d290145046e01b80850d160a1c3678a770dde04b41a3811b093b328477480b3054d0b860948e9900a64eb2122d08720ce091482b412d825a0a04170812d04b602144a6849c8b573a5477b82c11c4d12767ad8b5b1ccd0e863368c6e85c304b412d8281053d0a1e53b86ef040e1c8c4ce8c6f252d061e6c6843c825b00dc34580850dde081c16a82e90cea1c849a5899d0ce62f2c36686af025a061c2748519067a158a0c3c085067a0ba45108f391eb504b60428207006e1bbc16a868b0e422674174934b17960d1c14f8e512816043c698889127e1043ea258f8e81cf039c087920b093a4012087c10102063f72073d087093a3dea042c085050e086c042803701ce50ac17081d1050e1f040c3812d0846054c3928367021e13b41d041d19b9639ea087c037010a039ca15812d061e061c222872505c21f041b3843d03a2043c65c80532766007c0774287810a00dc073942b061e00fc0c3828708890e861b182430b9616ac8cc920d23f2482488586a50cf618dc1d045ab855e230c8ca91e323aa16ac8e845cba10e42ac833909b18e242542d5cd0f12b10b86042803701ce50ac01f818704fa111418782878c423312096d37d006e0214073942b030e1a5c101827d1cea1c74389894d0223079c7148b45270223fc17040e781ce283c0c340e7850e039c088826905121cfa088c187067a061c19c828701ce00dc042869705b21c84334866127b6061c101873f044a010c3e08bff06c604443aa8bc68223108c110893b036624dc508843b250e0e2c89e800b2809039e2d58187129a206412185ab050e039c15481110b62172c3ae8c5a8223039c40c86d9010a0a1c2d586d10aca0aa40c3843d088a090c21182211cce074408884230c4224dc943800b1b2201cc5d440e78b56206436c8243050e00dc04286970406054c39287210cd21b442b184ed09fe0c3c07580e710ca16c41909199238e48447ee9087241207f4721804d015200a422488a3108204b46d5486598c6088240cc5ab050e340439f46d1971e20fc11045ab850e061c01b8085067a4f6c34b82d90e421984760956304f61cfc5de8225008600341d692d70b56)) (q (ReplayFast.packedGroup 6 0x4df40e6cd8f2696081435886db0ba611ec38986ef270606ae7318153044a4b5c006803f29d6074490981cc8237004c178801300aa0bf435a80370dd2081473186970356046c08e8a770742186c95a411b85fa398c34b94c90d2e1ad43748205060e047408d828525460a1e3e080910f1e31ba142c54f1e4a174c05085e71361015619d805484d312647bd4215842a428a0e6c757039a09a414284370eca19ec36486c3091a1a84805426984d2428a142d23d213637a48ea4269a4b237a48ed40cb85f2398a02ac0cb269601540098037040a08dc0f3cd8f233906ae009830728c5047635a82050e9250fa065c05500261ad401b874905fa0c1c0654055802600dc11b811d00aa253453b81ab1cc6363c14341ab840a4d2c4ce92970d2e09c413786732712049c3768c2b19ee32e475a4055802600dc17e80551cc506262ce85af298104760098237040a00dc08e8e630dde0bf417c934b087a29dc46987191dd504760098237040a00dc13880552696253453b87130123234c3e0405584e21a5c11b82050dd2382453b87c10ffa1e3c22540138026015401b81e7012212a43a087330312063408e81ab068e0b643a4874506820bdc98e80950fbe47ec4b98ab6823b079c2548741002600dc02a86e90d161aac08e874905ea3a8208ec055006e024495184a903ce06240c68013023a021604284ab1ccd06260c481ab0122079c25487330026015401b86e90e921d141a082f5066e17a42fc811b0f2e119a0d5c01303ce12a43d680910e6600dc02a86e905b609a448f801b0e8a12b20c4c4a9006e0154537833700aa00dc04892a30dd212a4961855500261aac34586e90e9204746d98095024e12b4731409180aa024417b809103ce12a401b805503120cec0c68f3904fe1f0419993d6831302440f384a90e82004c01b818900a90636360818d25be46420c6cb0b160d062619d874906661b542b193d705c102460098055006e024408ec7490e8a0c2c18180cb8236398a048c4a9006e01543748091023a054c5378721279e0cc434b80ca823b00dc6c78055002614748e640918122047400980550e923d7c2b1411d8026015436c87490ac50246254803700aa1ba41c381e709521d0401b818d023a1c6c277854b09d20254009862f00aa1d147e293210ada02442ff411d831a0474154850d0952090c01b80550dd21c7c34b83a503110636154850d01e212a4121803700aa1ba414281ab13321c7c26684ed0882000c42d8863117e16c4712818c8b6346bc8ef895521d9143600984a9006e01543458a6f1b664732254c50d0952004a28ec749012a081c622450f9e1236446d3851d1b71143602a80130e9202543a280370dd23f9c1808e6304061a5c78244e3a3a63e020f3c013006e015437492ff03ce0cd43908d8f006d0b863d6914a83cf5064009411b8dd2080c34b8ea08027046c53b937d0026046e0f3811b1299004e53b803700aa1ba435580130d16046c271827d1cc6081c17044e394ee00dc02a86e90d56004c345811b0c960b86170866d1e09079e08d8013006e015437481e71b1e10f418084e3239a1c82271c43d06160c04731937d040600dc6c786e90d5609f473382211e0a19b459289b6844316c411041e78236004c01b80550dd229dc12281e70606398c101869709c6014c01f827d0f821ff43c7844b0d661f1ca6d906c89c71ba45c7850f28ba1d2c2b184ed0d56174c5a941e7848a29dc08d803700aa1ba4733808509c61c6438e84e703ce2b642b0874707424e1a271c11b048a399c009803700aa29dc6c7937d0d561b648e082871cc511ee46984e28237015417b801300aa0ce419d8333023629dc4ce8153048a0bd417580370dd2363c3e08ca90ffa143423d82032856112c79c87470ac511ee01b8d8f048a1ba43f593c7085a05fc72385630e8e112c64b8a571056291a225ca7718de4ad208dc013067229dc199899d00aa0bd401b827b260a186c08d44159056295a170cc6f1795046e3cd935f102d004e02a82e1002656a408d4129a4b6401424692528237004c170805514ee04a49be80370d2e080c53b86e90d561d2c07180eb0a1e0914073803f013623fc3d58c6f1689004e08d801308f50e9689b876d225906360c689391fb90cc6198876f0ed6483208dc01305c2015408d937d14ed0cc6905876d24b5096e6bd8f008027004c170803700aa1ba434586ab25461d2c60e854f1e4a32a438f80a10bce139c95a4013802611ec009825b05c2046c02a401384b60b8401b80550dd21a2c62186ab25461d2c23e92a90e3e004c680803700aa1ba4170825b18861aac3a592a308fa4aa4345871f0026399c7ad40138d16079c05085130bce17cc2fc92b51006004ca148e6884b729dc9be824505c2015412d8e672882021212dc03700aa1ba4355874b25464aa4122829f05c2096c0f3808485c3015417b83a5067a0e9419a803700aa0cc41d286e9082a41847ad815305d6112c72382e10e7e363c65488770a1b174c6128b9485c3363c65484cd09da1104170849901e6132e868864521d112667e982b51f65110683390a71ef6191485144158d2e0b649be8720874b0cc402a803714ee0a7c1d284150d2e0b64a158ca925ae1e6c43a81210ecd10561d28815053d0e9614f834705b24182198c03700aa1ba434586ab25461d2c612847d1952) (q (ReplayFast.packedGroup 6 0xe3a254cd11073631f220bc21b019a042c03391cd05030bec1404171936605c420b41098a42042211bc523095107de11b81f68c43122ca0e450f8b4a188218bc3d1062d096e12d850e8cf303c45934343868a0d0a32bc0291bfd192e13787088c7f1f6432b46378b861e32310c5990f8d18563d793748bdb0af450c45459dba4fd2128c2511cf11196026854481db119430a40e581da025407245d58fce50822e5cd3f1056350a049c5d5012516fe21092148b63057452d41b582aa06d22d4c831104e35021dcc79f27510c5e1f38317073a0ee22cfd10d243615cc91445918f5a4a6c3c987b28aab367c6b3451d87e23dc2286c0770a7a1afc2ca44e5921a25e43b843e987d2070404a4109864202fc06984bd0212139443685db0dcd05461f383b8812705ac0a88093032511d606983c308ea1e9c9ee44c9873651ba263c39b15d112b66b588251ad112a6069958710da02fcabd43f98b3e0fe445244998d7a1e040b7447b80e653da225cd51104a353a1fcc59f105a20cc59b43eb90662eca1f4c41b1d390f0e80e877a874b05741f58ade847f1b8c11f43a192ce2044ac34389980a20946034387897e2e220dec60903790e0e4e992c706490d1e79e94fb0f390a7614e84c886631d1ca3843258a5e23b2184c53b0a823512170c60b05b7067c292423d8d7a08f2143c07703050a165dd9507187108fe11f8e3d19e909de0fb8b0c84832fd41fb8cf28393067c19281c883ef07dc55c423f943e08fa0b8c30328cd05b60b68170847f3c345eb423d8f024aba11bc3ef07d108ae1f683ef17bd081629d87030b2107de1fa8af0837b182c0ac41ab81fa040c7b74129820240ba070c0e12072040487e40e181f603cc85e40cb819641e407d902c819703cc08090d680ab14dc580403785ae4b5a009c01300aa0bbc009805505f6398c009805501960c14184924f01c200dc01f801300aa01749be94d927063b2a01bc01300aa0bec09483091cc606ac11e93b714ee00dc09480e1053e1a5c90986db0ba64e0a0d5c05500260bec73180e1006e1a5c02e94eb2a6a199410283051d3a04a40709213053d04a600980cb00a904769c5812881c3004c02a83050612361c0658a77002601549be823305f63b2c73140cb860a10f2048d583193101860d383cc80ab032c00982f1040a0154139934b00ae06f407081ab14ed0156070801301960bc4176806100aa00dc6c38a77048a3ce40488e85068d0246178934b040a08dc19980910e221cea070c01301960bc410283392696047402b81bd006e50ac19a815305ca0bb4030805510721fac9b88755102231ec59a8dd3087e4f1c1309057219a453c9be8d8f197203dca5387251bae1c8426384ef2902038494341cd8dca08aa08ec0cb006e0cd40d5872502a60ce400982e505da0bc4030805513f6088408e8f3925ae13a465c8cf71621047613488390fd64dc43aa881118f6419459a40cb8356004c02a8061019604740fb81cd14ed07de0fb80571b0e1eb417c891f1cc507de02b82fd07064ab43848e62839b004c08e80570196018402a89c304821adca6d85be835701849be411d823a01540d5823f03ed06ae733811d141e018402a81aa823b004c17e80370dd2018402a8e671cc61a5c08e81aba6fa0882065c061002606ac01b826f046e081406581cd2696079c53b80910dde398a0e6cd8f040a1ba408e828714ed032e00981ab04de032a0d5c1ab00aa07dc0e6823fa7fa08fa0fbc0551cce06320e6c013060e06ac02a8fe7047d06ae009823700c218fc0098205006e363c9a5919d00aa4df40fb4061835600dc345801300aa0184178934b039a0d1c53e871305c1073601b81ab00261ac403089fb05e21a2c36d8055066a0734392956304ee015ca1584ab0b5239ac2038efd075a0da41c488471cb23d2c79f85030eb62b2213bc03700c20cd40e692b90dba06ac00986b113f60154110873f02a6108c17282ed05e21a2c36d85d304ee08948b7800d29d60dcc9a18363050a0f0c0388478850b3dec7f6900b1fa6400405c881107f109de9e3826904be415c07990cc839b004c01b81ab0d621a2c36d85d3039a4e0c73541cd8026018417886b1035600dc34586db066a0154102934b133a4a5c39d84a5050a054c1728f391c8e4dc43ad808593ca2cb2030c0370356004c358868b0db601541028061039a4d2c8ce808504890736358868b040a1ba408e83a105c229da030c013040a00dc34586b10356270ca75801b00c246747358055039a07de7338220839b270c0308e6b1cce0732030d4eb00361ac434586db0ba60814374822718862d1403041ab835607dc9a5801304ee09d401b868b0d620154102919d047f399c12241f78356004c13b8275006e1a2c3588055040a1ba408e83a114ee091423d92b503ee186c56c41ab802609c413a80cb819610f208dcc591ef5015608d8013035620740d5811b00aa004c01b823f14ee0b6c14f42e1840a1ac436d85d308f50b6e9be833702a60b941768d8f0d621b6c2e98285278e4dc43f5842d102235dc3ad8e4702424e0c67a94eb073639345c442858ba650ac11292d727062a7a11fc33d0355074674b8ec71da906ae01b8013023625340e88d8705f2398c34b93b72696015407882050356100439981e70f5a08fc358891f242507464a6805514ee046c0788013006e) (ReplayFast.packedGroup 6 0xac47458a2f0b22084a10dc3d707a228ca0c9c21b0326021c00a86690cba0ce411287210e6d086e04380150046008432e801b04360ac474587371306089210dc193010e19a432e872083273f9430f9481010e1ae421186690cda19c4332865d1d4e1ad4391818f0a022a3400589b68133537c0f58098813f10d40094099812a18b4548866d00460264716835f0dcd02660f68099013e05349d2819314ee1eb410d82b10cda19c432e8fc50e760bfc411421b8cda19c432e8fc50e760bcc41141938cd2197438f409f829a113c04a862d1522005422980230cca197400d861d2b4213d479585470436027c36d8192813319a432e80990c3a1c8473b40998cd219743938737013202860508e2906060bdc158473782a607741dd85928133197400a8225013215920c9c5d703251cd638986690cba028471493cb06060bdc38f82b08e270254227845315d9037e06f8321063e26a2373c14d0f360db2360c79f146a0dc20cec1a7033a3a6210fc21f0dcd1ade97995808d531b64643405183b20144354884c8d6b1e6c35a467984aa3ac231ac52f0a523532311c74f0eaa49ca300d1bf0492408a2e0c75d0ed24a0a2dccfa120364c947db458d8b1a40ac16890ce8b1b0b3416590368b07160c16682cb2099160e82182d1223d153e156903b0ae641da264c2c50572441c2b991c888a30d8c2c14417a246521c39a43bb85d60ba49a542d78b861322043ce89010d075e9a680950a9e38a20b2c44f26220252043c7b7010e187c3cd935f02ca105c60b843b072505967228087087a1e6c99987d91d4e1c4c38c89250812160430f935f1c2a2a0435c82db043605943328451012a063ca178a8d011e26dc4ee89fd0a3620544294165810e3a9c30f935f0f360b6c16b821b087a0f8cad581390e261c6499984090b024df470a8a810d723c149d38e6d1d221ac42b2829b014616dc187820f019a2ab41dd8b3902ca075c5c68b4c82cb205431a8edf12864b14ac281c702ca2d9a1ddc0871502187c9af879b05b6086c20493a701461ae470a8565087a4bfc14d820f1d4e1c6473685b707c616042c693c50775163640a87370c6a1b047ec87b485370a6c5878b1527ca2cb22c3c2ff0561105e20b85848a03163478244c18d023af220bc2d905b50e063e08fa7268632dc35b4335a71251d216dd34528890a6e64f829a8543458cac2416382f2090c0388162853719e46c885351b4d075e0bc913f02c5068e69c8db905b6369a043ce450346021a0dec0d31221068e0f9883e810f021c0d1858703ae34220d1c587010e20640438e8c832f04f409d8844810f1edc0cb8587034637543d48627165e0aa42118c0d02ca0fdc2c094cf1b8e2eac2b385bd066a021c69d87d11cfa222c446888f1126004c3658883119e165c439899b07c20764239881311ca23ac63a872b25f2250410d93ef10760e044ea875d0eb60d246dd841723d2146430384c11b51068e3db82a1032e161c28081a30442205c2c081bd0f9a1ea419a83f7010e004c3f888250f4e10f46e28da7033e4efc2b385bd0a4a222c4468893117e36e43658883133612ec2ba81d910263b3c39f872b0db2086c57592a4834714042c082a1032e161c14d8221102e004c3f887f5104a1e9c6e293bf0b7a222c44686cb11061e5c0ec81390e7e52f410d81a31e5514062c082a1032e161c6078b311b9218242de808717b634f4452888b111a2374365888303b231dc10d91cd23d20a341a493e68537187419a829a8543161c0cb82a1107d0eeea678aae854307ac23c429b87fa0a6c4069458832f1edc0cb85870e11065e2c38423066a0a842dc8581010e065c1dd882b088a002c69f8ca3258a250c5d38dac87771ecc1dd8444832f17040b28623166e2b9c57d81d50f52067c3e88ca30ace180452d888d117e165c28d84bb08e614040cb8b228f67350c3d98db08b730cd40b28587084616040438221087a11141f1800b1062209c2d48dcd0b7236ba406d4d128f116e60cf880c85430cd40df85870846021c150858111fe533c22288c3174a002c96285b9172e250c9f942a18b0e533c15048ffa99e2aca476cdb1105636b2469c15703651ede19a87b691872dec5a193bf16d922fe3148d271cf922de3679590915f1eac3e148ad88a2113c25748a5981e4efc685489786e204cc1b5489192ba2b8243bc7a111421f043d788ac90cb1ebc2e9958e907f0cd4222481d8f4e209469e4819811e20946854817904a302a3a2c5410e892056301860102b11f9e3899295168a01b23dacab510562ac23d9d2d1174d16260ae85232b0e540443f858903091e9e2d48d3888ff11fc241855e85c713b4171447988f22ea23cbc5bd0af11e363f89396854320c415045b39a0a0dc22c1c36116d2160a0c9c5b303251dc6164920a8447088c171401980323a0a3b3c97b115e1612359c3fd0f364df4753935f1c6a1aca3abce0d0f3623fc3d594450f5e4d64204836d27ee0d7c73a802312e9021e1fe80868e8b0c9c56e41d783ae3442111c2231b4219ca384c709182a20ac608473b8cba369239bcabb10562afa384c831104e304a373c79f06e11b8e03a89d08dab01d48d146d1930215ec1b540558a860152361c52d1ac11026104937682db10240b646c19e362bf235bc5d318311ad63eb93fd10064c243e046b38c3632dca7a438f86b2)))) (q (q (ReplayFast.packedGroup 6 0x34e448f8181132e220c4678bc906fe36449ea8dc50ace16f4028859683031f443d488130e56551c3cd8925254903a648881530342560c1098ba91ade2a2c6dc80e90272055c0a38dc502e6159c2de808f03020fb43d4839902be21fc466934906fa20a46c883491ba21e6c753863f0ba61c6638c87e681d306840dd40e58342560c54580e501d2051c32e49378c3e29da3b3c80b107a29da109c80b1222054c6b78a8b04261e6c3b3491f901629da488cd6f122237441eb801292234dec6b78d3907a2004a480d57d02a523fe40c87c48073042c11f401d810e054c47f82cb0b3e0b147478593288e1bbc71c843d1b1a100c00e80b3016a187c01c48ff810e054c2cf94470b261bbc00988eb810e07cc24e48dda08e0b1c826459f8f36167a46ac8d521060ab483748d5858a0ae48e148a5914a213642682c5055a3dd2452c8d5058a0ae445248d5a07a0ab4838817b2075230e5548b4700ea2dca456c5d917cd22968e2817b220d21367bb82b91f9d167e04385850d2e3b4c112454f909a153c16282c72172430c2b99040899332cc2648e571a4a0abc884857323b5153e2cf82d115091326264854f15090ea615d82d1075241ba447d2a518be0214857924d05a249c2429d2fd17c1213672b8d250592445492b857324d50cd637a8582802b005419a47e7802a1f9a111c015044505b600a816c8ecf00543b34347802a0d1a0f3c01503cd144600a851089c7005427146a3802a1a8a3cec0150f39076e00a81da908b00548ce483f802a3f3241dc01526b9208e00a897288030054200481d802a32c209bc015026d206600a8b4482e700540b94817802a500240ac0151d39203600a8a7e8f6f005453947b5802a28323d9c01519c91e9e00a93e281bb005406e4797802a25d23c8c01516251d6e00a91448e7700544d743fb802a0fea39bc01514011cd600a8c568e27005465646e7802a2f0a35ac015179519ce00a8bbe826300540984671802a5052336c015271119ae00a93a68cd300547c04149802a0522332c0150f21197e00a93468cbb00549724621802a4ac22e5c015257516b600a92bc8b53005494b4591802a4a522c1c0150ce5009600a80248ad70f5400945478eaa401a29fc65f29c114b629682cd0a7e3fec1238fc88a7f097c12491a48a5b151c29f82530a5a45c229fc53f228d151e7dd853f85a23dcc827825320a9086e894821b059a0b4482e452d859a0b4482a450b83ba0bac2c94501890e1b6a273cc6d1a96357c2938d6e88f3040c6f4417faaee05fc58344538d0a188219fc33f0b52172a227c0151bf21c8433586e92339111e5bb8baa87774564165907e867f207469d433381663a6210dd18b059642ea0e0c5832405064e2468ed6831f07ac0bbd33f08f102160c78177010a148c2968da6810b02140c7cb1f031e14ac2978b1a831f2c7c58c85431b3505de6dc89e50a7236720b2d1cb20f60b148ef414f840e080c2738e5e82970574ac282a1111a10dc9c6410b8c26078ca3240df9ec6054a050c015040e332204ecfcb234e097c8a440998596455204ac015190206cc0a592b080df511c011c43b082d0086a228ae31652089200dc0150b0a363c30885cf1cd90056334866d0ce2199432e8021002a063c546882f106a2a8497f8a98802b0054010850a802b006c4a6865d0cd2006c0b280870e4600541a282250e6d0086522801b803602640c989cd13ba27fc04c801b032627344ee92ff105a278a00dc099012a008c00d80a10c26053c05085cf1e2a01bc227809501420274a7c8193004226a451d8a5900e61504107854901be209452a40df93d2113c04a94f914762964a628e2d195628ac1fa900f08221082010c06f0142027401080df105a26fa06fc44f012a53e44e080df105a299206fc0df073a0e644168a031eaa289206fc15d012a18b4229856b105a2f2443f92c5090228dc51789ea80df113c04a80a1013a53e401082a9032602642238a4d134226dc52f807300de27f49ec8323073a146c2a48a6d02ee2a8406f8457173a2e4c7f0849303c604f409d83bb111a21c44f78fd71946043408580a9052203446db41778c260254011801b029f1eb495f8c8f03c607040bb406f936e028404e8193149a008404c8735012a173c31686710cba0ccc0a780df15421eb403783e91799053e04a854914da113ca7c8a5f00e6115c80184351fc1037e41489ba813b173c04c8095002a006c04d809d0a9a1b6445640a19912235454680a10a7214fc53680df14bd02866448a8d032629340508835137502866448a8d032629345e28943258a053c54c8e2d146212044f7833f0141053e6448a8d032620d452640df812a113c229861d28490086334865d00421c8439181930e264bfc2d686690cba008439087230e2638b40a9866d0ce2199400983d113c102864178aa08043054c0c98099002a197439b82251d0e00844d489cd149a28f40a78703017e506c72d8f828043064c0508e870cba005439b822502a6037c04c8095003614042a6809d004209b413d85471d4e054c2278a09043642a4804925724c646c42468645017e26aa2a3c61329ce51e2010ce8702a60254316801508a615ac011802100360ac470e8e8b145e2824219920e8a033a1c0508ad9002a197439b8225012a18b422784530ad6008c33880210036159436c928d1cba) (q (ReplayFast.packedGroup 6 0x6fa1f2cc2904450e5e0ae844c82e305c41cb861300461ab41f24397872e1e8c0114397872e3cc45a043e5810e1e620b8c5b317620e5c5a093c1072e2d042d98bb1083e0e5c5a083ff02e2078c00941718f722e141ff8397168216cc5d8898702e21f6c0478b79050e4e6c1f292508fb7068474c43ff872e2d042d98bb10fb61ab45d783d507ae2de45c283ff03c205c23edc087170a0e5c5a085b317621ab45d783d3143a2de21cbc6ad0fb62e141cb915700450e5e1cb93bd15611f6e1cb8ab103de16cc4c28bb0872f0e5c3dcc7a302d90e5e3568baf0b662ec43d18023170a207c5bc87cf07a60f9c2e787ad13b2207404793bf0a3a4b1414688f50f7210e41cb8e6f1dc61f1c5a787930d9e3f1442247b9970a0c741918715169d1e8e31986ad175e16cc5d887a3010e004c4a5928e8f471ab43ccd15717091ab62d992ff176116ce35685b3170a276441780230eaf1e6c00d46ad897e16ce2d98baf0eae1e6404389d90e4e3a9c3cd937d0f4e1c5c07493590d5a008435894168f33276403747578b664dec5d745b3904e05b2228d37b029a1d5c9be41a38b921e842d9836d06e21b6422841538346054a154c2a91159008615480208f2f0aa4421444f8552113a29fc2a90a7d1e36a2c81528b670aa42d942e385c6054a043c08702a51d9e1548df88eb70aa448e472785522672392c2a91ce51276154849c8e470aa498247219e8a054a38ec2a927bd1c6e61b81528e3333ec0a94715a39a054a389c82302a51ade154922c8ceb38540a9463f9b46054a313c2a91c15185e15488f08c1b0aa495c44678552119a18cc2a90631176615485d88b8b0aa45af45b9855219d22c9c2a90f7116461548ca888870aa4221458f8552163a2bec79702a515ae3ad815289930aa46c6441385522a1a203c2a9279d10064d2815287f70aa4a1143f3855239d21f6c2a91bb90f6e1ed815286ff0aa496b437d8552248219bd2a702a50c5e2c8815285b31c540a942d585b2054a169c2d302a50a9e16a8152844b0aa4112429d866e054a143c2a90e49088e154872684270aa415341e58e36054a0dfc2a90e4106d638e815283471f643fd87188323262430685c518421e64a62861703224b842c280450fb613b4a0987e70af9005600a8152832352b43d18e8081db05b401180ed277a3e9455d40ed81da4ef459a40eda77a2c241fc80ed12de3a9c38e81531b6a2ac44da8af9062e1e9c56840ed918a4f6458483ef12de2ac44da81bf163a03b4590854d162e06440ea946108ae36d420887a708422b449cf8077201d06463cc94c5295a308a076cb1d27b2173c4da861309fe12f42af819103aa1e64076861725c216143f387db0af906461f7896f1562159c30381911b6a2be20c8c7d1117d037606e8ecc8303088c0a9416d8d72008a028cbaf00e63652011c16d011e008c6e88051010e054c545801307aa0fec69c416d80a2533c02880231ba2060469c83fd02da50cc639416d80260144043815317520e6c0b6861d004637441ea8d3928f2554409c8dc50c121e320b6c16d165a008c028808702a6369c3928cbb017e427a0c0c0870ad6054a0b6c05103de008c6e8808702a6004c1ea81e51a7103961fe806080df021c3d38ea726fa19ac705819080470394011806f02da008c30f805101ca520460592ff1ba6021c0a981812892329c69c892105d60ba41fa82e7067a223a0c0c051010e039430f802300de25ac4018e35124a1614ad582eb0bb20b9417487db06720cf465092a518be005c33a8c731dfa02142dc416d80a2039404381530b261bbc6c7872280df52d4a6540238c3e0144072948118164bfc6e9808702a605b469c83f500de1e946e2801305660ae41d880231cc623549fa836306c21322011c051010e054c19c859f004641620abc3390b3d01be028808701ca187ca408c0b0302388471a86931952055c97f8dd302da34e41fa87d11b4e054c3d28dc50c0e004c0378fe920ea02fc596406f80a2302c043815300de0144a678ba90bf6021c0a98a8b043a0d9c31081b303de10ec59688a50346014c952418182ae082c97f8dd30c3e01440729481181605b469c83f51b4e021c0a98ca103de2cb405f8e1920ea10ec73186b7056105b60d38ac12a220d94825415781ca0144043859f03ba382c54580e99b1e1e6c336933281cb0144a678051151603940d081e1036a05b2072cba9181605740748d39033e0394028843d07c6070c446888302ae100c047415781ca01444a68b2d17521e946e285bd151607643d38c7281d303944e2805081cb0144a678ba901d24ee40728d39175206040748051151605540ab8dc525fe0ce419e816d1ba631cc5968c0b07e6076e1cd892283032ea4028808f080e03a6028843b01d20e4c04740e981ca34e402881e1181610ec7f38dd31946223444187a51b8a16f40f78b2d03b20ce463940e58c3601443ee81a71dd210ec99983cb06ca51e2028c0e900a2374c072891102a62a2ca4c8713080103a60288dd3287203966e88d6f01ca01446e9891102a63d8c69c40e587a6004a028c80b14ee35bc0288c0b04262ea43cd85811b8a0574488815315161e9c70a95ab0cd631cc6d381391b220e741434051901624dc3b38b2d0342084c5d486271222054c6b78a8b2b06039407484ff17420a7404781db07da1ea41cc815f0826) (ReplayFast.packedGroup 6 0x3c7421883db185e3afa1edc56d0ade0f6a024c4c1135e33345e9836106ce010c10185a30b4a169c2cc828d05ba26fc0248e231de23c9c05480350526089c7658f2f19d23952149c5a30b3212d4257802500ae3bf473f404984062f4c021836706c226bc66684c1137e0a3416e87c9090e16942cc88c70f8a17d42fb828d079e021c101856d044e1ac476594eb1cd6160c02486dd045210c439783b1052630e41328e068e5f37ac72982651d7508a679d8e271bea3d2c72c80350152099461e8e6104510a4e2f985a30a3207fc14988b111662154473872f1c4e37d416f826517691cbe043856908620f7c68a8d171872346c51487850f0609944a9872f1c09231e1018bd300860d9c1b089af199a13044df828d05ba121c7878eff1dee3bb470d8775006a0ec44e482271d9653ac7358f0b1c9e01246f380f311aa22c44638855069e2ed41cd807a939313045e9836106ce080c02189af199a26fc14685a30b3212d42578025029a192a4dfc5a50b321f1414682dd044e17b414685f70bca0c3c0a68cc5037117b64e485ed1dee389c7598df5137e3d2a4e4ce231de23abc6f78f2f137f02a41278aa68bdb021c2f689bf1c3d17b62fa85f7051a0f3c1d889c908622f742f649c9987233745ee837704ca37824dfceed1bd63ab478f80ff0862332a2f6cc2d19ba0e740a68b64898326bc3e48ccd17a60d841b3806d090e080c2fb85f50b4a169c2f282d305aa082c1e78807137e17b41c884c11e8e3cb478e8e3b1d7e0ec41bb8ce1185a32bc12984ab1c0517b635882f1171513062f68f3b0982389a2f6c5a50b4e0e444e489cd0fee27442f68e1f139e384a4e8cf191d72273e1d8837719cd27367ae85ed1c81272671185ed1e4d26ce2d289b293831a4422149bf99a62f4a4d9c5990f8926be2d2859917a60d9c3e28bd306ce010c2d28691267208923f2ca8f087d17b601a84db0bda1f9249ccc831d451aee35d8b8a8227022426d8f5d0fee3cea044ce270fee3902012c5f70be615bc0448113016e0092260c0a9098101b62fb85e5037617cc2f2806d09f50ab6156820a80db16940368367267220e2156c9391c4e0ab470d493985720abc77b406d840617dc2f9856d0b4a17942cc84fb0e2652f41b3806c9223244415c89388b273b6c1598e0e803b1e6c00e43819366454416589ae803b007404385932abe511200ec06f0c3a021c1c08e11003a398c4d586170fb210f42019444870301bc71a8e990876021c2c98381288926ae4d585aa83eb0bf40fa49bb83e6004a0b2c16505720abc90649b792420b2c86549b38fd60ae44d7406f810e0a1c1fd806e936326c415a82b9220926c688482cb2205247683d891d214d26be3f59075056641624d5ce1b057e383a4d4d20b059645824d2c2bf20b50cae8ee832b24150eee9b883bb05720acc83149a198ea0f54620499f982a0f545f549119222426a4ced18521660b2c928408585364f4c0424997a4760af484d4843891e210c9224987826a0d7a4c2d35b1f5125e628d8085094a0a6a242cf410046318429d8ace81d71214075851292eb257411249738b3e26624b5d23b04aa46c24b3c2130cb2199c010495d808606ca4a4c4130bfd01962d385a30ade019247ac8f521092506931900904d648ea49dd0bb057247ba48fcc8d010d20e634b80430449026641c80990572247a49cd14d20e20b2c8ea4937a18249a41659192924340b481582b32061247e159905e84471bbc34b8222923b0ab48474911a0e20acc82a48ff85ce10fa04cc09920f516362c6922691eb23d415d82b3230923d68a882cd23d521be1ce93848bbb077ca3644198bba4f0c20c466590da4d9c43743b783420eda30cc6190cc919be219801286b719bc1ad46e3881223fa0b1c0f102c51b562a086d48a4f149c37146c3840e1b0a11cc6cf047111e63af8478812b07b404a42d782be0b5a1e2c77d0789172e01d9520866b081c19a44c98992021a1aec40f2a6e172c1e585d506ba160a104c2090ef2160a074c40901d107261fa81c88a23144435146378a4e18da221c409088501960328024919b311c5dd81ad18951fa69b68b3e878b0f143f442b79986082c7a382b71d291e8e75f8ec50fee3aca37cc5f50be61be46f18f428357129400c8ecc820b041400388cd03550d6e334835a83571e8c7c54129820a083c3d181ab1f150416094810491e305540a3802486df0d7c1b742c7a1760b1c8464801810e53346284009990620041a6834f0012194414b48d58dca02ac14c48cf809a2024a9d48cd83563da400346f99ece3d942ff46c38df21b0c1be41ab9ed206aa19ac6ab06691186192886d258a4d8423048ad90622fd2447c81f14ed12268f7907909b647b21e4c489006a19ec26a83c8908712342448ff68f4703f407b8f76825303ec3d14105ab1a041409448238a66352a361c65f17b1150e277899e86170c2c7cf452b8ba6156a186c6ab0d620c3202ac52b00aa05fa295c52b160e14ec011452b8a7214dc58440558a8614acab180551aad14ae29586c31611150e0118d552ac614aa297d3b714ed14ae2958d5f0a5e2c1a295c5430a562c0a40ec023269e355a3f3c83300451f6ea6085908f731f7403047a39ed25634079908c8deb1bd410947998d2e06fa27ac5570c1e13d2356c6970f2d16ce35a87c089eb13dc27a86970986))) (q (ReplayFast.packedGroup 6 0x475c84f82b92475089e246895b12c223f442b81c5017e33ba0dac53f0f2e1a8a0bec2030d362052074c1f3087d00b635c8ee30f4200b4771822705be1e7c17180e90cd1056e9d2834081d3284c30992bf27b2146c2e78f1512de00b418a93bd1dc61e0411387ad0f8e19cc45b886517461af435788fb0d620f8ca8a930b0abe17bc2fe93b7297a056c09c836702fa03a40da87e908720b741cd8ced17ae0f0c67540e984520a4c0b880e908662882149c39d07322edc61983c3186108a605b839d07322b0a0bec7ad04520a4c182817d03aa16f44b485db0c1224ac55e42e38fc20d0216fd3d90b9e00b49de8ee3044e1eb477782df10424fec17987e10efe11fc33442df9dc6089c39e87430cd1073e13f87c6805b184c01681cf1435079e541876d0b81073e2e787ad0f8e3b8c34d82270f6a173c31d802d277a1e843c981cf0b0623ec35586af10ca17e44c081e705fe146418b41e7805a0ac20e7c661108a0cd4158402d805a173c3d694c11dc6089c77791250f1e20320dac7ad1692311c5638c4b078620ec5dd402d8726106c117828d07b6173c201863b257e1eb4a6093bd044e18bc3e3867305fe10c42af81b505c613a418083c103ce1ac4367944302b6073c4b783e9005903a64198b50805b4ef405185cf0f5a1f1c35e86b908c200b451084350866456c9ab9196805b4fec1138673277a00b456280e915a500b673382df0866456c86c834f232e3f6c01691fc88c3028c3f484611692311c5638bbb0ef6312a230c8e908720b741cd808f19da33ac5eb832708c10b760b8832705b910e626380b68863089c33985cf0f5a1f1c39b830127f5106e771841b06ce4e9220dc2270b9e1eb43e38ee327f623ec3748668880717a459593fa87b7336c2e782270ada1eb4a608fc48727173c3d694c11dc61e6c2274391935616ac16282cb1d1d0d3e902843524790d1e18087b485bf10d416f40e988361f2c1e980e910661474047431789f6157a183c2e703b905f60be8307179221fc44192c511ee2b5c21c83d318090c1e62a8bf91f0a36020bec307062e05f443f872d17f620cc5fe4317967201c40a88c5c860f01cc5164305816e05c4183883317220c145cf430790662d0a182c461106601d45a84293852602dc0b88b7316762dd4461846085270a4c57c8af3158a18dc57a4293860a0a4c5f28bb90c6e2fa2182cd2f106634b2149c1ad2b0e034c61d886d134508a61148be31a2a2bc45b883c31a2508a63f48229060a2aac1498ac6860b0b7414988cc85bb2dfc59e846117010a4e0be887f258a39f45f6863717dd08a65848bf302e2313c4918d68844f173c1018207044e22245098228844f3e9450982070406173c1138eef045344940ee415187a60542113c5cf12c625bc35c8a130f5a089c114883314f226e44f889df092a2982114c9a7147e279c4e583c31471089e0b889b513da29d41e18a5c8227443c88884d5207d03a620f8833157502de0b880e9155602dc8b640e981d21ae455740e9816e2acc4188170816f012497f8ab48093202c02482450092202c31983f901da20b44d387568113182c48b4049806e187c024859f0f364dec16d8403072501b63cd84090f4d012601b80490d9e3a9c3cd80e880934df401bc6b910160882012ccaf1c5e38ec2698e32801300242d28599004a129c0364025809200240448037041615a49fa820306fe15b438984ed004a17dc2d18599096e089c35894bd0b4a169c1b083910bd9022600485a50b323764036cccf001215a49fa85f729790096004837f008e15a49fa869d040617dc2b785a30b32151401282d31bb2128c03682f105de2e2cabf8f1080db17dc03682f72afe0192036c5a30b4a1aea024c5f70bca06ec2d28367267100962b493f50be6168c2f285990a8a13e2004c48700da2f4c1b389af010e33342608025001202dc0248eff16d6022426d8e1a81133564632839d029a2e5a024c48700da2f4c1b38361135e33342608025001202dc37e87c9040617dc2b685e5009202241338265049a1be43d186b10b0608a40898d7f171508a666b8e06822739ac1838f6c8113012400489af199a021c5e9836700da02240898c4881130124243806d17a60d9c4d78ccd0982009400480b70dfa10c42158f3b1e6e1a0416e811301124a2c05382ff1cb10126243806d17a60d9c4d78ccd0982009400480b7010e121c11484311e76389c26d804884531bf46ac8c5104ce09941148e2f1eb237ec2558cae8453134c26d8e331c6e12ac6ed40b7810e3c847788f271e661fdc71184db1ab201266328323120900962fa8bd3135e0d9c2f28807040615b418b86cd136500265e983610b4a169c0248f6d0722002417c820a801316942d38bd306c201241c88373098226bc66683670086080c1468009004a3c847998f2d1e261dd41d88293069e089c4648f2f1166271a004cf0f1dee3bb41d880092a3500965e98361051a16942d38049072226bc1b38043090e080c2d1859907b63d1c05b84b5095e009466a864a816f0a342d285a707223db42fb85f30ade089c18280b7068e08a21edc5a506e6010c101859908620f6c78e87c5051a16942d383911eda17dc2f9856f044e3c7c18286e5016e0d1c39743db88620ec400488e280930f6c024820a87b713044d787c9199a021c5e9836100861d4c7a38f071e5a) (q (ReplayFast.packedGroup 6 0x1a9c17791b0803309cc9078317003101e672188a910ae1b94026807f00f214a42a08cbe84e70c5450d40db81b60c4211dc3c9002609fc319926328be05b203ec503289d010600981f322710066877917d2152286c0ee80410032402402580f30066029c33082e52362092436494fd09fe22a442b807d090e157c266855c8033286c13981dd22fa1984255827f05ca028c00c85a1079246c40bc83ed009e1a9c7b082e7047649441af922f06f608c445388d72476091c1d1427383ba286c8be926304e6092c373427383ba286c172827287931984505801284e745f4931867d215200cca3f4261890e15ea020c20721de42a4053872b0cc2497407b85030de2402437b92630ec60f2492b80412476098434691b104e606ae0d58aca8def1bc480490ef2152497407b85030066029c17291b1009e035c433885d0dee495c26a80c28def163ca6146f1a1de497485480f7014e497437882490dcd1bc6877868d0dcf0b948d84195891613540ca890e8d93013c65a468d809e32f2040c08f091e020436483990ec919ce34682088cc344e4062c1f100250016062832f000a4bc22c7c989002511b6243848d08da495a127c24f28f91616126837919fd0afe15f948488633ebc1658f76880f0d9c73186ef080e0d9c1c887fb1c22398c3fe935f0c2d0afe21882bf058a41722a7c427131d037612d80dd053514be2c281e90e8229dc29787e10fbe16cc9d2815506da0c1c50d452f8b0a29dc3d681e910360c041588585068229da1c2c01307a20a0a1b6c70b04490c4e0228d5c83ab46dc1689068816704d4059836d0d2208940ea8c190b42163c1898fa708762572189c69101660894007813503aa3b04330821306da16842c786af10f2306418985cf0b0a14ba189d3eb075a331c1c287770625075605986910ba60754457802083ab174c9a1413581661a44112800f0562259c3d892eb0d2202cc112800f0562348c10940b387e6080c36c827b0562068c4c0854f026a15b4333821306da1df40ea80b30b9e19ca059c27b0562084c059837d084e17fc70e861f0cde15520eac2b1015e06cc0f981ef003e07542b28128826b0db413d82b104061ad434883350db2068c36783f30406211409a8585056226042a786e7087a111417f81f303de168c08282208dcf184c51141359bbe161415886f706fa2f4c2ff813506be557c3fc8a7684ab0954a5786e721ca3ec2373c26314091aee7fd8ff509b63de229cc53b0a72008a1acc66906b20daa00ac3c3196e0052339c69110321f0a32fc6930c69196e98b8c148c6f01cc1c142a98c220aa231ac6ef037d17de3aa8761126d17ce810893b05a20aec83c45dd84f61f022d0c65b0cc61b6a1edcd5d184d07a653b818983124d546c385f7040607a40be87c083d31f7c37887370d6a21e20c4d3550fbe17f42f48fe7005a1eb44c68d870be6021c00987410a2606241ed866f05060f4c0dc81bb0272536c31a88371756560c0a387c70b4216dc0f485dd285a303231ac7ad1b0e4d543ef802d1fce17cc04387410a2617f42f481b90376536c09c801303122634141866f07b6008c1ff9583028e1f1c99185a1148217740f44283948646220c4cd8726aa1f7c0168fe70be6021c3a085130bfa17a48b38d8726aa1f7c0168fe70be6021c3a085130bfa17a43d68189037206eca6d9583028e1f1c2d0829d03d3205c0fc41899b0e4d543ef802d1fce17cc04387410bf2398c18181e90a3606243db84e683d34d542fe85e90be606ec09c81b91b0e1f7c0168fe7010e1d0428980130de21eb414185dd03d216043e385d30c6a1fc43fa86371de6367a31bcb8317e2359c6a5815d089a019c03b87350e6518d66b88d6b272a3bca141cd870be6398c9aa87df005a3f9c043874105062adc0f287130ce221942b142839b0e4d543ef802d1fce17cc04387410a260bf414145138d161b9a0c4c513031219c2141c02d1fce17cc04389f505061cca2f9cfe70be517de6c381dd05d6286a2f9cd8f089d132638887270f3616ca1e0c37d1291036e1e08948816b196426480b3016a0f042ff840b2869036606c800501b517be61a837c8bdb483c931875924d105960b2891c8bcb179489c912f058a41322f2c5e505a223722f2d12d059241222e0cb8d00e2449a2d3c51b09ee25e2113c67b044d0956a57826104a9168e2f3861d18bd15be29b88228a8b540c5dc453f84923ff228ec0350d02136c4b644f9a3fa48042468fda8343021ca3c81bb034225f2113c48d0d4a089c36344c7822e5252260c693102a197c96a44b78e9e1d548c744af9a3220c468d44a7a6f629da0a9c58502a6200a23fd3f707e60dc200ac6110b9e22dc00d878f002911861dd8755013110fe0af8ae087030e043f5426b86420c7c13544398406081c1554435a16a42c43a690b2886326a4846441b8c6a35842a08d468827184ca3c427792be25d20b9c1a102e507de0fb8fef04ed100e3ee841287d305349d243db8852004a1e1c7b10b9e1f1a120c2411af1044608881ba87273de415c8fd0869f3f241259022862f0ba40ee4305933a0c1416882cd20b10c168fa917485c71874aba42a991b60aa216fc911278d0b76919924305a24272149c0a30fd2083a135c0491619095612a826b1f55095e8a3918f04ae3eea114c22905260af416891d4852741c415d89968453) (ReplayFast.packedGroup 6 0x23d40c4810380260cfc1ea810282d734241ea8ce2820737541fa8c0c811b06ec32e85fb011a1032072c157018303040ee801d0fba0392060c90103ba1e6c2c08e6308120dc433584c902aa38d449293eb1d32048464c40a192424c3415c89b6812b0b6c204889702e5022e14294e30a89020611f8421070101061058593144d00de241833080631b7c7724005a0ce0af48ca40018cc200c4009802d000a1ae4020925103ee18cc076800124d20204135920f05d600da040c6610062004c01680050d72010492881f7034e0cdc1fc4041800249a417a8e16806300c400940378f720fe200cc5eb094255b2002c005241e006487780f5215100c60f19138803300049348459000b01040009269003200dc85480052362000493480f701e64974804808105a6510493182f512d6494400092692882498c35291e1014e013c0fe89551b1608b4468897f0c8e194c32888a3115212e48638f5306c20d8c88a926b0062212c91d83790f1204ec1d1408180024a849344037800249a433093eb006e402413c92a0806f42a4000926901e6006617b90ee800b000417892688003198400c8001000a00dc050826d00824faa01bc00500020064330808104da00da040d20f012a49743af8005011600643308ad104de09c41199009247602049314005812a497404591b1000a483c3af80a10182402443081a90206025492e91b1000a483c3af80a101160304804866105fe478402492dc820746c400280a1012a497404590ef0d1a029c85440c1a3620014050920f012a49743af800100320fcc931923b018249442c381ed21dd030621585848143483c04a925d020642a2002c0010cc202840028037806e4faa002c09524ba0014804801904f6498c24780a11dae42a2050c0052012025492e8101215100a60bd8078800b000400c872b0cc208ec13c93ea8003025492e808b003242a40b580010206483c169827305e6478491d92510dca02a414a82ef116246c497c8e30800305ac00080a12361000600c8005201200fc0b590a9012a4974045866100020b4c13c91e12202214c42d80030ba213342424001a152025492e808b241e1d7c19788bd11764be442e8bc1000223ca002d0a9012a49740458019005206048d880c1241e1d7c4678005090e122c26692ef24ad030600c82d3018247820c0c16b01430284177920e814305ac18a80a082d742a404a925d01160064395866121de029c28180f70d9246c40b59009009631fc8f082d3241e1d7ca18886b289d05ae101803f04de06aa04ac095201205ac90794d7030106a62179250830301040b5920f0116198491d951f00820254804816b241e022c00c872b030206a413891b10eba21820d4c6610bda2c220c0d23b02d610dc90740a185f60ac204ac04102d60ac40508181012a46c20c0c019215200fc0b5920f01161cac330826f25ee450c24384a324c617b492b867b042224f44608e0105f643ba04ac0a1215205ac9078181114621740d490ef01ea029c04a41a982d60064050818125fa22e4907923b007e022c395866100a60bfc928842b065a17b413e83568303483c353923b01162a24a7e925105fe43ba050c01902d6483c39583f324c617b4350818104de48ec8d881ed21de02849358d3512b24bf4544948c8143006401f83f324c648ec13791b103da43bc057805301421a843308367222a0d8c91781a919e20ddca7288a311560bfc27f84fd127e49445ac8739040210ac1fa8bd683db00646be88a3115613f449e8d3524d60d9c88a8363245e0ddc09783510c9209420c0c16b0cc20c64907416b803219840b582d30302402413c83c927d5060689c801902d60b948d882d30cc226ec9f5827b24c6060492b80470d3a42a40f6846d044d07b60b590a905ca46c404584cd05d207b2113c2e91dae03cc8774181803205ac169866113764fac13d926305ca46c40458227215105ae045801923c205ac13c827b04da48ec80492632362520c0268e43115222ac42b893d0302093492b867b091a1b1a126c08b0032011c34e846d005644541b392b724d5060600c91e102d609e4804826d2362022c72188a309721b9426690a901520a640c082f303db157487741818116390c45388d7247600649288f5306f20d8488a817b0745025604a801882d7022c330801303da40240c0804902d507b689c89bb0cc24fac85480a90dca022c0f691b10d4e362c61e90ef11620bcc97c925125d20de491d41ed8032004c33081ed0c95060689c89bb0cc24fac85480c101e646c417790ee806f022c00c86610b3e004c01b816b805a2b52060c08b154e02a4854408b811644e204ac0c1000600d426694d324ad022e12790ef048619840b5818107924fac00c90a905a6478404a808b24b9025694e88b510c6029c28180f70182000463f408b848619840c0824f003200fc101872b012a015c045930b12d6498a045c96f01161bca04ac09b0c42025477e85a3037506060b580190302093416991e0849b00640b5824f21de060480490a9253a22d443186568303090c33093eb137625d4348894082d7483c00c82030cc20ac413290092476099c126926323620fcc3258e6b0d620be40b5838f0301099690782652475093e18b900906be483c12782b086bf0c5c80482ef2362094c91d431784860064330803f22020c464b7801284e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1f020b6c00b03d20f8c3b086ff1ae234745c38d4f178a250c4a392c5121a39f424b8bf500e6077c0c6416b80164fb44188c8a82532b6409480e282af364c41b880e826b455c5d54129801629dc2e987490ab5038e0058a7703d24fec094859d0a56038c3bf4129801629dc9fd91250bfa17a40728121037103a60058a770e8215842b280e90f6e4fea05ac00b14ee44940f4874100aa02d42b0856508fa03a49fd87370efe0bcc0f340e9801629dc3d687410e7a1d0c33487c2816b002c53b912503d202d470b93fb01cb4e943948a1a816b002c53b8121016a118c9fd40b580160bd40f44087801629dc0f4841f001629dc0f485810aaa159c0098055106234641ea912500de2e0c3f987f10fea1fb43d683e31df22fc404387bf2502430c321927d099e22fa043c79f0f261c82037c00b14ee1eb43a085d700de0534360922326e501be0058a7707d24fea02ac06f16fa002c02a8ef9011a346c0058d61097a008c3018086811b002c4474087801616042aa856702e2004c6ba87ed03d20f8c53b841f117e2fca037c00b00de1cac02a8d61004629dc0f483e3031a141c043406f8016015440e80131aea1fc453b93fb0b0201bc2aa4087883e2fca037c0232ade4e9202ac00b004629dc77c874100de4fec2f485fd0b02560c2aa8055274a04e40a38f6b03ae353202ac00b002629dc3d6806f0b0215549fd85fd0bf217a46ba87f103d21d0402a92a5010e175c0a686c10f6e159428840878016008ca4a956f036d01be005874914ed01661ff88310016455c5c3400b9d6e002a00ec36706d90066a3b80188017002c0f9801d00b2247c03793f8810b3eec3a78fbc80df0b9c07440638cb2348a00ec059001618ac037860f003a018c0438767005a18cc0b6888906724a24042809908c21dac374874b0a92391a031c087087a0e4473180b50c690076037800b00b21c4447580c08017007400589c500c6002c4a58059010e41f41fe81a70baa03941728129011a004c39f852d014621942e981570da61cea094c6b3001503962ea83cd0fba0774046cd8f037d018e00583fd2961016609480590876021c04680e50b3e04d403185ef06fe002c4cc935109f6252c3ad82e905d61cfc1108c5f0b4e083c038818e82af1f043e387af0cd1016635c8058811b04a4072808702ae01bc41c81f3011a52f20abc0e50252167c158843b0d72002c03183c6826b07cc094c0e504ee021a082c5ff0ff61ada081c4e906fa0ac2072d43307fa002c19c93f8818f43c43aa90ec816743ec3aa90f6811b069c00540638016252c1b18361010e1f049ac847f003a0d8404383f306fe016400583630e7e05dc0d381bb036652f41a185e7087601bc110947305d20bac0388c5f0b4e018a02cc9c5001500764c1800a80330ccc2ec400b80b20ce400e80190d2e016406380b3011a50ac009931900de18740438975290210ec4b981b50016111c4d08071067e0f546068dd507ea3f5415c8f7c80171874a40842300161c22063c08714d20d1411240b3811a006400e80590026331c1d6869700de187404380b3018e1adc3568b330bfa20ac9fd8b36818f021c009808d01660f544188af881672bdc1ea8b2e811b01640ab801c80b3007402c806d0b3d01963cc89990dd61bb416182ad0bfd016621e8019003a1114009869700de021c02c88390e4a007c2ec88a50816063a02cc019003a11140f781eb0026080c037861d010e087420586ad0f3226640bb86eb0dda0b0c15685810bfe06bc31088a5011a014c02c401d803a0194731401d80320074043801900ca01bc2ec801f080e17c430e83910c2e10f41b5840b0789019600c808700ca0074042cd8f0c69019604384170026006403780e5010e10ec0f08065010a0f5460681891baa0fd41c0408583120cfa032c1e103de10ec009801900de0394043842300ca0f544138189133e002c57e4065803201bc072806503de10ec04384230702062419f800b07ea2cda032c1e10876006403780e503121c2200cc065067a0194a678ea700320214059833e810b0ce418a8013010e108c1ea80b3267e088439f8071018e040c0f080850e11040e3f28086818f2e9c05f92c08167102c0c44085801623b2032ca1b010e253421e8085043a0ac417f837d06020be42c08065129a286c21c80b319721f04144851906ce168c0468c5e81671b642d183da810b021c15882ff06fa286c1bf830100ca168c37d406580ca3244042406580ca02cc3b890a481670b4416340658026487c16290ba80333a9c05984450166286c0598173087a0c04063808700321f041f9869102e602cc21e82ff03de081c0328819026a283c3e181b10442174c5358c27025101963e08ddf00c9031e05989c280cb199c1f9869105fe081c01082f9054a08740328135035e06c41e04019816616040b98367004607bc043837d087a0bfc18093a503ce4fec1f98221020a168c62f81bb018e00641ed40b3810e05cc175810305ca004c47f843b03c2361c0598363071605ac5ed81d505ba0ddc91882d1212d040e0b982eb11fe021c21d81e11b0e040c1824173810e05cc6468173010e3a9c158875b00264c64223898506ce0d844e087c082e7021c75382b1087607840b9817d01671f044e08361016505f604382b11d4e10ec0f0817300260d8c0be9497010e0cfc1d48f5282e7) (ReplayFast.packedGroup 6 0x33341b8402382ba2f22010c00b004601bc010879f0d1614ba010c00b00de008c0108a770f5a1d0402a8013089e14bc3c98087070a01641ea8076810f187431781a70fc6503447d8335107e16b41b182b680ef002c2574059801600842c0855500de008c53b844f0a5e1ef40f483e30e8201546ba8d7100b2021c9fd88450f6e1b3c6a7853d011a0edc5be8076811b002c9fd93eb01c9021e0058021004629dc227808d0a5d01be3e0800b00aa008453b80230f3e113c005861d0f5a536c5ae806f03764e9431885fb2ada4fec50b89810a1501be3cf87ad16ba1f1c0b383650ba61b0c36884fa80b3002c010888e804701bc3e0800b004601bc0108a770f5a4e949fd87c30ba60dc466688788047002c037802114ee008c3e080590ba61724189874100aa3a649ce85fd03ca4fec1a38715254501de00580908047002c09c806f004229dc3d687c311321f044bd85b70ba61af41898077004620d43f34023801629dc0f4841f001604d433781e907c6008c606942d010d008e005866f03d20f8c41b8023148250b469f4077801607a41f180550aaa01dc6ba8d71170e353c29e8ef3178a251c48688830b2a01cc0c683b70046024605a8d1c80ef002c0f483e300aa004c3fa87f10af224bc49a92c50e1e01dc0fc931109ce3bcc5c18bf11cfa223c68c4077801629dc0f48055076e10740c6817f120e3bcc6a5843f170501be005802114ee07a43a0805500261e0403782d903ca187404a93fb108a17e42fe87df274a3a6409c80a301ba1fd42c083670aaa05343db857b0122146c2638ef31a96027c005851b1de62fc4010805503f252cc09087350e662e0c03b839681bb002c0108a7727f64e943a087b7001600846b88d7502721e046a7853d1de605b2051c00b00aa01bc0f2802114ee02549fd85fd1d324e9409c85f90e8221143d6940d0c3a1e040f483e3002619bc14183d30b02560c0a692930f6e04d4a01943d0a36131c779942d181a027e1db84770ac50256005805500de07940108a77011b1d04911406f801601bc3cf8793004229dc0f48741011a4e9439093fa811b0d9c2bd8a1b0f6e0d02037c00b00aa1874010874109ee0b8c531939d06ce130c50d866902422194abc4023801601540ce8a41106e22b2010c0550cea4bfc005872700aa186c01085990b3616742eb85d30b920234011806f094e02545238d7317063a9c3cd806d0dfa16a471a8925053e56ac18d86bf107203041e084c5015e146cacc8d5f0e621394840408d801600842e485d30bae16742cd85990e4e015430d80131d4e1e6c9bd806d1c6a2494046829f01ba16a4ad5883901820f0404f87471e51027e00584e70c0a2f144a38883121a25143658943258a025402a813902aa1b5c20683b7013e35dc0b88d1b19462fca04fc00b105614345c4408d87a220dc4178d408043015475387170f361c9c9bd938300da0082037c01307a220b49bd8d3c80ab004c02a808d0146038c011882d0ba6027c1e880e900de34f2074c7ad27fa1f6ca4c409f8146038c011882d011a015430f92ff0ba62a4c04f40e381c6028c4178837011a015400985e90fae1f7454e8d410ba60f4404f40e39b7a0152051c05525fe028c02a808d0cd6037600584151495028e005808d148e19ac02a409f8f36054a046c08d25fe0152046c05526f6023204ac00b1a9a35444158d4a811b0154046829b0aca01b4228800b048a0a7c00580a3013e004a046c0550f361f040058055012a02340a787a7053e1e6cad581470c3e3a9c99987d90afa38d4650883d2b0617d449285130d5e1ac407180dd01d252d412c40e980161ac4213822f06c24d6430a93e908420c32071c55b022e146204ac0550c3e02343cd8e352b063a9c60b82d5053a002c3cd84510c3e02540fc409f82c60a4c10783ff106e1702046c0551d4e1e6c1fd86272666363c336406fa6f6015202cc00b297501560058ef900b214e40c68a7700aa01bc29b851f0a6220d4ace9539101d01be00580551df2016429c818d14ee008c2908533106636eca9c8d9280ab002c77c80590a72063453b80550ade148429b95391abd01660058a77025201bc04f866f00b205345be80e902b647fa02cc00b14ee07a420f808d001601bc77c8a7700b2008c4198135181a05743a0828315ae067c2c0888b2526055c3c9879f01c636ec31287cb2625038e005879f0f2604a453b874102d619c407180e882af002c53b812926e5016600581e907c6004c301883700b229049648943258a39f4043c88f050501be0058087011a34746b8806f14ee07a41f185811b3e107c05ac00b170e35c45fa819f0b61021e0058055106229dc09491250f5a1d043e3808d1142021c9fd87b713224fb405a815682db16046cf4157a4f21d3c93d4129801629dc40f800b0ba6167453b812902ae0a6c791825a82d71e7c3c9867127f617e428841578016174c2e48173025229dc3d68ef903d2004c0b6816b18121a5c345879f07721ccc0bb81570fe2463493f825d0496488417691bc82ef461c93b825d0496486417691b882db002c2e985c902e604a477c80130fe6055c0b6866f248905b600585d30b9205cc0948ef900261fcc0ab913b0bae16dc02a816d0aa905ae00585d30b9205cc0948ef9002649e4924843302d601520abc00b0b92174c645929308ae055a0b9d40f1322)) (q (ReplayFast.packedGroup 6 0x4424080804908ca1a1c8f287bd132a004a014d105229e00a48a0407f8d2a002424380af09da1284143862707f634cc4fc847127ea0264056866d0dda289c134800d001e009c0e885ff020a415c08b8049037203cc12180a1223a0bbc0e5914101de2544026854d115206dc42b817900fd045e004812122390416243800913f2164406ec09904d2098c33e83bb0d42118436240af81ba13c405740e781f603cc85240dd850e02b4057d3350025029625a801480d326545b182868063240c44e821680373b6400940098026002400d81f10bc900260048e63006202942f180a5002a0024034816505060414246811a814b00c4035801a80d300c400d806900d7156400940698062002400d8069022e21ea034c031024601a431c801280d30024731958b0d2e01a4983830e80d300c40048e632b1601a405686970036053c36787b3061e1ba43a5854b0b2101a6018801b00be0a1a018c0091cc601ac4b8806b006213c4034801a80d70024018801b1cc601ac27a801280d7006c0188009014a01ac00a403180620a1a052c32b26d20414245811a806300c4391800906560294057801526d2039c12180dd0916041685182af23b5039e05780310012398c34b80b18c4e1b6a057c01b00d202b63088012814b002473192ef27aa4fd2018c01b024e00247318697055a0b0c0a7811d008e00c497793f5124e171c99380a5015a02bc4248131029202c411340af80620a1a056c5e90dd619b41f24031823a0024731801b09e2004c03489891301002600d86ef006202b408e81270d2a02bc69986350bb213ac0f480090b5502b601886ef003603c400986330ab2155c00a8d33050e52d434a869329520a0c97d876d01d901ae30d806983a6004a02fc557002500c600d8031018a04aa02ec169002500c600d868b0dde34cc2ab8020803701240738e67030e09dc03484cd006213b427480130aa6005400d86ef05f602bc109805d03d2183202ec28301fe110200dc0491cce061c13b803100d2039c27784e9002618ac2a48e6310f618e400d8697020a02b40e580ef00be003402e82250f760a2200dc049030e004c07380690062154c00a80730622006c0b88e630d2e053c356876703ee21141f5821c8063012473382b106060004034818701ce004c2a9801505f601d4035827305fe04b419080ff215642844088030825b484490386df0e9e405a034c049030e399c096800105620c0c11181ef063a421c90880bf0dbe004c3a7896f05f636b40b88273105201c40348ee484470124733812d056202bc1548012825b01240c382771cce039c1118e631c221bbc057812d042628bc143422384460a1a13bcef701fe389a111c6971a661bac009879b25c107a60f48a2e830f399c0738fdd1bea37dc7bd827705820abc0008fb31fa61bbc05782130536061c111429b89d228bc4cc4293a9460052142cfa3226e123489a42838b6a3f7213bcfdd05923dea139cfc3233203fc833426f8b9a276a135d0ed091a43a2133d0071e923e3a132cfdf211203cc86e425d85fe398a12dcf950041048e0918ae5009109668059259091a4992128cfc3235612348d7411d8966047400a416782da0f540b3424fa4b21354855424d824206ca125c6352a22084a0fcd3290b95012602492ff03f101260108049137a1d5c0fcc24103f1091650d91331cc509060168020847f11f400a423b8b9a0052116c30305ee398a040c843248d009600480248017002c04042278016153a110c00b048104460058110843b002c1c34039801600e2108c00b09590806005823e8117002c04541fd80161c1a0fcc00b07f107de00584be83e7002c9bc41ef80164e3a0f6c00b190907ae005893083d3002c21341e180160fb20efc00b14a1075e0058a5283ab002c52741bf8016292a0dcc00b27d506de00581f8836b002c67a41b1801633ca0d6c00b1ab506ae0058d568353002c6b0419d801635920c7c00b1ad906360058d628313002c6ba4181801635aa0bfc00b1ab105f60058c4e82ef002c62841738016314a0b6c00b170d05ae0058b8882cf002c5b84163801635e20adc00b17e5055e0058bf482ab002c5fb4153801610820a6c00b1ad1051e0058d76826b002c6b941298016347a074c00b1a3903960058d1a81c7069c30b40dd909a3dec7ee8fd308f2402a004c56900122602048c4b3002b00840168091002a365a04ac28707ae025200ac021005a024401080150106366200ac833002902de0f8896f016d02d62079537026d028e09b808e812300544148021105a29743ab8d9481071e6c00dc40900350056010800b0b9e00544b18afe802b005404880f10b9e184c8954015801600b4051800b005a354400a87a9082233aa00ac00b1f4a2fb46da8d13033e02446a2896f16fe00b46a88ca3111618a43e88a3907ea35340c88d49010612ec2de856728c2300c57f83091126266c446815d1026165c395875d08e614640669093054202fc267936b233600542df4091805a002c04880a388963532048c0910a924f2a048c00b012200b46a8409180163e945f68d4d02d22bfc4b78b7f0122106c0ae80d30392344c309882526be353a04fc3d50001025638280008123002c6a3808d1b0600b46c4882d1b0902363198020810f057c202407789b61234853406f834e261a02cc00b18962eec0d68b4880ab) (q (ReplayFast.packedGroup 6 0x30c87488ab23b60bdc179893f04b207349254093812606e41218049017e02dc8d590d1235e19ec17b81c52366240c35089610d8d02de0dc8243009202e402680b700f643b491c91df05ee0bcc93286e51c86228c45484b910ae0a640158e6506c2444a05bc04d0372090c02480bf0172254432288a31152030c87492350972215c8ed82f705e600ac92c924b221e1b941b08299076a48aa049c0f1023243a4876819321a1006e02e800d005200240798049003602dc08e8121012644840798ed716ad024e00480490052024c08e40b780ba03cc0248005016e0316004869704f601ac02f80b0816f001402e80f3015b012403bc0130b9e01a200dc0050d2e00a4004899913f202b4173833b044a003c201805f1d4a14142f74005802600a400d811d000a0004006805d001201dc00a8559009206e412182e9018e01ec07980bf099501de00d8005001201740148077214602dc061c04901e60ba487440b780520474004809382420a1203bc00d0052006c128811d000a000402e8009091a01dc853807b023243b404982532471024e014800905d6157412c407b809203cc17490ec8037002413d81b9277a004a002c009000a09ec0dc8691003604844ba401b8012001413d81b90052017400092990be6122c00d8014800b00a40009299001a001402e93a127550036004826d05ca06e4006807b02424f2203dc00904da06e4014811d0d22006c60c400d80120b94136805d00521a5c41c822505e20bbc01380b706c6003481f910f2232431488b80d70d0a01ec888811300fb122c9d1807c80f700240dc812121fd0036004826d107206e4126805d016e01ec84d817b00120bbc81882f1215609b41b188390052349434b8225001a04748528c1929d6140c0d184a501262e6a05bc00904da1a5c112800d05da00a405b811d183253ac1c684b0816f00241368839049a06e203dc00904da20e40dc824d001209b41b182e505de035c34b8225004e0bc40dc80f100ba00a408e81251832121c03d926d21e6498491f804b00fa05eca1b407b80f6217c43480c3246e05ec05b80128187031412780c280f74b6c42a845d21d248d4025817b00f5035e05380a921a9031603e845321d1017601480091ef6017440282691fa6080c34b80a9018a03c406b8fc304da20e47ce82f120161b9417682ef20023e3c0778363201a041443488b111aa0e9c7d18121023a401460c85030f2212940f580d8820b3e74014900300124b6c42884d5020903be8008fd31fda04bc74f8299116623241a683751fe1035e062805d1fa607fc40282690d2e00a480184491ef600240778fed022a4034342877501ae3e7441c844304863fc408e900702321a947c792cd114613f448a828f25d9035e80687750052400c3428697089200d409780d70ae613340a0859110fa402c3728956822b03bc7f680c51ef601747e980a903fe09a40149003089200d400483671f3a3fc40978377022e013c7c781151f45045e42588a91196216411840ef80ba09a41b1805d04d20d847ce80c51fa600a48018f7b0012035c26a824d2009035e0149003201a03c4054803529aa2142062cf7b00ba3f4c05482690052400c0048049037202fc121827b04da401c7e18ff10d4a035c7c782f705e6402c80086e506f24ba445184b911fa0a640628e9e81af002402e8269037209ec803826d1f861a9401490030cf63fc41218f7b009202fc7e980a903fe112401a92cd009e228c27e88fd1082035c80582f501de3fb474f92ed025e40341b38f9c81df00a4062900281af23f425c81ff0052400c22486e511aa24541a58fed018b0d841b18f9d10a2403202ec02920063dec01a800905d23e3c02e82eb05ca402c7e180c50372090c13d87951f65031600480c505d23e3c02e86ef05ca3f0c02782eb201616e42668f7b014e00a4801803501e203bc802850301ae3b8443340ef81de002202ec0090052047408b80090676090c80380c500120ba47c786ef040e0b9417382eb1f86400480586a500ba22ac49e893f0026151c40883bf1f4a1ce480684ff0cbe130454d411781de06e2082d00501df04847d140c580123dec00082cf1f66004c062827b277a06e2062c0130052002408e9007018a06e40908f94818b00043b0800905ca3f0c01490030d02090c7f8867912b24bf402ec2e9072a3e3a014c0090052000402e81b9048603147bd8805059e3ecc136827b1f86401c17582e920161d3413340c5801201740dc80290002031407781dd04da09ec0028229214e2544455893d0cee1d8433c40ef818a002402e81b9048600a400080c785ca0b9c17582e920ce428485590310dbe1a9c1ee94fc818b002402e81b9009200a400082cf01e60314073826d05d2434402680c681cf0ba42c640c7801201740dc82430052000417582e9219a09ec0638cd121d9031602e802900020af400481b904860774136827b000a477c026876119a102be77d9004813304840e0407fa1560b3c8bf405d80ba011406281b280bb01fc00d805d08d501fe06288d2805301fc14384ed0b1e00a203fc7a500531a5403f898108de11a40078027008a13b427884eb00521bbc12540798a824014073854121d500a600a80091c8e0304134848f08ce1e5c04c80630776354c16f82430052028403c817b136240fa050d195056a419a03cc07920e6) (ReplayFast.packedGroup 6 0x3f407a85db0bbe20a46d68dbf09c2115c14940c180be008431980ed01120c7418a80a312de05c405c85bd182631ec0ae8185199a21fc96284811a823d8411740898146017c010896f02e202e42de863301da03c430980630182375c6098c7b1b5e182404a815d02a206146a0887f11024b14365871b0112023c00a954129462a6a060c05f004225bc0b880b90b7a18cc076861300c620a49ec8c111b5a146c0ae83ef030a162443f88851b7e4b1443994a30181028e02f806301462bbc6d740a380be018c99d805f004218cc076832312de05c4038839d017216f4309806302ba4b8c43f8885258a21cc0518dd707de16246df93d92946146c060c015021a02fc04440a380be008431980ed12de05c405c85bd02ba4b8c43f92c5110a21cc038839d01e2184c0318095011200542e694a30c76146c4148a9b134502260ae8b93027206840dd81990385017e010896f02e202e42de806302b60624304808902fa017c0d580c1028e06243e6896f02e206fc31980ed0c264f64a51851b035214941d0819f10fe03940ec80a28183017c0d58063031200844b7863301da03c405c817102b602240be80710c12051c00a81f303da0314047839b05ae124c440888d12361b2c9b78c9b0bbe1fbc26f405f804225bc0b8815b017216f42b3805f01820052044c02101862224061814702b602e4010863301da018c0c486d903561f34304896f02e206fc2de80c700ce2d540d48523097a14940cf80e5026e023c1fb95870112115467b40c78db206ac4b7817102ba15c430992b30f021e7c2268c87027206a4a138524818702e403181890c1200844b7817102b605740a385bd0c6603b407886130c56005403980c3035607cc0f6802902720ee4062808f018e1af428787c10f0215d44978933258a2464651936f19be03940cc92f50801031e24b816f12161e04489837119be3332062c5cf26fe12643fc40c3802a056c010896f02e202e42de8567018325bc0b8815d0c5218cc07693d91e6a173c28d8475035102e605c8581029902e60318581259e373205bc4832b3102c645892d30b9502b636c8014814300542ac8048813b02740508fbd04a645ca050c2470a7d02662a980148127024c7be80f71f21024e07d8101206501fe87a90af01e6404203ec26500fa03e407f903280fb3df407a8f9080f705d432e407792de008200dc21500362694845406b86ce1772034c4ed08e1018e041802080bf2224010405d87260012026c3d10009012e08f8279037100c6119919b199a00ac2b5823906b100be2a68014805735fc73140298b8622442bb401b858a0b2c8af4019869e095a009c8f10cb90036a0486b4801309bc00a4005800a00a400c917700ba00bc0048e470916005400d800d0056433407980130091002600c8005005e006c02e802b219a03cc0248031001100be00d805d0056001400c90cd01e60124004802f0019006600680090096013400c8076809b0134025802b0036017401480051492002402480c301e60b9417382eb0d12434487190e721e23a4c6fe402f805e006609086ef093a0a1c2778018809b003402586ef0056006c02e8029000a29240048243049208340dc82e505d6392408791ab236616e405384cd00be01f48d6404b80360ad402e804b04be4752025c01b00ba00ac002930d01e6012415a802923b61a245248009032a391c018c121224500ae00d805d00520014524800905d20bbc11682f307760e040188119009206e4121802b056a02848ed8e430d123a4a015c243017e02e45249177229e4504372804d1c86228c45388a9097223f446b885705be0a641bc83b522d200ac039839e8057116c0158685220a0d948c04031800a003400482e90036017472381010159006e004801b20620bbc02e800520ae419c124804d003640c401490a30d12292411690ab0d4e411200dc0292146001482b8689001a01745248009003603c40dc82430062005424690a70d16354c833823521560bac2c880c10f2d00c6004801b01e206e4121805d0052428c00290570d1200345248487009609d4833803108b6133439182352155012e004801b01e206e4121805d0052428c00290570d12292410b800900ba00a40028a4920ae429c44a92fd12a2419c17282f101b9006e004804900360124017c077001b017401480051492002400081dd001a018c10d848b005e0ba477a858d009601a2017c00103ba039c080802f25b624b424584d31a560bac03f4063800a017400480630132077402480f301cd01a682b81dd00020b94175906700fe09244048e4280c700040148005001a1a0402e8a490012018c08c858d20ae077400082e505d6419c327807e80c700140ee8001001206e412180c680370484824400da1460b3c8bb4005800a00340318076801b002400d805d001a419c01490a30372090c13d90a712a21234352867b1d51018e002801b00ba00a485180c5214e1234035801480370014006805d0012006c03d827b03720314004802900ba0034002801b00f6018c13d81b90027174c034801280c709ec0dc869700c602c43cc879b10ea046409090c880f700a4004811d0126094403d811904d501ee0148009009201d403980b9017e02dc92a807b21da477c17b82f304b21b9472188a309720a64732836106c6444c0a19266816f00a4004848d12a2)))) (q (q (ReplayFast.packedGroup 6 0x52c17a90c707563fca02ec04f00060a9c7e88fb1004e3ffc3438f7900664cac44a8c830152013c00182f7052a1b947fe404f9fe2013c7d882cb1ef1013e02e80030202041413d8ff900c626647fd82eb00dd009e00181011fe2013c7fd80271fa2017c08282cd1f6209ec1758ff900df04ac7fe405f825a04bc037819900be06ea097c14d004e3f440018ff1075e0b9c7f9406f825a009c7e88003009e3fec7bc806f05a61374268814d1bda37c42f088df025e0ef41a48368825f009c7e88003009e3fec7bc813f05a63ec47f880330d0610a453d406f804e3f4400182d31f623fc4037889d10c63de4019804f025e3fea0a6cff100de226c473804f1ff60f7c09fc7f31fe104b60138fd100063de41698fb1006601bc44e8863029a04fc26680c9014e3e340278ffb025a3fc20a6c06f113a218c0138fd100060b4c7d88f790066013c7fd8ff10d7604be06480a71f1a04b6181815080df009c7e8800305a63ec47bc8033009e3a6c7fd4027809e0a340ee804f00de3fd435d802680df01bc0278ffb1fe23de434d86e1008e04fc7cd84f306c63faa037c36300dd03d63b08ff880df13340138ff5008e013c7fd8ff11ef21a6c370815e804f013c7fd8ff105763de4054803525b2216c6418363004e0862027c0630006013c16a899900b9013e3498003009e3f4407782a6809f3ec434980631fe20acc7bc80330152013c7f583b106a604bc7cd806f262a133438f813f0dba3fd4058829680df217c42d92d319062f3c995404f80063fc47d882b31ef202a40b28ff901ea0b6437486eb0dda3ff403782ed1f8230f4997804e80df0a347f8812d1fe5013e018877901523fc415981011be61a9c61e88b1116a4be443193150a763fdc027806f193a190c0a6404f80063fc41b983550462034402783ab1f1a0bcc7f940f59fe23ec41598f7901520a34349806301ea1c7c7fe84cd262a1dcc61e41659f623fc41598f7900661a4c031867d26563ec47bc889d10c64c54266803129921d547fe415f86ce3fac2798f9a82a3340c7fe400380063fe40a88fda82b70c9c01841518eda00c2001cfdb0062000c3ae8ffc829b172c7fa41018242096a07acff11f623f4415986ab000604043398fff01ea3e3417a8ff30756431c45892d31a4200cc7bc41019fa2000c7f88feb0762034417a83c681eb0bdc001402787623faa001cfdb00063fec3b480308007000c0a88f8c800705347ed8f7901ea04047ed8ff11ef20b1401380f50006216c641885f25b64be496980a7029a1a2c0a786ab02b63f44731943b052a3fd4323864d006a116c280824304e24aac7e0415b8d561a2c374858329923fc4162815e804f0534355814f0d161ba42c18fdb1fe23de416284cd299205447c6802710be4b4c0ad815fa96a3ec40198d210f1e3ffa0adcfdb1ef21334013885b19061f647f88fd1129e0ec47f5877926650546345814d0dd2053c355830a804f3fc41628e71110e3fd4013931e829b00c47ed876f1fed052e7c68fd1253a3ff2096c0610259026e01e809b04f2466c072821a815f1e2c057807f0756032a0a4d0e101e642620a3c099004101568cd8ccd005601543c984e30d6a549a0a1cdb501a105067b080d081271ac4280407f812601fa09bc1e7006104c63558500825b0eac068412b8e9a00c2094d3b1004104860488020823b184c048811c81d3179ca4540d1804200b401880e9024a20b40318d42819f0e640af807327fe0e940c180cf01a204841ef40e9805a04a4412806301d1049e06981bd140e2f52092c8330061047611d811c824720b40184121832e239207fc0910c26173c07f863c82030404010411f847e145a08ec0a10c79046e666821f0489046611d8f14806300c47d28020822f08ec04c863a822b1f3c17040f181e2341a089c0f11e9d026e078809a821f03c44eb410581e206e2024c29d009104062ab804881ff1544024409183e20122040c08101210196031806481fb196c0b140fb80c6059a07cc7ab06b503de031865e81df018c31a40ed80c61ab2073c06303dd0396031828681bb018c3b340d980c61c7206bc48708d1031e243846e802b128400a40c389460052060c6cd002902e636980148147126c00a409589560052047c49f002902262e3801480bf184c010405180c61712018c24100c6017c0449337011200c402f802112de05c405c85bd00c60fbc4b781710c6603b44148f3511124f646df80510a36034c0a540898062017c010896f02e202e42de863301da03c46098f3511124f6454d8dc1002a146c0398a15085a052a018c05f0062019c04a80890146030463d8ccd004225bc0b8863301da01cc00a86d9011d030602f8829012b00844b781710c6603b40188073002a019c051805f00c630446eb8dad18f20fbc36c8b551b7e08dc666808fa3360a2a044c3d7000900c6051805f004225bc0b8806301120e6404780c1153a375c63d8daf012a00c2060c05f004225bc0b880890732023c05180b90c6603b403180c701862a5c63c80c1026e34fa060c5cf1b5a181c2de8571033e12043e88525111622346df86cb121a030400a84570a6a326c11e8496818720a402f40c18b9e1ec456686a88113017c010896f02e202e431980ed0c26018c04480c10186031e02f8063266d030e2de815d07de061443f8881258a244cac281c301a6) (q (ReplayFast.packedGroup 6 0x3401a4003873a01c40014005800a0052023c0b501a101061ae80d0807f01840684039874e00e201ec7b901a100d63c680d080671c64068401fa8ee034200ec99301a1006e1e780d0802f069c068400d881e0342005c27d04fe286a002c00500420264080896f0016043c8cd863f029e18ac0068a1b03ca20642e78017011e00f40028054802f15b435a850e801b00140108099020225bc0058ccd021d002e03180210a92026428d8101001a002c00b8031005a003a00bcfa5019a00c44b780750d7e00b43a28871121a220c2c5801310de420405b88250339004e018821d03ee0faa005c021005a018c00680310016003e02e806902ed002e00580210062026400280110202133403a8327001e3e2c7d78fe100263dda007c021013200c435f810100ea003400580050022133400780171f6a3dcc7dc8035014e032442d8c8300360a9c1758084803707747d681e5253a04c47de401782020084018832701321afc03a80631f4a152400280110a3613340fd80171efe0434224803b0b9621b4438889511362274962890d11ce240c2c5845f0b76149c1c4950d0336070c0f583a71ef610a41ec4017814e005a007c00f054e0bac7cb874f1f31005e01980c910be216c9698c830b964cac3238683052a40641538fd6802700cc2e580a72521003e7c48f931f0e3dbc98a944d0b9500360028021001600340808fa523361c64a78802d0402054c03e400da3360a0438a400b800a3334002801100160b8c16a82d903ca00845e995a1003e096c31c8203013218ac30e8101005a20640078093001a006c016820319b2004c3fc80168037080c1b18cd900261e7400bc05b008d003e002801100160b8c16c81e504062064010825b0c721f1a005c02104b618e4002801100160b5453184c3002e539a005c02104b618e400280110016298c261800f002f1a44101881901a9003e002801100160ac409c8021006225bc7d28549013204040f382fd051227cc02c8329050610cc27c400b86ce008412d863926b2002c2d287c280170084315825b001600140f2836705b218e404c86e3001b510c280400b999a0016010800b000a286c1588101013215247d2896f00620c8400681a5034e1bd4054800e801b00c404c800b000a286c158861d029e06ec1b38043002e236427d84c302060d841e5830103ce003400e401780860d9c34e8f17018d001630e800b020213b427480310642008431580990a9225bc01f8e6300360e4404e94a9091a010474c81bb0a8618e400b84310009005e01e80f1011e005c02b8053012e036a020c5fd01c500fe4b78fa500620c840a780631332019407681a5034e003c01f93410025002e0a3800b009604040828031062a00842a48fa512de003c0358412801f001403180d1009a0f540ab80fb0c6e0632005c031001e02ac27780dd008200843158549005a30fc00581a700a21182005c02112de3e942e7802d0a92026400780310202041403180d100161ec40e780c281570774007c0310202041410382eb004202642a48fa5001e0a8c05585f722361ad436780f881570a8c103810501b203dc2d9400f8042018c4b780d10156176400b800f01e2030e002804d07aa02da055c02100c625bc04f80ab07a202de0c68157092a05b2055cf4d03c2001204fc701013d02a61f981368143407c068409d8d1603bc731408f931603c2045caa7015602a481a405fa1a603cc83540458826034200cc011002b4f640104011802201dc00c80210062028400a80c3004e011402f808b011e0bb4172809c8167088411580fc813b3d3404e80b30ec2409c131919281674a0c93a902523e61fcc21483ab00e205b446d80d0813b1d543a78623204647c42148811075601c406880df02d5023e47787550e9e180425b408b80be0bc412a405f8062079c0fa82aa808b00440138a1b2336008400c808f1e2a004401880a1002a030c013804503ba3d8417482e7005a022c02f406f80ba2004034c82502e50176091883318f901160088027254100462c080690042006404c93010022104c00a802707863caa00cc021003213b434a858101ad0066309896f004e017418a806f008a1a64130810b03ba06ec10387ff28f217ec8cd82e505ce0ba4175810f0d460064059809d01150066087803101a21d3c00080f5011610a44088075043a055400c83830a0202dc0fe40f5a16643e407990128167405485a80f321f501be024805c808b00b402e919b1e2e009c0ee82e71ec20ba41758fa512de043c01887f90402011402fc4350166188c0799014808b1a3c28080c70cc60044022836e80bb009c50d404f805e0082023c111007201f2013c021004e333443b93f4804f008430781170d3a011c06387a10d3a011c0638f170041000e027800300ba3de416a8ffb05a63f4437080271ffe3fc43fb80a90a3a3fd434e80470cfe00c402f870d099a135ca358ff7002a03d202fc003009e017416a8ffb05a63f447bc80a91272259202ecff1004e3ffc7d88687009e0404018805d1ff61fdc02f8ffd0dbe1d343a88ff91fee3de4019932b113e213c38684cd0d76190c98f8015008a306c089405f8006017c17a8ff280bf01747fd80271ffe3fc43fb804f00060bac17b8fd11f1a0eac60f8d3680bb3fc40138fff1f621a1c0278003054e3f447bc803326562254641805d1f1a) (ReplayFast.packedGroup 6 0x4a002c021023a00940688031000200d484f40038006001200ac0c5002900a600280150052033a025c0870009012601480fc808f00a4254404588f60052021c481000901060148aa4807f00a4551403d8126001201dc3d1000900e60428004806b10cc002403380523442018c06b002900be02d8014804b02fc00a401d8052370a00dc0291b9d00660918004802f00a460a4007809e00849e580210c8200140148007004200b40918c14800f001c0908128800f001400a809300b2005c00c80ab004e00bc00a8005002e006402c8129003a02ac013802505a61224003803907ce0d8401a4007808606bc10182f3007617e4003801b02660bd47664007802a010c10180590c5a0bd408f85171d9a16742d781450266023c00380790762052200ec015000a006400b8059006200cc01380e9003a0f9c01c82f300770bd428a4039802a011c9374031800a005402c8093243e01ac013802f8082423200ec0450041006600b8005002a016406882d50126482c21991fe802f00cc00c8005002a01640498017243200747318015000a0164049920b005e10a490b402f800a00540148059057e024c8b0920b03f2001400a80290126016415f908d099e13643779161007607ec34484491e06482c314819f04ba172c86f889511365434981816115ae222c48483b30fa61f548fb86550d3e1e1c91086930411007650d8017802a00e402c8033006200bc153803f041e032c00b82f505da047c070805f00ea022a00bc015000a016410780af00fe005c01e8425003a025c040403f802a001402c81290066466c01782a700920bd4178804b07ce00fc2fc93a501d6062c04d404b802a016487a918323ce49bc8da941f048e4902024c11f0a2a043c0c580e8807300540028059006600c401782a724a645e487591dd00720f9c92682ed235a507c12392368073005402c91dd24a600cc05890c6805f005402c802f00720002017c005002a01644d6802f230e01241f3830724dd0126014801500b200cc1ef88e525a64cac05e90b6805f00cc024802907be239447092d31906172c0174049800a0f9c183801500b2011e93884db215d00ce06880508063001400a805905e64b2a017c01500b2461c82e801500b202ec26d829123160a9c8a94029824a001603b802100620014016802900c601840b14029805a00140198005005a00c4014831502d601248cd817300e23e540f18155018e067402381b527b2005402480c5005d01260148031000a00840168091118a058c0308048808f0fc40ed4039aa120052014c005004200b401480338b02063a014c015000a0084016806302c6182c7ca809112de05ac9ec8033033a00bc03985c31f4a05540ae851b0062115c0148139018a06d401c93b511162234489890d19be032402a817280670054010802d000a25bc0b58fa502aa00c47ca8091022a018c0b14031848200540258581011a001409a8163031e01a401980d1006202fc7d281550186067402280ab027203540174031800a03fc018819c8067011c00a808d000a04d4022813904b6078c0aa801f0c2616040c7896f02d616f40da803302e6056c0ec8071073622145c98873014e0a4c0ce404b811a001497f81430269010600a8fbf243d00de008857e80630054026811d02720362005cef707623bb2002c077000a202c031821c800b008400a825b1016078c04880830082173c02b93d902ae00140178095031a4dfc0d880b301b5001600a804102f2096c048810f000a034404e80bf0152002c85f82792542035a002c04102f2096c048810f00ae020c0f18031006e090c0ab815d03be4f642e786130c5600444008055042237940258005035e002c30c813680ab00543038457005204e406e405181560052025cde5035e0262020c01504b60244028804100e6170c0ae808303c6202c02b81df00ca0174651888d121a220c57081390b0201540c0804b02ed019600a80d1013a02fc7c1405d802a075c0ea85cf0c2618ec039815d00b200440a08047016616040c0860708ae00a48018fd7027a04ec1f0897711c2320ca8688f90cca041a020c01500a20574041825b0122016430981e3101608ec02b863b005e063425e807d019a034c0618509125202d400881991126014c0e380c101720104059405399720292028c08304b6078c02b8156806f1ebc3678036802b005402e806300a50056091802100ba005404888c500ba00b4028405d824a0172030c0d1013d0176120805700c10016a3d8e81000a0222026c0910365007e3098091003d012e22b80c8802b008401680150246173c78a8064802b00b44b7812300960054028819100ba050c0918f8500da0132018c0b70061027e04f803080df01bc018400f801e00c2002c0050225026e002809a81bb001408d40db824e00c203cc07900610366248803081af17dc01840d5883200c2068c00501c903360de803081931b5401840c7870600c2061c109006102d60e480308157081401840a9a83600c2053c3250061027600280e68133001494f4097800a4b0a049c3290061021618f803080fb1cc4018406b8e0600c2034c6ff006101960028c0080c300140d6405d800a056202dc5330061016629d803080af20940184053800a05fa028c0051b6101360028c66809700145cc4015800a29c2004c0210062150428d8008801b))) (q (ReplayFast.packedGroup 3 0x10a002c021006e4f62001c00d0042003c00382410006006400e400380220904010811d0006019c01e8009000a006406980c7054205041f180a10091000e01080050016466c0088003005a01ba008c02112de00b400940038042000c08e400f803200b400b400d82320082005c00b000a008411d86130c7600440158a1b012e014a005c021023a00f411d896f000a009c026802d00a602b4005800d1fb6004c038800e801b00844b78019008e004a005c0210476184c31d80a3018202b434880050406047401e862b0ff20d9c1b1800d19b219a403d8d7f108e002c105404d800a466c1208021023a25bc002806f0006) (q (ReplayFast.packedGroup 1 0x8400180351f4a003c00f802500464d940224005800604040088073003200f4010802f005a3e9400b8041007e001400d80150066012c014887f258a) (ReplayFast.packedGroup 0 0x18c008800501a200c4000803b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3206 u94 94) u128 128),(R Z6848 u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4309,(R Z7647 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z5291,Z1602,Z1602⟩,⟨(R u45 Z2330 45),Z6012,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3433,(R Z6969 u70 70),Z166⟩,⟨(R Z1036 u92 92),(R Z4678 u120 120),Z7838,(R Z1036 u92 92)⟩,⟨(R u107 Z1819 107),Z5444,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3637,(R Z7184 u16 16),Z366⟩,⟨(R u87 Z1189 87),Z4860,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1997,Z5691,Z1997,Z1997⟩,⟨Z2749,Z6468,Z2749,Z2749⟩⟩,⟨⟨(R Z588 u16 16),Z3843,(R Z7459 u94 94),(R Z588 u16 16)⟩,⟨Z1386,Z5014,Z1386,Z1386⟩,⟨Z2204,Z5796,Z2204,Z2204⟩,⟨Z2946,(R Z6725 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3262 u128 128),Z6872,(R u65 Z30 65)⟩,⟨(R u90 Z926 90),Z4508,Z7676,(R u90 Z926 90)⟩,⟨Z1621,Z5320,Z1621,Z1621⟩,⟨Z2382,(R Z6060 u70 70),Z2382,Z2382⟩⟩,⟨⟨Z191,Z3498,(R (R Z7001 u70 70) u94 94),Z191⟩,⟨(R u87 Z1082 87),(R Z4720 u120 120),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,Z5465,Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6334,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z399,Z3680,(R (R Z7311 u16 16) u94 94),Z399⟩,⟨Z1217,(R Z4885 u120 120),Z1217,Z1217⟩,⟨Z2052,(R Z5721 u120 120),Z2052,Z2052⟩,⟨(R Z2782 u120 120),(R (R Z6534 u92 92) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z3958 u120 120),(R Z7525 u92 92),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5041,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2230 107),(R Z5824 u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z6767 u16 16),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R Z6913 u70 70),(R u65 Z65 65)⟩,⟨Z986,Z4564,(R Z7742 u92 92),Z986⟩,⟨(R (R Z1675 u94 94) u128 128),Z5368,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(R Z6094 u70 70),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z268 u14 14),Z3551,(R Z7031 u70 70),(R Z268 u14 14)⟩,⟨Z1107,Z4784,Z1107,Z1107⟩,⟨(R u109 Z1918 109),Z5489,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u60 60),Z6388,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3756,(R Z7402 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1239,(R Z4933 u120 120),Z1239,Z1239⟩,⟨Z2068,(R Z5749 u120 120),Z2068,Z2068⟩,⟨(R u87 Z2829 87),(R Z6580 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z746 u16 16),Z4056,Z7558,(R Z746 u16 16)⟩,⟨Z1506,Z5203,Z1506,Z1506⟩,⟨(R u43 Z2249 43),(R Z5849 u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z6796 u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3376,(R Z6942 u70 70),(R u65 Z128 65)⟩,⟨Z1004,Z4614,(R Z7785 u94 94),Z1004⟩,⟨Z1768,Z5392,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6152,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z333,Z3598,Z7122,Z333⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4809 u120 120),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1965,Z5655,Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z6430,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3799,Z7428,(R u43 Z525 43)⟩,⟨(R u90 Z1341 90),Z4964,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2099 u120 120),(R Z5770 u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u64 Z2851 64),Z6660,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4116,(R Z7601 u94 94),(R u78 Z806 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5257,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2312 45),Z5974,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),Z6822,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3210 u94 94) u128 128),(R Z6852 u94 94),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4340,(R Z7653 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1606 87),Z5302,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2335 45),(R Z6032 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z174,Z3460,(R Z6974 u70 70),Z174⟩,⟨(R Z1040 u92 92),Z4692,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1849,Z5449,Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z6284 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3651,(R Z7218 u94 94),(R Z377 u16 16)⟩,⟨(R u87 Z1193 87),(R Z4864 u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,Z5700,Z2020,Z2020⟩,⟨Z2756,Z6480,Z2756,Z2756⟩⟩,⟨⟨Z596,Z3861,Z7474,Z596⟩,⟨Z1400,Z5020,Z1400,Z1400⟩,⟨(R u43 Z2212 43),Z5801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6735,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3268 64),(R (R Z6885 u16 16) u70 70),(R u1 Z36 1)⟩,⟨(R Z957 u23 23),Z4515,Z7683,(R Z957 u23 23)⟩,⟨(R u64 Z1629 64),Z5325,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6068 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R (R Z7005 u70 70) u94 94),(R u1 Z200 1)⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨Z1880,(R Z5469 u120 120),Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z6354,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z403 u70 70),Z3688,(R Z7327 u16 16),(R Z403 u70 70)⟩,⟨Z1221,Z4892,Z1221,Z1221⟩,⟨Z2056,Z5731,Z2056,Z2056⟩,⟨(R Z2786 u120 120),(R Z6544 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4012,(R Z7531 u94 94),(R u109 Z657 109)⟩,⟨Z1467,(R Z5047 u120 120),Z1467,Z1467⟩,⟨(R u107 Z2235 107),Z5830,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z6775 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3324,(R (R (R Z6923 u16 16) u70 70) u94 94),Z88⟩,⟨Z992,Z4572,(R Z7755 u92 92),Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5374,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6116,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3559,(R (R Z7059 u16 16) u94 94),(R Z272 u14 14)⟩,⟨Z1111,Z4791,Z1111,Z1111⟩,⟨(R u109 Z1931 109),Z5494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2653 u60 60),Z6402,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u78 Z492 78),Z3761,Z7408,(R u78 Z492 78)⟩,⟨Z1254,Z4942,Z1254,Z1254⟩,⟨Z2077,Z5755,Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R Z6588 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z750,Z4080,Z7571,Z750⟩,⟨(R Z1514 u94 94),Z5212,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5856,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z6802,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3385,(R Z6951 u70 70),Z146⟩,⟨Z1008,Z4632,(R Z7791 u94 94),Z1008⟩,⟨Z1778,Z5398,Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3603,(R Z7138 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),Z4839,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3813,(R Z7435 u94 94),(R u107 Z547 107)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z4994,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5775 u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2855 64),Z6680,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 Z814 78),Z4216,Z7607,(R u78 Z814 78)⟩,⟨Z1576,(R Z5264 u120 120),Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z5984,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3153,Z6826,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3220 64),Z6857,(R u65 Z21 65)⟩,⟨(R Z904 u26 26),(R Z4356 u120 120),(R Z7657 u94 94),(R Z904 u26 26)⟩,⟨Z1611,(R Z5308 u120 120),Z1611,Z1611⟩,⟨(R u109 Z2358 109),(R Z6044 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z179,Z3465,(R Z6978 u70 70),Z179⟩,⟨(R Z1063 u23 23),Z4704,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1858,Z5454,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6304,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z3660,(R Z7259 u94 94),Z385⟩,⟨(R u87 Z1199 87),Z4869,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2043,Z5707,Z2043,Z2043⟩,⟨Z2768,Z6488,Z2768,Z2768⟩⟩,⟨⟨(R Z614 u92 92),Z3875,Z7480,(R Z614 u92 92)⟩,⟨(R Z1410 u92 92),Z5027,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5807 u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),Z6740,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3278 64),(R (R Z6892 u70 70) u94 94),(R u1 Z40 1)⟩,⟨(R Z962 u23 23),(R Z4540 u120 120),Z7708,(R Z962 u23 23)⟩,⟨Z1636,Z5354,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6076 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R Z7011 u70 70),(R u65 Z233 65)⟩,⟨Z1099,(R Z4747 u120 120),Z1099,Z1099⟩,⟨Z1885,Z5476,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6364 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R (R (R Z7353 u16 16) u92 92) u94 94),(R u65 Z437 65)⟩,⟨(R Z1226 u23 23),Z4897,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2060,Z5737,Z2060,Z2060⟩,⟨Z2795,(R Z6560 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z710 78),Z4030,(R Z7535 u94 94),(R u78 Z710 78)⟩,⟨Z1471,(R Z5053 u120 120),Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z5837,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6783 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R Z6933 u70 70),(R u1 Z104 1)⟩,⟨Z996,Z4582,(R Z7772 u94 94),Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5380,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6124,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z305,Z3581,(R Z7086 u94 94),Z305⟩,⟨Z1115,(R Z4795 u120 120),Z1115,Z1115⟩,⟨Z1953,(R Z5499 u120 120),Z1953,Z1953⟩,⟨Z2664,(R Z6412 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u90 Z499 90),Z3767,Z7415,(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),Z4950,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2084,Z5760,Z2084,Z2084⟩,⟨Z2843,Z6612,Z2843,Z2843⟩⟩,⟨⟨Z758,Z4092,(R Z7579 u94 94),Z758⟩,⟨Z1521,Z5220,Z1521,Z1521⟩,⟨(R u107 Z2275 107),(R Z5864 u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3121 45),(R Z6808 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z158,Z3394,(R (R Z6961 u70 70) u92 92),Z158⟩,⟨Z1019,Z4646,Z7804,Z1019⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z6204,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z353,Z3610,(R Z7142 u94 94),Z353⟩,⟨(R u87 Z1181 87),Z4849,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1986,(R Z5668 u120 120),Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R Z6454 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3818,(R Z7449 u92 92),(R u107 Z556 107)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5002,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2155,Z5781,Z2155,Z2155⟩,⟨Z2863,(R (R Z6715 u16 16) u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u78 Z818 78),Z4246,Z7623,(R u78 Z818 78)⟩,⟨Z1584,Z5272,Z1584,Z1584⟩,⟨(R u109 Z2321 109),(R Z5991 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3171 64),(R (R Z6839 u92 92) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,Z6865,(R u65 Z25 65)⟩,⟨(R Z908 u26 26),Z4476,Z7667,(R Z908 u26 26)⟩,⟨(R u87 Z1615 87),Z5316,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6052 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z187,Z3491,(R Z6986 u70 70),Z187⟩,⟨(R Z1068 u23 23),(R Z4716 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,(R Z5460 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z6320,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3672,(R Z7263 u94 94),Z389⟩,⟨Z1213,Z4876,Z1213,Z1213⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨Z2778,Z6506,Z2778,Z2778⟩⟩,⟨⟨Z618,Z3885,(R Z7503 u94 94),Z618⟩,⟨Z1419,Z5035,Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z5816,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2984 124),Z6745,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R Z3286 u60 60) 64),(R Z6898 u70 70),(R u1 Z44 1)⟩,⟨Z971,Z4554,(R (R Z7736 u92 92) u94 94),Z971⟩,⟨(R Z1646 u16 16),Z5363,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2479,(R Z6084 u70 70),Z2479,Z2479⟩⟩,⟨⟨Z250,Z3545,(R Z7018 u70 70),Z250⟩,⟨Z1103,Z4774,Z1103,Z1103⟩,⟨Z1889,Z5482,Z1889,Z1889⟩,⟨(R u113 Z2617 113),Z6374,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3719,(R (R Z7366 u16 16) u94 94),Z459⟩,⟨(R u87 Z1232 87),Z4921,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,(R Z5743 u120 120),Z2064,Z2064⟩,⟨(R Z2811 u23 23),(R Z6572 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4042,Z7546,(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1490,Z5197,Z1490,Z1490⟩,⟨(R u43 Z2243 43),(R Z5843 u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),Z6788,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R Z6938 u70 70),(R u65 Z118 65)⟩,⟨Z1000,Z4588,(R Z7779 u94 94),Z1000⟩,⟨Z1746,Z5385,Z1746,Z1746⟩,⟨(R u113 Z2507 113),(R Z6134 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3587,(R Z7108 u92 92),(R Z324 u23 23)⟩,⟨Z1134,Z4803,Z1134,Z1134⟩,⟨Z1961,(R Z5505 u120 120),Z1961,Z1961⟩,⟨(R u124 Z2674 124),Z6420,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u90 Z505 90),Z3793,Z7420,(R u90 Z505 90)⟩,⟨(R u90 Z1284 90),Z4957,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2093,Z5766,Z2093,Z2093⟩,⟨Z2847,Z6634,Z2847,Z2847⟩⟩,⟨⟨Z775,(R Z4106 u120 120),(R Z7597 u94 94),Z775⟩,⟨(R (R Z1540 u14 14) u26 26),Z5251,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z5902,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3137 109),Z6812,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z162,Z3415,(R Z6965 u70 70),Z162⟩,⟨Z1027,Z4666,Z7819,Z1027⟩,⟨(R u43 Z1802 43),(R Z5413 u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),(R Z6242 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3620,Z7148,Z359⟩,⟨(R u87 Z1185 87),(R Z4855 u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1993 u70 70),Z5679,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2726 113),(R Z6459 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3828,(R Z7455 u94 94),Z565⟩,⟨Z1365,(R Z5008 u120 120),Z1365,Z1365⟩,⟨Z2178,Z5788,Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z6721 u70 70) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z828,Z4296,(R (R Z7643 u92 92) u94 94),Z828⟩,⟨(R Z1594 u23 23),Z5278,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2325 109),Z6000,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R Z6843 u92 92),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3207 u94 94) u128 128),(R Z6849 u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4312,(R Z7648 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1603 87),Z5293,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3434,(R Z6971 u70 70),Z167⟩,⟨(R Z1037 u92 92),(R Z4680 u120 120),Z7843,(R Z1037 u92 92)⟩,⟨(R u107 Z1827 107),Z5446,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R Z6258 u16 16) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z369,Z3639,Z7189,Z369⟩,⟨(R u87 Z1190 87),Z4861,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨Z2750,Z6469,Z2750,Z2750⟩⟩,⟨⟨Z589,Z3845,Z7462,Z589⟩,⟨Z1397,Z5016,Z1397,Z1397⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨Z2952,(R Z6727 u70 70),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z6874,(R u65 Z32 65)⟩,⟨(R u90 Z927 90),Z4510,Z7678,(R u90 Z927 90)⟩,⟨Z1625,Z5321,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6062 u70 70) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z192,Z3500,(R (R Z7002 u70 70) u94 94),Z192⟩,⟨(R u87 Z1083 87),Z4729,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,Z5466,Z1876,Z1876⟩,⟨(R u49 Z2578 49),Z6340,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z400 u70 70),Z3682,(R Z7320 u16 16),(R Z400 u70 70)⟩,⟨Z1218,Z4887,Z1218,Z1218⟩,⟨Z2053,Z5723,Z2053,Z2053⟩,⟨(R Z2783 u120 120),(R (R Z6536 u92 92) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3976,(R Z7526 u92 92),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5043 u120 120),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2232 107),Z5826,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2989,(R (R Z6770 u16 16) u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,(R (R Z6917 u16 16) u70 70),(R u65 Z69 65)⟩,⟨Z989,Z4566,(R Z7744 u92 92),Z989⟩,⟨(R (R Z1676 u92 92) u128 128),Z5371,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2486 u128 128),(R Z6096 u70 70),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z3553,(R Z7032 u70 70),(R Z269 u14 14)⟩,⟨Z1108,Z4787,Z1108,Z1108⟩,⟨(R u109 Z1924 109),(R Z5490 u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),Z6392,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3758,Z7405,(R (R Z485 u14 14) u26 26)⟩,⟨Z1241,Z4935,Z1241,Z1241⟩,⟨Z2069,Z5752,Z2069,Z2069⟩,⟨Z2830,(R Z6582 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z747 u16 16),Z4062,Z7567,(R Z747 u16 16)⟩,⟨Z1507,(R Z5204 u120 120),Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z5852,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z6797 u94 94),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R Z6943 u70 70),(R u65 Z130 65)⟩,⟨Z1005,Z4616,(R Z7787 u94 94),Z1005⟩,⟨Z1769,(R Z5393 u120 120),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3599,(R (R Z7128 u92 92) u94 94),(R u87 Z336 87)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4811,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨(R u49 Z2693 49),Z6432,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3800,Z7429,(R u43 Z530 43)⟩,⟨(R u90 Z1342 90),Z4965,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2100 u120 120),Z5772,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z807 78),Z4120,(R Z7602 u94 94),(R u78 Z807 78)⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3147 109),Z6823,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R Z6853 u94 94),(R u1 Z18 1)⟩,⟨Z883,Z4350,(R Z7654 u94 94),Z883⟩,⟨(R u87 Z1607 87),(R Z5303 u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2337 45),(R Z6036 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z176,Z3462,(R Z6975 u70 70),Z176⟩,⟨(R Z1041 u92 92),(R Z4694 u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1850,(R Z5450 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6296,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3653,(R Z7229 u94 94),(R Z378 u16 16)⟩,⟨(R u87 Z1194 87),Z4866,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,Z5701,Z2021,Z2021⟩,⟨Z2757,Z6482,Z2757,Z2757⟩⟩,⟨⟨Z602,Z3866,Z7475,Z602⟩,⟨(R Z1407 u92 92),Z5023,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2214 43),(R Z5803 u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2971 u26 26),Z6736,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3272 64),(R Z6886 u70 70),(R u1 Z37 1)⟩,⟨(R Z958 u23 23),Z4516,(R Z7698 u94 94),(R Z958 u23 23)⟩,⟨Z1630,Z5326,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6070 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3506,(R (R Z7006 u70 70) u94 94),(R u1 Z206 1)⟩,⟨Z1096,Z4741,Z1096,Z1096⟩,⟨Z1882,Z5471,Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z6356,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3690,(R Z7328 u16 16),(R Z405 u70 70)⟩,⟨(R Z1222 u23 23),Z4893,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2057,Z5733,Z2057,Z2057⟩,⟨Z2787,(R Z6552 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z659 109),Z4016,(R Z7532 u94 94),(R u109 Z659 109)⟩,⟨Z1468,Z5049,Z1468,Z1468⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6779,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R (R Z6927 u16 16) u70 70),(R u1 Z89 1)⟩,⟨Z993,(R Z4574 u120 120),(R Z7769 u94 94),Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5375,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3560,Z7069,(R Z273 u14 14)⟩,⟨Z1112,Z4792,Z1112,Z1112⟩,⟨Z1939,(R Z5495 u120 120),Z1939,Z1939⟩,⟨(R Z2654 u60 60),Z6404,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u78 Z496 78),Z3763,Z7411,(R u78 Z496 78)⟩,⟨Z1273,Z4946,Z1273,Z1273⟩,⟨Z2079,Z5756,Z2079,Z2079⟩,⟨(R Z2834 u120 120),(R Z6590 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z752,Z4082,Z7573,Z752⟩,⟨(R Z1515 u94 94),Z5215,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),(R Z5858 u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z6803,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z148,Z3388,(R Z6953 u70 70),Z148⟩,⟨Z1009,(R Z4634 u120 120),(R Z7792 u94 94),Z1009⟩,⟨Z1779,(R Z5399 u120 120),Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6188,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3604,(R Z7139 u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1178 87),Z4844,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1975,Z5663,Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z6442,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3814,(R (R Z7444 u92 92) u94 94),(R u107 Z548 107)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z4998 u120 120),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5777,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2857 64),Z6682,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4236,Z7608,(R u78 Z815 78)⟩,⟨Z1578,Z5267,Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z5986,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z6829 u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,Z6859,(R u65 Z22 65)⟩,⟨(R Z905 u26 26),Z4362,(R Z7658 u94 94),(R Z905 u26 26)⟩,⟨(R u87 Z1612 87),(R Z5309 u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6046 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z182,Z3467,(R Z6980 u70 70),Z182⟩,⟨(R Z1064 u23 23),Z4706,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6312 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3665,(R Z7260 u94 94),Z386⟩,⟨(R u87 Z1200 87),Z4870,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2044,Z5708,Z2044,Z2044⟩,⟨Z2769,(R Z6494 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z615 u92 92),Z3880,Z7483,(R Z615 u92 92)⟩,⟨(R Z1411 u92 92),Z5028,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2223 43),Z5809,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6741,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3279 64),(R Z6893 u70 70),(R u1 Z41 1)⟩,⟨(R u87 Z967 87),Z4548,(R (R Z7733 u92 92) u94 94),(R u87 Z967 87)⟩,⟨(R u64 Z1638 64),Z5356,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2435,(R Z6078 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),Z3522,(R Z7012 u70 70),(R u65 Z237 65)⟩,⟨Z1100,Z4749,Z1100,Z1100⟩,⟨Z1886,(R Z5477 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6366 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,(R (R Z7358 u16 16) u92 92),(R u65 Z440 65)⟩,⟨(R u87 Z1228 87),(R Z4899 u120 120),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2061,(R Z5739 u120 120),Z2061,Z2061⟩,⟨Z2808,(R Z6562 u92 92),Z2808,Z2808⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4032,(R Z7536 u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1473,Z5056,Z1473,Z1473⟩,⟨(R u107 Z2240 107),(R Z5839 u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R Z6784 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R Z6934 u70 70),(R u65 Z115 65)⟩,⟨Z997,Z4583,(R Z7776 u94 94),Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5381,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z6126,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z309,Z3582,Z7089,Z309⟩,⟨Z1122,Z4797,Z1122,Z1122⟩,⟨Z1955,Z5501,Z1955,Z1955⟩,⟨(R u124 Z2668 124),(R Z6414 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u90 Z501 90),Z3769,Z7417,(R u90 Z501 90)⟩,⟨(R Z1279 u26 26),Z4951,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,Z5762,Z2086,Z2086⟩,⟨Z2844,Z6620,Z2844,Z2844⟩⟩,⟨⟨Z772,Z4100,Z7584,Z772⟩,⟨Z1523,Z5221,Z1523,Z1523⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5865 u120 120),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3124 45),(R Z6809 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z159,Z3395,(R (R Z6962 u70 70) u94 94),Z159⟩,⟨Z1021,Z4648,Z7808,Z1021⟩,⟨Z1784,(R Z5408 u120 120),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6216,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3613,(R Z7143 u94 94),Z354⟩,⟨(R u87 Z1182 87),Z4850,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,Z5670,Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R Z6456 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3821,(R Z7450 u92 92),(R u107 Z557 107)⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨Z2893,(R Z6716 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z819 78),Z4248,Z7624,(R u78 Z819 78)⟩,⟨Z1585,(R Z5273 u120 120),Z1585,Z1585⟩,⟨(R u109 Z2322 109),(R Z5992 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3173 64),(R Z6840 u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),Z6869,(R u65 Z27 65)⟩,⟨(R u90 Z920 90),Z4486,Z7669,(R u90 Z920 90)⟩,⟨(R u87 Z1616 87),Z5317,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2363 109),(R Z6054 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z188,Z3493,(R (R (R Z6992 u70 70) u92 92) u94 94),Z188⟩,⟨(R u87 Z1070 87),(R Z4717 u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1869,Z5462,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6324,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z396,Z3674,(R Z7294 u16 16),Z396⟩,⟨Z1214,Z4878,Z1214,Z1214⟩,⟨Z2049,(R Z5713 u120 120),Z2049,Z2049⟩,⟨Z2779,Z6516,Z2779,Z2779⟩⟩,⟨⟨(R u45 Z631 45),Z3886,Z7506,(R u45 Z631 45)⟩,⟨Z1421,Z5036,Z1421,Z1421⟩,⟨(R u107 Z2227 107),Z5818,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z6754 u92 92),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R Z3290 u60 60) 64),(R Z6904 u70 70),(R u1 Z45 1)⟩,⟨(R u87 Z979 87),Z4556,(R (R Z7737 u92 92) u94 94),(R u87 Z979 87)⟩,⟨Z1659,Z5364,Z1659,Z1659⟩,⟨(R Z2482 u128 128),(R Z6086 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z251,Z3546,(R Z7023 u70 70),Z251⟩,⟨Z1104,(R Z4780 u120 120),Z1104,Z1104⟩,⟨Z1890,Z5483,Z1890,Z1890⟩,⟨Z2626,Z6376,Z2626,Z2626⟩⟩,⟨⟨Z463,Z3733,(R Z7377 u16 16),Z463⟩,⟨(R u87 Z1233 87),Z4926,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2065,Z5745,Z2065,Z2065⟩,⟨(R Z2812 u23 23),(R Z6574 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4044,Z7552,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1491,Z5198,Z1491,Z1491⟩,⟨(R u43 Z2244 43),Z5845,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3080 124),Z6789,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,(R Z6939 u70 70),(R u65 Z125 65)⟩,⟨Z1001,Z4604,(R Z7782 u94 94),Z1001⟩,⟨Z1754,(R Z5386 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6136 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3589,(R Z7109 u94 94),(R Z325 u23 23)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4805,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1962,Z5508,Z1962,Z1962⟩,⟨(R Z2677 u120 120),Z6422,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,Z3794,(R Z7424 u92 92),Z512⟩,⟨(R u90 Z1287 90),Z4960,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2096 u120 120),Z5767,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z2848 64),Z6638,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z776,(R Z4107 u120 120),(R Z7598 u94 94),Z776⟩,⟨(R Z1541 u26 26),Z5253,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2301 45),(R Z5954 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3139 109),(R Z6819 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z163,Z3417,(R Z6966 u70 70),Z163⟩,⟨Z1028,Z4668,Z7820,Z1028⟩,⟨Z1807,(R Z5414 u120 120),Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R Z6244 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3632,Z7149,Z360⟩,⟨(R u87 Z1186 87),Z4857,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1994 u70 70),(R Z5683 u120 120),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2731,(R Z6460 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z579,Z3829,(R Z7456 u94 94),Z579⟩,⟨Z1371,Z5010,Z1371,Z1371⟩,⟨Z2201,Z5789,Z2201,Z2201⟩,⟨(R u113 Z2934 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4298 u120 120),(R Z7644 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,(R Z5281 u120 120),Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z6002,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3189,(R Z6844 u92 92),Z3189,Z3189⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3208 u94 94) u128 128),(R Z6850 u94 94),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4330,(R Z7649 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z5296,Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z6018,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3436,(R (R Z6972 u70 70) u92 92),Z172⟩,⟨Z1038,Z4688,Z1038,Z1038⟩,⟨(R u107 Z1828 107),Z5447,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z6260 u16 16) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z372,Z3641,(R Z7193 u94 94),Z372⟩,⟨(R u87 Z1191 87),Z4862,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2012,(R Z5694 u120 120),Z2012,Z2012⟩,⟨Z2754,Z6476,Z2754,Z2754⟩⟩,⟨⟨(R Z590 u16 16),Z3847,Z7464,(R Z590 u16 16)⟩,⟨Z1398,(R Z5017 u120 120),Z1398,Z1398⟩,⟨Z2206,(R Z5798 u120 120),Z2206,Z2206⟩,⟨Z2963,(R Z6732 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3266 64),Z6875,(R u65 Z34 65)⟩,⟨Z932,Z4512,Z7679,Z932⟩,⟨Z1626,Z5322,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6064 u70 70) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z193,Z3501,(R (R Z7003 u70 70) u94 94),Z193⟩,⟨(R u87 Z1084 87),Z4731,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1877,Z5467,Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3683,(R (R Z7322 u16 16) u92 92),(R Z401 u70 70)⟩,⟨Z1219,Z4889,Z1219,Z1219⟩,⟨Z2054,Z5724,Z2054,Z2054⟩,⟨(R Z2784 u120 120),(R Z6540 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4008,(R Z7527 u92 92),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5045,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2233 107),Z5827,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2991 90),(R Z6772 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R (R Z6919 u16 16) u70 70),(R u65 Z70 65)⟩,⟨Z990,Z4568,(R Z7748 u92 92),Z990⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5372,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2490 49),(R Z6108 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3555,(R Z7044 u94 94),Z270⟩,⟨Z1109,Z4788,Z1109,Z1109⟩,⟨(R u109 Z1925 109),Z5492,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z6394,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z486 78),Z3759,Z7406,(R u78 Z486 78)⟩,⟨Z1244,Z4937,Z1244,Z1244⟩,⟨Z2072,Z5753,Z2072,Z2072⟩,⟨(R u87 Z2831 87),(R Z6584 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z748 u16 16),Z4064,(R Z7568 u92 92),(R Z748 u16 16)⟩,⟨Z1510,Z5206,Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z5853 u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6800,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3380,(R Z6944 u70 70),Z139⟩,⟨Z1006,Z4620,(R Z7788 u94 94),Z1006⟩,⟨Z1771,Z5395,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6160,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3601,(R Z7129 u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1175 87),Z4812,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,(R Z5659 u120 120),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6434,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3810,Z7430,(R u43 Z531 43)⟩,⟨(R u90 Z1343 90),Z4991,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2101 u120 120),Z5773,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2853,Z6674,Z2853,Z2853⟩⟩,⟨⟨Z809,Z4212,(R Z7603 u94 94),Z809⟩,⟨Z1573,Z5259,Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3150 109),Z6824,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3213 64),(R Z6854 u94 94),(R u65 Z19 65)⟩,⟨Z896,Z4352,(R Z7655 u94 94),Z896⟩,⟨Z1608,Z5305,Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R (R Z6040 u16 16) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z177,Z3463,(R Z6976 u70 70),Z177⟩,⟨Z1042,(R Z4696 u120 120),Z1042,Z1042⟩,⟨Z1853,Z5452,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6298,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3654,Z7234,(R Z379 u16 16)⟩,⟨(R u87 Z1196 87),Z4867,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2026,(R Z5703 u120 120),Z2026,Z2026⟩,⟨Z2759,Z6484,Z2759,Z2759⟩⟩,⟨⟨Z609,Z3868,Z7477,Z609⟩,⟨(R Z1408 u92 92),Z5024,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2216 43),Z5805,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6738 u92 92),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3273 64),(R Z6888 u70 70),(R u1 Z38 1)⟩,⟨(R Z959 u23 23),Z4520,(R Z7700 u94 94),(R Z959 u23 23)⟩,⟨(R u64 Z1632 64),Z5352,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6072 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3517,(R (R Z7007 u70 70) u94 94),(R u65 Z231 65)⟩,⟨Z1097,Z4745,Z1097,Z1097⟩,⟨Z1883,Z5472,Z1883,Z1883⟩,⟨(R u113 Z2603 113),Z6358,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3691,(R (R Z7334 u16 16) u94 94),Z406⟩,⟨(R Z1223 u23 23),(R Z4894 u120 120),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2058,(R Z5734 u120 120),Z2058,Z2058⟩,⟨Z2790,(R Z6554 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u109 Z660 109),Z4026,(R Z7533 u94 94),(R u109 Z660 109)⟩,⟨Z1469,Z5050,Z1469,Z1469⟩,⟨(R u107 Z2237 107),(R Z5833 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6780,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R (R Z6928 u16 16) u70 70),(R u1 Z91 1)⟩,⟨Z994,(R Z4576 u120 120),(R Z7770 u94 94),Z994⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5377,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z6120,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3572,(R Z7073 u94 94),Z300⟩,⟨Z1113,Z4793,Z1113,Z1113⟩,⟨Z1943,Z5497,Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6406,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3764,(R Z7413 u92 92),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),Z4947,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2080,(R Z5757 u120 120),Z2080,Z2080⟩,⟨Z2841,(R Z6592 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z753,Z4084,Z7574,Z753⟩,⟨(R Z1516 u94 94),Z5217,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),(R Z5859 u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3108 45),Z6804,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z154,Z3392,(R Z6959 u70 70),Z154⟩,⟨Z1016,(R Z4636 u120 120),(R Z7794 u94 94),Z1016⟩,⟨Z1780,Z5402,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6196 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3608,(R Z7140 u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1179 87),(R Z4845 u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1981,Z5665,Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6450,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3816,(R Z7447 u92 92),(R u107 Z551 107)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5000,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5778,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2858 64),Z6692,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4238 u120 120),Z7612,(R u78 Z816 78)⟩,⟨Z1579,Z5268,Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R Z5989 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3162 64),(R Z6830 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3248,Z6860,(R u65 Z23 65)⟩,⟨Z906,Z4364,Z7660,Z906⟩,⟨(R u87 Z1613 87),Z5312,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2360 109),(R Z6048 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z185,Z3488,(R (R Z6983 u70 70) u94 94),Z185⟩,⟨(R Z1065 u23 23),Z4708,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1862,Z5458,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z6314 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z387,Z3670,(R Z7261 u94 94),Z387⟩,⟨Z1201,Z4871,Z1201,Z1201⟩,⟨Z2046,Z5710,Z2046,Z2046⟩,⟨Z2770,(R Z6496 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z616 u92 92),Z3881,(R Z7492 u94 94),(R Z616 u92 92)⟩,⟨Z1412,(R Z5032 u120 120),Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R Z5812 u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2978,Z6742,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3280 64),(R Z6895 u70 70),(R u1 Z42 1)⟩,⟨(R u87 Z968 87),Z4550,(R (R Z7734 u92 92) u94 94),(R u87 Z968 87)⟩,⟨(R u64 Z1640 64),(R Z5359 u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2457 u16 16),(R Z6080 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3524,(R Z7013 u70 70),(R u65 Z239 65)⟩,⟨Z1101,Z4750,Z1101,Z1101⟩,⟨Z1887,Z5479,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z6368 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3715,(R (R Z7363 u16 16) u94 94),(R u65 Z449 65)⟩,⟨(R u87 Z1229 87),(R Z4900 u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2062,Z5741,Z2062,Z2062⟩,⟨(R Z2809 u23 23),(R Z6564 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4034 u120 120),Z7540,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1477,Z5193,Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z5841,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),Z6786,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,(R (R Z6936 u70 70) u92 92),(R u65 Z116 65)⟩,⟨Z998,Z4584,(R Z7777 u94 94),Z998⟩,⟨Z1731,Z5383,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6130 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z318,Z3583,(R Z7098 u94 94),Z318⟩,⟨Z1125,Z4798,Z1125,Z1125⟩,⟨Z1956,Z5502,Z1956,Z1956⟩,⟨(R u124 Z2669 124),(R Z6416 u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3773,Z7418,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1281 90),Z4955,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2088,Z5763,Z2088,Z2088⟩,⟨(R u64 Z2845 64),Z6624,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z773,Z4104,(R (R Z7588 u92 92) u94 94),Z773⟩,⟨Z1528,Z5247,Z1528,Z1528⟩,⟨(R u107 Z2277 107),Z5868,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3125 45),Z6810,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z160,Z3399,(R Z6963 u70 70),Z160⟩,⟨Z1022,(R Z4658 u120 120),Z7809,Z1022⟩,⟨(R u43 Z1789 43),Z5410,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z6236 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z356,Z3614,Z7146,Z356⟩,⟨(R u87 Z1183 87),Z4852,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1991 u70 70),Z5671,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2720 113),(R Z6457 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3823,(R Z7453 u94 94),(R u107 Z558 107)⟩,⟨Z1361,Z5005,Z1361,Z1361⟩,⟨Z2176,(R Z5784 u120 120),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z6718 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z820,Z4252,(R Z7634 u94 94),Z820⟩,⟨Z1588,Z5275,Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R Z5994 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3174 64),(R Z6841 u92 92),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),Z6870,(R u65 Z28 65)⟩,⟨(R u90 Z923 90),(R Z4498 u120 120),Z7673,(R u90 Z923 90)⟩,⟨Z1617,Z5318,Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6056 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z189,Z3495,(R (R Z6993 u70 70) u92 92),Z189⟩,⟨(R u87 Z1071 87),(R Z4718 u120 120),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6328,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z397,Z3675,(R (R Z7298 u16 16) u94 94),Z397⟩,⟨Z1215,(R Z4879 u120 120),Z1215,Z1215⟩,⟨Z2050,Z5715,Z2050,Z2050⟩,⟨Z2780,Z6518,Z2780,Z2780⟩⟩,⟨⟨(R u45 Z633 45),Z3887,Z7507,(R u45 Z633 45)⟩,⟨Z1430,(R Z5038 u120 120),Z1430,Z1430⟩,⟨(R u107 Z2228 107),(R Z5819 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2986 124),(R Z6755 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z6905 u70 70),(R u65 Z63 65)⟩,⟨(R u87 Z980 87),Z4560,(R (R Z7738 u92 92) u94 94),(R u87 Z980 87)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5365,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨Z2483,(R Z6088 u70 70),Z2483,Z2483⟩⟩,⟨⟨Z260,Z3547,(R Z7024 u70 70),Z260⟩,⟨Z1105,Z4782,Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R Z5484 u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z6384,Z2628,Z2628⟩⟩,⟨⟨Z474,Z3735,Z7399,Z474⟩,⟨(R u87 Z1235 87),Z4927,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2066,Z5746,Z2066,Z2066⟩,⟨Z2827,(R Z6576 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4046,Z7555,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1492,Z5199,Z1492,Z1492⟩,⟨(R u43 Z2246 43),Z5846,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3092 124),Z6790,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,(R Z6940 u70 70),(R u65 Z126 65)⟩,⟨Z1002,(R Z4606 u120 120),(R Z7783 u94 94),Z1002⟩,⟨Z1755,Z5388,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6140,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z330,Z3591,Z7110,Z330⟩,⟨(R Z1143 u94 94),Z4807,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),Z3795,(R Z7425 u94 94),(R u43 Z519 43)⟩,⟨Z1293,Z4961,Z1293,Z1293⟩,⟨Z2097,Z5768,Z2097,Z2097⟩,⟨(R u64 Z2849 64),Z6646,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4108 u120 120),(R Z7599 u94 94),(R u78 Z804 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5254 u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),(R Z5956 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3141 109),(R Z6820 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z164,Z3420,(R Z6967 u70 70),Z164⟩,⟨Z1031,Z4672,Z7828,Z1031⟩,⟨(R u107 Z1815 107),Z5417,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z6248 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3633,Z7160,Z363⟩,⟨(R u87 Z1187 87),Z4858,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1995 u70 70),Z5688,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2734,Z6464,Z2734,Z2734⟩⟩,⟨⟨(R Z586 u16 16),Z3830,(R Z7457 u94 94),(R Z586 u16 16)⟩,⟨Z1383,Z5011,Z1383,Z1383⟩,⟨Z2202,Z5791,Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z6723 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4300 u120 120),(R Z7645 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1600 87),Z5283,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),Z6006,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3201,(R Z6845 u92 92),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3209 u94 94),(R Z6851 u94 94),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4332,(R Z7652 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z5297,Z1605,Z1605⟩,⟨(R u45 Z2334 45),Z6022,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z173,Z3439,(R (R Z6973 u70 70) u94 94),Z173⟩,⟨(R Z1039 u92 92),Z4690,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,Z5448,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6264 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3649,Z7215,(R Z375 u16 16)⟩,⟨(R u87 Z1192 87),Z4863,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,(R Z5698 u120 120),Z2018,Z2018⟩,⟨Z2755,Z6478,Z2755,Z2755⟩⟩,⟨⟨(R Z591 u16 16),Z3854,Z7468,(R Z591 u16 16)⟩,⟨Z1399,Z5019,Z1399,Z1399⟩,⟨(R u43 Z2210 43),Z5800,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2968 u26 26) u60 60),Z6733,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3267 64),Z6878,Z35⟩,⟨Z936,Z4514,Z7682,Z936⟩,⟨Z1627,(R Z5323 u120 120),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6066 u70 70) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R (R Z7004 u70 70) u94 94),(R u1 Z195 1)⟩,⟨Z1093,Z4732,Z1093,Z1093⟩,⟨Z1879,Z5468,Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z6352,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3684,(R (R Z7323 u16 16) u94 94),(R Z402 u70 70)⟩,⟨Z1220,(R Z4890 u120 120),Z1220,Z1220⟩,⟨Z2055,Z5730,Z2055,Z2055⟩,⟨Z2785,(R Z6542 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4010,(R Z7528 u92 92),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5046,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z5828 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z6773 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3322,(R (R Z6920 u16 16) u70 70),(R u65 Z71 65)⟩,⟨Z991,Z4570,(R Z7754 u92 92),Z991⟩,⟨Z1678,Z5373,Z1678,Z1678⟩,⟨(R u49 Z2491 49),Z6112,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3557,(R Z7056 u16 16),(R Z271 u14 14)⟩,⟨Z1110,Z4789,Z1110,Z1110⟩,⟨(R u109 Z1930 109),Z5493,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2652 u60 60),Z6396,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3760,Z7407,(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1253 u120 120),Z4941,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2076,Z5754,Z2076,Z2076⟩,⟨(R u87 Z2832 87),(R Z6586 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z749 u16 16),Z4076,(R Z7569 u94 94),(R Z749 u16 16)⟩,⟨(R Z1513 u94 94),Z5207,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z5855,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z6801,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3384,(R (R Z6950 u70 70) u94 94),Z141⟩,⟨Z1007,Z4630,(R Z7789 u94 94),Z1007⟩,⟨Z1774,Z5396,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3602,(R Z7137 u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),Z4838,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨(R u49 Z2700 49),Z6438,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3811,Z7432,(R u107 Z545 107)⟩,⟨(R u90 Z1353 90),Z4993,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5774,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2854 64),Z6676,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z811,Z4214,Z7606,Z811⟩,⟨Z1575,Z5263,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z5982,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3151 109),Z6825,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3216 64),Z6856,(R u65 Z20 65)⟩,⟨Z899,(R Z4354 u120 120),(R Z7656 u94 94),Z899⟩,⟨(R u87 Z1609 87),Z5306,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2357 109),(R Z6042 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z178,Z3464,(R Z6977 u70 70),Z178⟩,⟨Z1051,Z4702,Z1051,Z1051⟩,⟨Z1856,Z5453,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6302,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z384,Z3656,(R Z7258 u94 94),Z384⟩,⟨(R u87 Z1197 87),Z4868,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,(R Z5704 u120 120),Z2032,Z2032⟩,⟨Z2760,Z6486,Z2760,Z2760⟩⟩,⟨⟨(R Z612 u92 92),Z3874,Z7479,(R Z612 u92 92)⟩,⟨(R Z1409 u92 92),(R Z5025 u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2218 43),Z5806,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2973 124),(R Z6739 u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3274 64),(R Z6889 u70 70),(R u1 Z39 1)⟩,⟨Z960,Z4536,(R Z7701 u94 94),Z960⟩,⟨(R u64 Z1634 64),Z5353,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6074 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R Z7010 u70 70),(R u65 Z232 65)⟩,⟨Z1098,Z4746,Z1098,Z1098⟩,⟨Z1884,Z5475,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z6362 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3707,(R Z7339 u16 16),(R u1 Z414 1)⟩,⟨(R Z1224 u23 23),Z4896,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2059,Z5736,Z2059,Z2059⟩,⟨Z2793,(R Z6558 u92 92),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z698 78),Z4028,(R Z7534 u94 94),(R u78 Z698 78)⟩,⟨Z1470,(R Z5052 u120 120),Z1470,Z1470⟩,⟨(R u107 Z2238 107),(R Z5834 u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6781,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R Z6932 u70 70),(R u1 Z100 1)⟩,⟨Z995,Z4581,(R Z7771 u94 94),Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5378 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6122,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z302,Z3575,Z7078,Z302⟩,⟨Z1114,Z4794,Z1114,Z1114⟩,⟨Z1950,Z5498,Z1950,Z1950⟩,⟨(R u124 Z2663 124),(R Z6410 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3765,(R Z7414 u94 94),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(R Z4948 u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2082,Z5759,Z2082,Z2082⟩,⟨(R u64 Z2842 64),Z6604,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z756,Z4088,Z7576,Z756⟩,⟨(R Z1517 u94 94),(R Z5218 u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5862,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u45 Z3115 45),Z6806,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z156,Z3393,(R Z6960 u70 70),Z156⟩,⟨Z1018,Z4644,Z7797,Z1018⟩,⟨Z1781,(R Z5404 u120 120),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z6198 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z348,Z3609,(R Z7141 u94 94),Z348⟩,⟨(R u87 Z1180 87),Z4848,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1983,Z5667,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z6452,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3817,(R Z7448 u92 92),(R u107 Z554 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5001,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5779 u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2860 64),(R Z6713 u70 70),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4240 u120 120),Z7619,(R u78 Z817 78)⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z5990 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3169 64),Z6833,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3252,Z6863,(R u65 Z24 65)⟩,⟨(R Z907 u26 26),Z4474,Z7661,(R Z907 u26 26)⟩,⟨Z1614,Z5315,Z1614,Z1614⟩,⟨(R u109 Z2361 109),(R Z6050 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z186,Z3489,(R Z6984 u70 70),Z186⟩,⟨Z1067,(R Z4714 u120 120),Z1067,Z1067⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z6316 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z388,Z3671,(R Z7262 u94 94),Z388⟩,⟨Z1212,(R Z4872 u120 120),Z1212,Z1212⟩,⟨Z2047,Z5711,Z2047,Z2047⟩,⟨Z2777,Z6504,Z2777,Z2777⟩⟩,⟨⟨(R Z617 u92 92),Z3883,(R Z7502 u92 92),(R Z617 u92 92)⟩,⟨Z1418,Z5034,Z1418,Z1418⟩,⟨(R u43 Z2225 43),(R Z5813 u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2983 124),Z6744,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3284 64),(R Z6897 u70 70),(R u1 Z43 1)⟩,⟨(R u87 Z969 87),Z4552,(R (R Z7735 u92 92) u94 94),(R u87 Z969 87)⟩,⟨(R u64 Z1643 64),Z5362,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2476,(R Z6082 u70 70),Z2476,Z2476⟩⟩,⟨⟨(R Z244 u70 70),Z3525,(R Z7016 u70 70),(R Z244 u70 70)⟩,⟨Z1102,Z4773,Z1102,Z1102⟩,⟨Z1888,Z5480,Z1888,Z1888⟩,⟨(R u113 Z2616 113),Z6372,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3716,(R (R Z7365 u16 16) u94 94),Z455⟩,⟨(R u87 Z1230 87),Z4903,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2063,Z5742,Z2063,Z2063⟩,⟨(R Z2810 u23 23),(R Z6570 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4036 u120 120),Z7542,(R (R u78 Z720 78) u94 94)⟩,⟨Z1489,Z5196,Z1489,Z1489⟩,⟨Z2242,Z5842,Z2242,Z2242⟩,⟨(R u107 Z3042 107),Z6787,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R (R Z6937 u70 70) u94 94),(R u65 Z117 65)⟩,⟨Z999,Z4586,(R Z7778 u94 94),Z999⟩,⟨Z1742,Z5384,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6132 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3585,Z7101,(R Z323 u23 23)⟩,⟨Z1128,Z4801,Z1128,Z1128⟩,⟨Z1959,(R Z5504 u120 120),Z1959,Z1959⟩,⟨Z2670,Z6418,Z2670,Z2670⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3774,Z7419,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1283 90),Z4956,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2090,(R Z5764 u120 120),Z2090,Z2090⟩,⟨Z2846,Z6630,Z2846,Z2846⟩⟩,⟨⟨Z774,(R Z4105 u120 120),(R Z7593 u92 92),Z774⟩,⟨Z1534,Z5248,Z1534,Z1534⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5871 u120 120),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3134 109),Z6811,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z161,Z3412,(R Z6964 u70 70),Z161⟩,⟨Z1025,(R Z4660 u120 120),Z7818,Z1025⟩,⟨(R u43 Z1792 43),Z5411,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),(R Z6240 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3616,Z7147,Z357⟩,⟨(R u87 Z1184 87),Z4854,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1992 u70 70),(R Z5676 u120 120),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2725 113),(R Z6458 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3825,(R Z7454 u94 94),Z559⟩,⟨Z1362,Z5007,Z1362,Z1362⟩,⟨Z2177,(R Z5785 u120 120),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z6719 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z822,Z4272,Z7637,Z822⟩,⟨Z1591,Z5276,Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R Z5996 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,(R Z6842 u92 92),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),Z6871,(R u65 Z29 65)⟩,⟨(R u90 Z924 90),(R Z4500 u120 120),Z7674,(R u90 Z924 90)⟩,⟨(R u87 Z1618 87),Z5319,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6058 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z190,Z3496,(R (R Z6997 u70 70) u92 92),Z190⟩,⟨(R u87 Z1072 87),(R Z4719 u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1874,Z5464,Z1874,Z1874⟩,⟨Z2575,Z6332,Z2575,Z2575⟩⟩,⟨⟨Z398,Z3679,(R Z7303 u16 16),Z398⟩,⟨Z1216,Z4884,Z1216,Z1216⟩,⟨Z2051,Z5716,Z2051,Z2051⟩,⟨(R Z2781 u120 120),Z6522,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z3892,(R (R Z7522 u92 92) u94 94),(R u45 Z634 45)⟩,⟨(R Z1434 u26 26),Z5040,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2229 107),Z5823,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6758,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R (R Z6908 u70 70) u94 94),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4562,(R (R Z7739 u92 92) u94 94),(R u87 Z981 87)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5366,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R Z6092 u70 70),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z263,Z3550,(R Z7027 u70 70),Z263⟩,⟨Z1106,Z4783,Z1106,Z1106⟩,⟨Z1913,Z5486,Z1913,Z1913⟩,⟨Z2647,Z6386,Z2647,Z2647⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3741,(R Z7401 u92 92),(R (R Z480 u14 14) u26 26)⟩,⟨Z1238,Z4928,Z1238,Z1238⟩,⟨Z2067,(R Z5748 u120 120),Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R Z6578 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z724,Z4048,Z7557,Z724⟩,⟨Z1503,Z5201,Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z5848 u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6794,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R Z6941 u70 70),(R u65 Z127 65)⟩,⟨Z1003,(R Z4608 u120 120),(R Z7784 u94 94),Z1003⟩,⟨Z1756,Z5389,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3596,Z7112,Z331⟩,⟨(R (R Z1145 u70 70) u94 94),Z4808,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1964,Z5654,Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3797,Z7427,(R u43 Z522 43)⟩,⟨Z1306,(R Z4962 u120 120),Z1306,Z1306⟩,⟨(R Z2098 u120 120),Z5769,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2850,Z6658,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z805 78),Z4114,(R Z7600 u94 94),(R u78 Z805 78)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5256,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),Z5972,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),Z6821,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z165,Z3432,(R Z6968 u70 70),Z165⟩,⟨Z1034,Z4676,Z7835,Z1034⟩,⟨(R u107 Z1818 107),Z5443,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z365,Z3635,(R (R Z7179 u16 16) u94 94),Z365⟩,⟨(R u87 Z1188 87),Z4859,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R Z5689 u120 120),Z1996,Z1996⟩,⟨Z2748,Z6466,Z2748,Z2748⟩⟩,⟨⟨(R Z587 u16 16),Z3842,(R Z7458 u94 94),(R Z587 u16 16)⟩,⟨Z1385,Z5012,Z1385,Z1385⟩,⟨Z2203,(R Z5792 u120 120),Z2203,Z2203⟩,⟨Z2942,(R Z6724 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4308,(R Z7646 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5290,Z1601,Z1601⟩,⟨(R u109 Z2328 109),Z6008,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),(R Z6846 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
