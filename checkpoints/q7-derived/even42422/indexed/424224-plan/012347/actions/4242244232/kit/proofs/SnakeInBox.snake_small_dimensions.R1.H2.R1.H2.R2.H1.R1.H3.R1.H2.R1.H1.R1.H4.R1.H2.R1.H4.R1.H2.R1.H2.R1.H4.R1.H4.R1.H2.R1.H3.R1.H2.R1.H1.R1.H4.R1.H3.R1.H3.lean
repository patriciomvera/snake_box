import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26650 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 21915295760) (lf 3589) (lf 3589)) (node (lf 60649127) (lf 8950869717981208) (lf 60649127) (lf 60649127)) (node (lf 15187877449) (lf 17069842143296) (lf 15187877449) (lf 15187877449)) (lf 31255155)) (node (node (lf 22722974341) (lf 30115938348) (lf 22722974341) (lf 22722974341)) (node (lf 62738063) (lf 28483561500) (lf 62738063) (lf 62738063)) (node (lf 102039) (lf 15348102357004) (lf 102039) (lf 102039)) (lf 128749)) (node (node (lf 10876100105) (lf 17483252431956) (lf 10876100105) (lf 10876100105)) (node (lf 16255308313) (lf 22577961000) (lf 16255308313) (lf 16255308313)) (node (lf 114335) (lf 11291505739788) (lf 114335) (lf 114335)) (lf 218399)) (node (node (lf 14864921996436) (lf 14175568960528) (lf 14864921996436) (lf 14864921996436)) (node (lf 5912387942937561096) (lf 24444433462) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16267907625) (lf 15970863194168) (lf 16267907625) (lf 16267907625)) (lf 214357))) (node (node (node (lf 99979) (lf 26212360216) (lf 99979) (lf 99979)) (node (lf 31319216807) (lf 13765120637980) (lf 31319216807) (lf 31319216807)) (node (lf 28105874121) (lf 17488066179136) (lf 28105874121) (lf 28105874121)) (lf 65399509)) (node (node (lf 40704651) (lf 17066900647990) (lf 40704651) (lf 40704651)) (node (lf 10700453749739536) (lf 15414394378270) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 56994457) (lf 29980442686) (lf 56994457) (lf 56994457)) (lf 33350241)) (node (node (lf 28097979017) (lf 10464717189136) (lf 28097979017) (lf 28097979017)) (node (lf 17062196791) (lf 14591107049512) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 6908250365648908) (lf 118501) (lf 118501)) (lf 216365)) (node (node (lf 19528687036428) (lf 17062862796824) (lf 19528687036428) (lf 19528687036428)) (node (lf 28089931) (lf 14043230279734) (lf 28089931) (lf 28089931)) (lf 29153899) (lf 220075))) (node (node (node (lf 43326085) (lf 27431573532) (lf 43326085) (lf 43326085)) (node (lf 61691531) (lf 33317476380) (lf 61691531) (lf 61691531)) (node (lf 109267) (lf 17482160595020) (lf 109267) (lf 109267)) (lf 66974455)) (node (node (lf 6047406597) (lf 27431573568) (lf 6047406597) (lf 6047406597)) (node (lf 91813) (lf 17063668118558) (lf 91813) (lf 91813)) (node (lf 114397) (lf 15972895346736) (lf 114397) (lf 114397)) (lf 208131)) (node (node (lf 9716662896174084) (lf 11564216242192) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 102083) (lf 30089966636) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 8177087867297812) (lf 27576869) (lf 27576869)) (lf 197951)) (node (node (lf 30241275545) (lf 20416321560) (lf 30241275545) (lf 30241275545)) (node (lf 5984586550283110412) (lf 26862452794) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 15195231821) (lf 205711))) (node (node (node (lf 9804452359) (lf 14044987168798) (lf 9804452359) (lf 9804452359)) (node (lf 46487183) (lf 27400372252) (lf 46487183) (lf 46487183)) (node (lf 61017) (lf 17072526516320) (lf 61017) (lf 61017)) (lf 17144231350488)) (node (node (lf 21378702983) (lf 34134096960) (lf 21378702983) (lf 21378702983)) (node (lf 5588619561984085014) (lf 8739901728136222) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 24422989) (lf 7330049980126216) (lf 24422989) (lf 24422989)) (lf 205077)) (node (node (lf 41759383) (lf 17061789070352) (lf 41759383) (lf 41759383)) (node (lf 101959) (lf 27409815596) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 8315628480913444) (lf 27577895) (lf 27577895)) (lf 216393)) (node (node (lf 10276865685341188) (lf 17475181245464) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 6020685853485732934) (lf 17072526508090) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288293583) (lf 201607)))) (node (node (node (node (lf 5639) (lf 17480957361168) (lf 5639) (lf 5639)) (node (lf 7661178405) (lf 7895888303269912) (lf 7661178405) (lf 7661178405)) (node (lf 15187877393) (lf 27678252096) (lf 15187877393) (lf 15187877393)) (lf 8813030826419378)) (node (node (lf 27022140041) (lf 33337176108) (lf 27022140041) (lf 27022140041)) (node (lf 16380783053966) (lf 17072526508060) (lf 16380783053966) (lf 16380783053966)) (node (lf 25473621) (lf 29972569102) (lf 25473621) (lf 25473621)) (lf 130687)) (node (node (lf 9575653213215756) (lf 17072537792608) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 16525325875) (lf 7893828866436136) (lf 16525325875) (lf 16525325875)) (node (lf 30255981217) (lf 5992632050796556) (lf 30255981217) (lf 30255981217)) (lf 202021)) (node (node (lf 8141339) (lf 14587885824016) (lf 8141339) (lf 8141339)) (node (lf 28104297097) (lf 17479207777334) (lf 28104297097) (lf 28104297097)) (lf 31333388969) (lf 213335))) (node (node (node (lf 68101) (lf 17480959458328) (lf 68101) (lf 68101)) (node (lf 12117354301576) (lf 17063668104220) (lf 12117354301576) (lf 12117354301576)) (node (lf 28105872017) (lf 8952250549977160) (lf 28105872017) (lf 28105872017)) (lf 65399509)) (node (node (lf 53288587) (lf 51150906) (lf 53288587) (lf 53288587)) (node (lf 46486161) (lf 12528166399006) (lf 46486161) (lf 46486161)) (node (lf 65385161) (lf 15346766466084) (lf 65385161) (lf 65385161)) (lf 31777345)) (node (node (lf 7330465535302796) (lf 19338901520) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 50163359) (lf 17065010323496) (lf 50163359) (lf 50163359)) (node (lf 117411) (lf 12250872046604) (lf 117411) (lf 117411)) (lf 197939)) (node (node (lf 10069198377858062) (lf 7892177451498520) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 53843595) (lf 8739904949361718) (lf 53843595) (lf 53843595)) (lf 28087851) (lf 204131))) (node (node (node (lf 3936775) (lf 29378076) (lf 3936775) (lf 3936775)) (node (lf 14642600491) (lf 14180660309020) (lf 14642600491) (lf 14642600491)) (node (lf 109141) (lf 8951426721556558) (lf 109141) (lf 109141)) (lf 64874167)) (node (node (lf 27552717445) (lf 28505319488) (lf 27552717445) (lf 27552717445)) (node (lf 125605) (lf 14177439088670) (lf 125605) (lf 125605)) (node (lf 128735) (lf 16797532743742) (lf 128735) (lf 128735)) (lf 216327)) (node (node (lf 28628560517) (lf 19344152592) (lf 28628560517) (lf 28628560517)) (node (lf 5840188786643076100) (lf 26862452780) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 12117486886954) (lf 30722597) (lf 30722597)) (lf 215361)) (node (node (lf 30107057304) (lf 20430477336) (lf 30107057304) (lf 30107057304)) (node (lf 28105345677) (lf 30089969722) (lf 28105345677) (lf 28105345677)) (lf 14656248365) (lf 216433))) (node (node (node (lf 5509489161) (lf 26213933086) (lf 5509489161) (lf 5509489161)) (node (lf 62743207) (lf 29392924) (lf 62743207) (lf 62743207)) (node (lf 36375) (lf 29972566024) (lf 36375) (lf 36375)) (lf 33484820696)) (node (node (lf 27824824975) (lf 17481641819208) (lf 27824824975) (lf 27824824975)) (node (lf 16930540709030) (lf 8951420279105566) (lf 16930540709030) (lf 16930540709030)) (node (lf 59095757) (lf 8174887233413128) (lf 59095757) (lf 59095757)) (lf 214297)) (node (node (lf 41758343) (lf 14175560040464) (lf 41758343) (lf 41758343)) (node (lf 27041351) (lf 17070110579756) (lf 27041351) (lf 27041351)) (node (lf 62771943) (lf 8316590553594916) (lf 62771943) (lf 62771943)) (lf 212301)) (node (node (lf 44386949) (lf 14588952215576) (lf 44386949) (lf 44386949)) (node (lf 32132404879) (lf 17488066179130) (lf 32132404879) (lf 32132404879)) (lf 66969319) (lf 213375)))) (node (node (node (node (lf 69253) (lf 21917368344) (lf 69253) (lf 69253)) (node (lf 6587435529) (lf 15413593292824) (lf 6587435529) (lf 6587435529)) (node (lf 15192072781) (lf 28483561536) (lf 15192072781) (lf 15192072781)) (lf 25579782202468)) (node (node (lf 7048439728771718) (lf 24470388790) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15179471401) (lf 17488066179100) (lf 15179471401) (lf 15179471401)) (node (lf 25473609) (lf 29967806478) (lf 25473609) (lf 25473609)) (lf 17557085609182)) (node (node (lf 21647138445) (lf 33317511203) (lf 21647138445) (lf 21647138445)) (node (lf 97855) (lf 22565385256) (lf 97855) (lf 97855)) (node (lf 15491736379552) (lf 8314800625960972) (lf 15491736379552) (lf 15491736379552)) (lf 200999)) (node (node (lf 41760403) (lf 8741136799678480) (lf 41760403) (lf 41760403)) (node (lf 7614145052117128) (lf 14592978747446) (lf 7614145052117128) (lf 7614145052117128)) (lf 33481396905) (lf 210267))) (node (node (node (lf 9705989) (lf 51140636) (lf 9705989) (lf 9705989)) (node (lf 15966585309320) (lf 15415736553500) (lf 15966585309320) (lf 15966585309320)) (node (lf 30253882001) (lf 7895895282591820) (lf 30253882001) (lf 30253882001)) (lf 64342741)) (node (node (lf 72205) (lf 29394490) (lf 72205) (lf 72205)) (node (lf 15450533427) (lf 7893827524258846) (lf 15450533427) (lf 15450533427)) (node (lf 47691) (lf 15349987703844) (lf 47691) (lf 47691)) (lf 199555)) (node (node (lf 4938833749578622995) (lf 13763241588752) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 34141465758) (lf 15417615608876) (lf 34141465758) (lf 34141465758)) (node (lf 124651) (lf 16236615331852) (lf 124651) (lf 124651)) (lf 210231)) (node (node (lf 25677872795) (lf 11565284741144) (lf 25677872795) (lf 25677872795)) (node (lf 105037) (lf 8740317266225206) (lf 105037) (lf 105037)) (lf 62248651) (lf 201065))) (node (node (node (lf 18632199) (lf 33328787484) (lf 18632199) (lf 18632199)) (node (lf 6588484109) (lf 17479207775260) (lf 6588484109) (lf 6588484109)) (node (lf 6128983214411523092) (lf 17482429030478) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 127609)) (node (node (lf 27417449604) (lf 30115938368) (lf 27417449604) (lf 27417449604)) (node (lf 8470687283) (lf 17063668121630) (lf 8470687283) (lf 8470687283)) (node (lf 128715) (lf 16799286225004) (lf 128715) (lf 128715)) (lf 211217)) (node (node (lf 77335) (lf 17474107496464) (lf 77335) (lf 77335)) (node (lf 30788651653) (lf 30089969708) (lf 30788651653) (lf 30788651653)) (node (lf 61196997) (lf 15970877886544) (lf 61196997) (lf 61196997)) (lf 198981)) (node (node (lf 20003) (lf 7893826718952472) (lf 20003) (lf 20003)) (node (lf 8318658068976836) (lf 26872942650) (lf 8318658068976836) (lf 8318658068976836)) (lf 62245581) (lf 205173))) (node (node (node (lf 4757210232804084740) (lf 17480961031198) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 50157223) (lf 17069305270300) (lf 50157223) (lf 50157223)) (node (lf 111303) (lf 15349980363784) (lf 111303) (lf 111303)) (lf 33355323)) (node (node (lf 41754247) (lf 27700027470) (lf 41754247) (lf 41754247)) (node (lf 8739122729) (lf 17063668146206) (lf 8739122729) (lf 8739122729)) (node (lf 113357) (lf 15961199505416) (lf 113357) (lf 113357)) (lf 212253)) (node (node (lf 78361) (lf 17061789073424) (lf 78361) (lf 78361)) (node (lf 54365831) (lf 17070915889196) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 6697148158074922) (lf 62770887) (lf 62770887)) (lf 210255)) (node (node (lf 10347921624810502) (lf 17475181248536) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8389164252630158) (lf 15420031537216) (lf 8389164252630158) (lf 8389164252630158)) (lf 29679213) (lf 221567)))) (node (node (node (node (lf 99973) (lf 14594741413912) (lf 99973) (lf 99973)) (node (lf 7663276553) (lf 17475181273112) (lf 7663276553) (lf 7663276553)) (node (lf 13040390673) (lf 17072526508096) (lf 13040390673) (lf 13040390673)) (lf 65399539)) (node (node (lf 11278859) (lf 24457014307) (lf 11278859) (lf 11278859)) (node (lf 8737018385) (lf 11566107873310) (lf 8737018385) (lf 8737018385)) (node (lf 31765017) (lf 29974151206) (lf 31765017) (lf 31765017)) (lf 8989227831901374)) (node (node (lf 23798817421) (lf 34134097008) (lf 23798817421) (lf 23798817421)) (node (lf 8740695583) (lf 15415736565800) (lf 8740695583) (lf 8740695583)) (node (lf 58983) (lf 6696731814679564) (lf 58983) (lf 58983)) (lf 199979)) (node (node (lf 9998687764228108) (lf 8953892301238288) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8177645701662856) (lf 17479207780406) (lf 8177645701662856) (lf 8177645701662856)) (lf 8741766846058664) (lf 207763))) (node (node (node (lf 39129733) (lf 42762268) (lf 39129733) (lf 39129733)) (node (lf 10488934528992266) (lf 15226908) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 15421268398224) (lf 15420572614732) (lf 15421268398224) (lf 15421268398224)) (lf 33353319)) (node (node (lf 3896777221) (lf 34142485562) (lf 3896777221) (lf 3896777221)) (node (lf 10774259677545490) (lf 21223207966) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 42523) (lf 15348110221354) (lf 42523) (lf 42523)) (lf 203659)) (node (node (lf 11416119827) (lf 10877021469712) (lf 11416119827) (lf 11416119827)) (node (lf 17068593) (lf 16806956) (lf 17068593) (lf 17068593)) (node (lf 100003) (lf 8598062311177228) (lf 100003) (lf 100003)) (lf 205113)) (node (node (lf 7824008820896910) (lf 11565302566936) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 5984586550283113540) (lf 8952248134058038) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 62772907) (lf 200045))) (node (node (node (lf 6977933276680327) (lf 21223196190) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10562739784406028) (lf 29389852) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 8600134121530516) (lf 8952252160589908) (lf 8600134121530516) (lf 8600134121530516)) (lf 31779385)) (node (node (lf 10611335695) (lf 51175488) (lf 10611335695) (lf 10611335695)) (node (lf 15988453943) (lf 8950595645378590) (lf 15988453943) (lf 15988453943)) (node (lf 113245) (lf 7328538151626760) (lf 113245) (lf 113245)) (lf 220433)) (node (node (lf 14430743) (lf 8949356815739920) (lf 14430743) (lf 14430743)) (node (lf 7473132551373956) (lf 15420031537196) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 6696735035905060) (lf 62245541) (lf 62245541)) (lf 209221)) (node (node (lf 85667) (lf 20417901592) (lf 85667) (lf 85667)) (node (lf 8318658068973708) (lf 28483561530) (lf 8318658068973708) (lf 8318658068973708)) (lf 15195754063) (lf 205175))) (node (node (node (lf 22722974343) (lf 51150892) (lf 22722974343) (lf 22722974343)) (node (lf 62750379) (lf 17482160576540) (lf 62750379) (lf 62750379)) (node (lf 126675) (lf 15343538936844) (lf 126675) (lf 126675)) (lf 128755)) (node (node (lf 74257) (lf 28496945236) (lf 74257) (lf 74257)) (node (lf 16255315481) (lf 22563805224) (lf 16255315481) (lf 16255315481)) (node (lf 48671) (lf 8317823746088968) (lf 48671) (lf 48671)) (lf 210207)) (node (node (lf 9857679021583380) (lf 8950593766330384) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 10890807817) (lf 17484844941356) (lf 10890807817) (lf 10890807817)) (node (lf 15194180169) (lf 13080339181616) (lf 15194180169) (lf 15194180169)) (lf 221519)) (node (node (lf 48059047) (lf 8950594840072216) (lf 48059047) (lf 48059047)) (node (lf 13040393805) (lf 14183613110336) (lf 13040393805) (lf 13040393805)) (lf 29679185) (lf 26210238480))))) (node (node (node (node (node (lf 9733) (lf 26210263056) (lf 9733) (lf 9733)) (node (lf 8104935117636742) (lf 14176642702360) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10892382737) (lf 17482160576576) (lf 10892382737) (lf 10892382737)) (lf 30729779)) (node (node (lf 27022135941) (lf 42786860) (lf 27022135941) (lf 27022135941)) (node (lf 62750351) (lf 17070915889180) (lf 62750351) (lf 62750351)) (node (lf 126615) (lf 18812268556) (lf 126615) (lf 126615)) (lf 125677)) (node (node (lf 10876099081) (lf 30107557984) (lf 10876099081) (lf 10876099081)) (node (lf 10985779033828392) (lf 17065010288680) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 115297) (lf 11703822603276) (lf 115297) (lf 115297)) (lf 220447)) (node (node (lf 14863981684872) (lf 8739899849088016) (lf 14863981684872) (lf 14863981684872)) (node (lf 5912387943877872648) (lf 15417615610934) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489413298765219880) (lf 8177094309748804) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 217429))) (node (node (node (lf 83603) (lf 17064347627544) (lf 83603) (lf 83603)) (node (lf 31319216805) (lf 14589757504540) (lf 31319216805) (lf 31319216805)) (node (lf 30253883085) (lf 14595402016840) (lf 30253883085) (lf 30253883085)) (lf 127733)) (node (node (lf 44898955) (lf 17068650459190) (lf 44898955) (lf 44898955)) (node (lf 10703754299201576) (lf 21235783710) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 59093705) (lf 27959273040) (lf 59093705) (lf 59093705)) (lf 33350209)) (node (node (lf 28097987217) (lf 8736188997316624) (lf 28097987217) (lf 28097987217)) (node (lf 17062196767) (lf 15415740776488) (lf 17062196767) (lf 17062196767)) (node (lf 120549) (lf 8174887770284044) (lf 120549) (lf 120549)) (lf 220461)) (node (node (lf 81439) (lf 17475181230104) (lf 81439) (lf 81439)) (node (lf 20747787) (lf 8739767510407222) (lf 20747787) (lf 20747787)) (lf 28628523) (lf 221537))) (node (node (node (lf 51714693) (lf 27691621404) (lf 51714693) (lf 51714693)) (node (lf 31451858058) (lf 34124355612) (lf 31451858058) (lf 31451858058)) (node (lf 108227) (lf 8953900354302028) (lf 108227) (lf 108227)) (lf 65400551)) (node (node (lf 10346576397) (lf 27691621440) (lf 10346576397) (lf 10346576397)) (node (lf 91797) (lf 17475986551838) (lf 91797) (lf 91797)) (node (lf 113355) (lf 29980392504) (lf 113355) (lf 113355)) (lf 209815)) (node (node (lf 40184467) (lf 11564228825104) (lf 40184467) (lf 40184467)) (node (lf 104131) (lf 29389868) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 11704364717092) (lf 30726757) (lf 30726757)) (lf 209815)) (node (node (lf 30241275537) (lf 20417894424) (lf 30241275537) (lf 30241275537)) (node (lf 31864494795) (lf 27400372282) (lf 31864494795) (lf 31864494795)) (lf 15195231789) (lf 209263))) (node (node (node (lf 3359904261) (lf 14594742986782) (lf 3359904261) (lf 3359904261)) (node (lf 62743211) (lf 27669331996) (lf 62743211) (lf 62743211)) (node (lf 45591) (lf 17484844949600) (lf 45591) (lf 45591)) (lf 33484826856)) (node (node (lf 38084231) (lf 34124367424) (lf 38084231) (lf 38084231)) (node (lf 25683650215) (lf 7895889108576286) (lf 25683650215) (lf 25683650215)) (node (lf 24422941) (lf 12112896221192) (lf 24422941) (lf 24422941)) (lf 206101)) (node (node (lf 40185479) (lf 17474107503632) (lf 40185479) (lf 40185479)) (node (lf 20746823) (lf 17069842143276) (lf 20746823) (lf 20746823)) (node (lf 29150791) (lf 15964957601828) (lf 29150791) (lf 29150791)) (lf 221513)) (node (node (lf 10280714513697314) (lf 13764315349016) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 6020121941324106766) (lf 17484844941370) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66969323) (lf 213919)))) (node (node (node (node (lf 9735) (lf 13421544225816) (lf 9735) (lf 9735)) (node (lf 7663276583) (lf 14588959565848) (lf 7663276583) (lf 7663276583)) (node (lf 13040392777) (lf 17070110579776) (lf 13040392777) (lf 13040392777)) (lf 125557)) (node (node (lf 27022144137) (lf 34134096940) (lf 27022144137) (lf 27022144137)) (node (lf 90673) (lf 17484844941340) (lf 90673) (lf 90673)) (node (lf 23374409) (lf 15346492262414) (lf 23374409) (lf 23374409)) (lf 33349183)) (node (node (lf 9575653213215752) (lf 17072546181216) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16524273195) (lf 12529522732072) (lf 16524273195) (lf 16524273195)) (node (lf 15491736383696) (lf 6203738284902412) (lf 15491736383696) (lf 15491736383696)) (lf 204069)) (node (node (lf 15481371) (lf 8740312165951504) (lf 15481371) (lf 15481371)) (node (lf 31325522569) (lf 13768341880886) (lf 31325522569) (lf 31325522569)) (lf 33481411273) (lf 214359))) (node (node (node (lf 9703941) (lf 21918923804) (lf 9703941) (lf 9703941)) (node (lf 15966585310372) (lf 17475986537500) (lf 15966585310372) (lf 15966585310372)) (node (lf 30253883025) (lf 17069305290824) (lf 30253883025) (lf 30253883025)) (lf 64342741)) (node (node (lf 44906123) (lf 28505319482) (lf 44906123) (lf 44906123)) (node (lf 46485648) (lf 12528167971870) (lf 46485648) (lf 46485648)) (node (lf 56988313) (lf 15347303339044) (lf 56988313) (lf 56988313)) (lf 31769153)) (node (node (lf 7330465535301768) (lf 12526286288912) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 66944695) (lf 17477328756776) (lf 66944695) (lf 66944695)) (node (lf 120551) (lf 6697281570497548) (lf 120551) (lf 120551)) (lf 199987)) (node (node (lf 10069198377856014) (lf 10878107794456) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 61710027) (lf 8951011183467574) (lf 61710027) (lf 61710027)) (lf 6525512327493358634) (lf 207203))) (node (node (node (lf 10228231) (lf 42786844) (lf 10228231) (lf 10228231)) (node (lf 6051088909) (lf 15417615608860) (lf 6051088909) (lf 6051088909)) (node (lf 15725791765) (lf 15420841050190) (lf 15725791765) (lf 15725791765)) (lf 66973415)) (node (node (lf 19364385924) (lf 30089969699) (lf 19364385924) (lf 19364385924)) (node (lf 125589) (lf 14589757521950) (lf 125589) (lf 125589)) (node (lf 108235) (lf 16797534316612) (lf 108235) (lf 108235)) (lf 206089)) (node (node (lf 55915157) (lf 15412515330064) (lf 55915157) (lf 55915157)) (node (lf 5840189336935760900) (lf 27400372268) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 26511909) (lf 14317583900722) (lf 26511909) (lf 26511909)) (lf 217409)) (node (node (lf 30107057296) (lf 17062862805016) (lf 30107057296) (lf 30107057296)) (node (lf 31864494733) (lf 29392954) (lf 31864494733) (lf 31864494733)) (lf 12814822679300172) (lf 218023))) (node (node (node (lf 9804456457) (lf 17064349200414) (lf 9804456457) (lf 9804456457)) (node (lf 50160271) (lf 33317486620) (lf 50160271) (lf 50160271)) (node (lf 6165082517612825622) (lf 15346490689544) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33484296408)) (node (node (lf 54338191) (lf 14595952257100) (lf 54338191) (lf 54338191)) (node (lf 16930540709014) (lf 15414398599198) (lf 16930540709014) (lf 16930540709014)) (node (lf 115421) (lf 8385993467518984) (lf 115421) (lf 115421)) (lf 217369)) (node (node (lf 48053911) (lf 14587878473744) (lf 48053911) (lf 48053911)) (node (lf 20745735) (lf 17482429013036) (lf 20745735) (lf 20745735)) (node (lf 64869095) (lf 8600951750447140) (lf 64869095) (lf 64869095)) (lf 215373)) (node (node (lf 60117669) (lf 15413589082136) (lf 60117669) (lf 60117669)) (node (lf 8389164252632262) (lf 14045636759616) (lf 8389164252632262) (lf 8389164252632262)) (lf 66969295) (lf 215423)))) (node (node (node (node (lf 71301) (lf 26212335640) (lf 71301) (lf 71301)) (node (lf 14105727525) (lf 8741137873420312) (lf 14105727525) (lf 14105727525)) (node (lf 13040392721) (lf 17070915889216) (lf 13040392721) (lf 13040392721)) (lf 13096848487663700)) (node (node (lf 7048439728771716) (lf 26220199990) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8737020433) (lf 11566090047518) (lf 8737020433) (lf 8737020433)) (node (lf 25473561) (lf 15349981936654) (lf 25473561) (lf 25473561)) (lf 17557085600958)) (node (node (lf 21647138441) (lf 33328787568) (lf 21647138441) (lf 21647138441)) (node (lf 8740697655) (lf 17477328729128) (lf 8740697655) (lf 8740697655)) (node (lf 52837) (lf 6907563170876428) (lf 52837) (lf 52837)) (lf 202023)) (node (node (lf 41760395) (lf 8952243033784336) (lf 41760395) (lf 41760395)) (node (lf 8177095005538440) (lf 15417615614006) (lf 8177095005538440) (lf 8177095005538440)) (lf 17073763371208) (lf 212315))) (node (node (node (lf 9710085) (lf 24470383644) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 22577958940) (lf 87595) (lf 87595)) (node (lf 30253879953) (lf 14595938887756) (lf 30253879953) (lf 30253879953)) (lf 126583)) (node (node (lf 3896777227) (lf 51175482) (lf 3896777227) (lf 3896777227)) (node (lf 10770410849977362) (lf 12528180554782) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 63069) (lf 15972892200996) (lf 63069) (lf 63069)) (lf 199939)) (node (node (lf 7400970914441363) (lf 19356727312) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8740696625) (lf 24457014316) (lf 8740696625) (lf 8740696625)) (node (lf 120515) (lf 16786373242892) (lf 120515) (lf 120515)) (lf 214327)) (node (node (lf 25677872791) (lf 6415121007530008) (lf 25677872791) (lf 25677872791)) (node (lf 10891859525) (lf 8951423500331062) (lf 10891859525) (lf 10891859525)) (lf 62248619) (lf 209257))) (node (node (node (lf 4722237929827078151) (lf 33337176092) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 14642600485) (lf 16806940) (lf 14642600485) (lf 14642600485)) (node (lf 32939281045) (lf 8953900622737486) (lf 32939281045) (lf 32939281045)) (lf 31780469)) (node (node (lf 27418237572) (lf 29392931) (lf 27418237572) (lf 27418237572)) (node (lf 7664854567) (lf 17475986554910) (lf 7664854567) (lf 7664854567)) (node (lf 104091) (lf 6202088480577544) (lf 104091) (lf 104091)) (lf 213265)) (node (node (lf 6565395) (lf 12526288923664) (lf 6565395) (lf 6565395)) (node (lf 30791801541) (lf 29392940) (lf 30791801541) (lf 30791801541)) (node (lf 61196965) (lf 16795511613520) (lf 61196965) (lf 61196965)) (lf 200005)) (node (node (lf 22051) (lf 12527375248408) (lf 22051) (lf 22051)) (node (lf 7754883078391948) (lf 17481623703610) (lf 7754883078391948) (lf 7754883078391948)) (lf 31871060172) (lf 207221))) (node (node (node (lf 20573393543) (lf 16799779) (lf 20573393543) (lf 20573393543)) (node (lf 44912271) (lf 17481623703580) (lf 44912271) (lf 44912271)) (node (lf 126681) (lf 14527762571272) (lf 126681) (lf 126681)) (lf 32302651)) (node (node (lf 27824823943) (lf 17070130262094) (lf 27824823943) (lf 27824823943)) (node (lf 8739122713) (lf 17475986579486) (lf 8739122713) (lf 8739122713)) (node (lf 49759) (lf 7331424369671176) (lf 49759) (lf 49759)) (lf 215325)) (node (node (lf 7656975881) (lf 17474107506704) (lf 7656975881) (lf 7656975881)) (node (lf 102985) (lf 17483234322476) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 8315629286219818) (lf 64868007) (lf 64868007)) (lf 213327)) (node (node (lf 10351222039006754) (lf 7472851201331224) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 8389164117101710) (lf 26872942656) (lf 8389164117101710) (lf 8389164117101710)) (lf 15195757105) (lf 13420736819216)))) (node (node (node (node (lf 75399) (lf 15415080173592) (lf 75399) (lf 75399)) (node (lf 14107828777) (lf 8953893374980120) (lf 14107828777) (lf 14107828777)) (node (lf 15187874321) (lf 17484844941376) (lf 15187874321) (lf 15187874321)) (lf 65399539)) (node (node (lf 11279883) (lf 24470413366) (lf 11279883) (lf 11279883)) (node (lf 15183667753) (lf 8737290388000798) (lf 15183667753) (lf 15183667753)) (node (lf 59093717) (lf 29975199786) (lf 59093717) (lf 59093717)) (lf 33354353)) (node (node (lf 28093784717) (lf 34142485616) (lf 28093784717) (lf 28093784717)) (node (lf 17062723127) (lf 22577971240) (lf 17062723127) (lf 17062723127)) (node (lf 58987) (lf 8315212942824460) (lf 58987) (lf 58987)) (lf 203051)) (node (node (lf 19528687039508) (lf 20417886232) (lf 19528687039508) (lf 19528687039508)) (node (lf 104011) (lf 13768352370742) (lf 104011) (lf 104011)) (lf 17073763356840) (lf 211297))) (node (node (node (lf 43324037) (lf 17596444) (lf 43324037) (lf 43324037)) (node (lf 10492234943190562) (lf 16799772) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 15421267873936) (lf 8741144852742220) (lf 15421267873936) (lf 15421267873936)) (lf 33353271)) (node (node (lf 6047408653) (lf 26886312000) (lf 6047408653) (lf 6047408653)) (node (lf 48064147) (lf 13765120652318) (lf 48064147) (lf 48064147)) (node (lf 63051) (lf 29975146538) (lf 63051) (lf 63051)) (lf 205711)) (node (node (lf 11416121877) (lf 10877034052624) (lf 11416121877) (lf 11416121877)) (node (lf 21998972989488) (lf 26862449708) (lf 21998972989488) (lf 21998972989488)) (node (lf 8530729332999330) (lf 8600948529221644) (lf 8530729332999330) (lf 8530729332999330)) (lf 208185)) (node (node (lf 7824008820894862) (lf 8737289582694424) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5984022775292528652) (lf 17066889371702) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 61707947) (lf 203117))) (node (node (node (lf 70153) (lf 21918941214) (lf 70153) (lf 70153)) (node (lf 10562739784402956) (lf 33317483548) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 8599858840176788) (lf 17070915903572) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271069753)) (node (node (lf 9505144613639174) (lf 33328787520) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 15986880039) (lf 14040009054238) (lf 15986880039) (lf 15986880039)) (node (lf 25475669) (lf 14315161690120) (lf 25475669) (lf 25475669)) (lf 212243)) (node (node (lf 8138259) (lf 19344159760) (lf 8138259) (lf 8138259)) (node (lf 8036082504795268) (lf 26872942636) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342693) (lf 8315216164049956) (lf 64342693) (lf 64342693)) (lf 211273)) (node (node (lf 87715) (lf 15413589079064) (lf 87715) (lf 87715)) (node (lf 10892383815) (lf 17070915889210) (lf 10892383815) (lf 10892383815)) (lf 17075330639) (lf 214393))) (node (node (node (lf 27022135943) (lf 28496930860) (lf 27022135943) (lf 27022135943)) (node (lf 62740111) (lf 27678252060) (lf 62740111) (lf 62740111)) (node (lf 126687) (lf 29972568076) (lf 126687) (lf 126687)) (lf 128747)) (node (node (lf 2285640201) (lf 28505333844) (lf 2285640201) (lf 2285640201)) (node (lf 8739115545) (lf 22565378088) (lf 8739115545) (lf 8739115545)) (node (lf 115423) (lf 8388192490790920) (lf 115423) (lf 115423)) (lf 213279)) (node (node (lf 9857679021583368) (lf 14038130006032) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 14112033289) (lf 33317511212) (lf 14112033289) (lf 14112033289)) (node (lf 16270021193) (lf 15966568214576) (lf 16270021193) (lf 16270021193)) (lf 201041)) (node (node (lf 44387975) (lf 7895338547451928) (lf 44387975) (lf 44387975)) (node (lf 15187877453) (lf 14595931543616) (lf 15187877453) (lf 15187877453)) (lf 29679153) (lf 13770105589776))))) (node (node (node (node (node (lf 17925) (lf 17064345530384) (lf 17925) (lf 17925)) (node (lf 86569) (lf 8739900922829848) (lf 86569) (lf 86569)) (node (lf 15192072783) (lf 14596199980096) (lf 15192072783) (lf 15192072783)) (lf 32304755)) (node (node (lf 22722978441) (lf 51175468) (lf 22722978441) (lf 22722978441)) (node (lf 16380783056038) (lf 17483234322460) (lf 16380783056038) (lf 16380783056038)) (node (lf 8670640303869078) (lf 29967282188) (lf 8670640303869078) (lf 8670640303869078)) (lf 121565)) (node (node (lf 9573450028423176) (lf 30094180419) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 10985778093510680) (lf 17477328721960) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 12391577405141072) (lf 12116139466764) (lf 12391577405141072) (lf 12391577405141072)) (lf 198949)) (node (node (lf 14864921996424) (lf 8951006083193872) (lf 14864921996424) (lf 14864921996424)) (node (lf 5912387943877871624) (lf 24457016374) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489412817325690920) (lf 8319482677219408) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 221525))) (node (node (node (lf 99987) (lf 17068642594840) (lf 99987) (lf 99987)) (node (lf 31317117577) (lf 15414394371100) (lf 31317117577) (lf 31317117577)) (node (lf 28105874065) (lf 8951425916250184) (lf 28105874065) (lf 28105874065)) (lf 33484557013)) (node (node (lf 53287563) (lf 17480967322678) (lf 53287563) (lf 53287563)) (node (lf 10703752284622864) (lf 17063668111390) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 65389273) (lf 31197053032) (lf 65389273) (lf 65389273)) (lf 33342017)) (node (node (lf 7329364009621640) (lf 8947295231422480) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 17062194719) (lf 8741140020903976) (lf 17062194719) (lf 17062194719)) (node (lf 124645) (lf 8315625259687948) (lf 124645) (lf 124645)) (lf 198961)) (node (node (lf 10069194215795726) (lf 10878093638680) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5948486421909898250) (lf 8950873744513078) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 29152843) (lf 197987))) (node (node (node (lf 51718789) (lf 30107549724) (lf 51718789) (lf 51718789)) (node (lf 6588487205) (lf 24442858524) (lf 6588487205) (lf 6588487205)) (node (lf 124627) (lf 14596207323214) (lf 124627) (lf 124627)) (lf 65400503)) (node (node (lf 4830535838627795972) (lf 27700010048) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 125619) (lf 13765120655390) (lf 125619) (lf 125619)) (node (lf 113307) (lf 31193878584) (lf 113307) (lf 113307)) (lf 222127)) (node (node (lf 55913107) (lf 8948394743058448) (lf 55913107) (lf 55913107)) (node (lf 100933) (lf 33317483564) (lf 100933) (lf 100933)) (node (lf 28625445) (lf 12116681580580) (lf 28625445) (lf 28625445)) (lf 211265)) (node (node (lf 30241272465) (lf 13764315338776) (lf 30241272465) (lf 30241272465)) (node (lf 31863445189) (lf 27669332026) (lf 31863445189) (lf 31863445189)) (lf 14657821229) (lf 211313))) (node (node (node (lf 9802355205) (lf 15419376713758) (lf 9802355205) (lf 9802355205)) (node (lf 50160295) (lf 28476211228) (lf 50160295) (lf 50160295)) (node (lf 42567) (lf 8953903038656608) (lf 42567) (lf 42567)) (lf 33484826840)) (node (node (lf 27821153927) (lf 34142485568) (lf 27821153927) (lf 27821153927)) (node (lf 33199842983) (lf 14589764872222) (lf 33199842983) (lf 33199842983)) (node (lf 24418845) (lf 6697143594672136) (lf 24418845) (lf 24418845)) (lf 211225)) (node (node (lf 48050839) (lf 13763241607184) (lf 48050839) (lf 48050839)) (node (lf 27038279) (lf 17482160576556) (lf 27038279) (lf 27038279)) (node (lf 29150759) (lf 16239836557348) (lf 29150759) (lf 29150759)) (lf 209227)) (node (node (lf 10280713976038404) (lf 14039194304536) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 6020685853485732878) (lf 33317511226) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 62772943) (lf 210303)))) (node (node (node (node (lf 34315) (lf 13424765463576) (lf 34315) (lf 34315)) (node (lf 6587436553) (lf 8740313239693336) (lf 6587436553) (lf 6587436553)) (node (lf 15187876425) (lf 17482429013056) (lf 15187876425) (lf 15187876425)) (lf 16271074901)) (node (node (lf 7047339141565572) (lf 34142485548) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8737020457) (lf 33317511196) (lf 8737020457) (lf 8737020457)) (node (lf 31765077) (lf 15347297571854) (lf 31765077) (lf 31765077)) (lf 6885977045520137278)) (node (node (lf 9575653213214728) (lf 17484854656096) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 11056284949046298) (lf 8738253802859560) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 7931769028452512) (lf 11288799365132) (lf 7931769028452512) (lf 7931769028452512)) (lf 207141)) (node (node (lf 8140307) (lf 8951418400057360) (lf 8140307) (lf 8140307)) (node (lf 31327621769) (lf 14043220836406) (lf 31327621769) (lf 31327621769)) (lf 33481411241) (lf 217431))) (node (node (node (lf 18092549) (lf 26213891100) (lf 18092549) (lf 18092549)) (node (lf 15965644998792) (lf 22560133148) (lf 15965644998792) (lf 15965644998792)) (node (lf 30253882057) (lf 17481623724104) (lf 30253882057) (lf 30253882057)) (lf 125669)) (node (node (lf 53302923) (lf 30115938362) (lf 53302923) (lf 53302923)) (node (lf 91699) (lf 7049402587835422) (lf 91699) (lf 91699)) (node (lf 65385113) (lf 15348108648484) (lf 65385113) (lf 65385113)) (lf 29672001)) (node (node (lf 13380115) (lf 19342571536) (lf 13380115) (lf 13380115)) (node (lf 34275683999) (lf 8953895522463784) (lf 34275683999) (lf 34275683999)) (node (lf 118467) (lf 13075507343372) (lf 118467) (lf 118467)) (lf 202035)) (node (node (lf 5155429569463331854) (lf 8736602387921944) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54367883) (lf 7895892329801782) (lf 54367883) (lf 54367883)) (lf 62773995) (lf 209251))) (node (node (node (lf 18616839) (lf 29394460) (lf 18616839) (lf 18616839)) (node (lf 14641550885) (lf 24457014300) (lf 14641550885) (lf 14641550885)) (node (lf 6128983214411523140) (lf 8741145121177678) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973367)) (node (node (lf 14038137640068) (lf 30107549760) (lf 14038137640068) (lf 14038137640068)) (node (lf 32795871380) (lf 15414394388510) (lf 32795871380) (lf 32795871380)) (node (lf 128723) (lf 15971293122640) (lf 128723) (lf 128723)) (lf 203021)) (node (node (lf 55913093) (lf 19356735504) (lf 55913093) (lf 55913093)) (node (lf 28642218693) (lf 27669332012) (lf 28642218693) (lf 28642218693)) (node (lf 62247653) (lf 25543343160) (lf 62247653) (lf 62247653)) (lf 219457)) (node (node (lf 30107054224) (lf 17475181238296) (lf 30107054224) (lf 30107054224)) (node (lf 31867640517) (lf 33317486650) (lf 31867640517) (lf 31867640517)) (lf 12814822679300140) (lf 199029))) (node (node (node (lf 9808650761) (lf 17068644167710) (lf 9808650761) (lf 9808650761)) (node (lf 62750385) (lf 34124365852) (lf 62750385) (lf 62750385)) (node (lf 111315) (lf 15348101308424) (lf 111315) (lf 111315)) (lf 128635)) (node (node (lf 41754251) (lf 14595960645708) (lf 41754251) (lf 41754251)) (node (lf 16929599868054) (lf 8741138678726686) (lf 16929599868054) (lf 16929599868054)) (node (lf 58043085) (lf 7330599735944200) (lf 58043085) (lf 58043085)) (lf 220441)) (node (node (lf 48049799) (lf 15412515340304) (lf 48049799) (lf 48049799)) (node (lf 54366919) (lf 15421642156076) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 7330466323521574) (lf 61198023) (lf 61198023)) (lf 216397)) (node (node (lf 15690632610948) (lf 20430487576) (lf 15690632610948) (lf 15690632610948)) (node (lf 7825252091006094) (lf 14183076237376) (lf 7825252091006094) (lf 7825252091006094)) (lf 17486886587598) (lf 217471)))) (node (node (node (node (lf 75397) (lf 13770107686936) (lf 75397) (lf 75397)) (node (lf 7661177353) (lf 8952244107526168) (lf 7661177353) (lf 7661177353)) (node (lf 15187876369) (lf 17483234322496) (lf 15187876369) (lf 15187876369)) (lf 25579378755668)) (node (node (lf 71179) (lf 13768365740086) (lf 71179) (lf 71179)) (node (lf 15183667757) (lf 11566093717534) (lf 15183667757) (lf 15183667757)) (node (lf 31765065) (lf 29972572180) (lf 31765065) (lf 31765065)) (lf 17557083503806)) (node (node (lf 23798817423) (lf 33317511235) (lf 23798817423) (lf 23798817423)) (node (lf 8740697631) (lf 14178781265960) (lf 8740697631) (lf 8740697631)) (node (lf 54885) (lf 6204150601765900) (lf 54885) (lf 54885)) (lf 204071)) (node (node (lf 21247108234) (lf 17061789098000) (lf 21247108234) (lf 21247108234)) (node (lf 8177644761352328) (lf 24457019446) (lf 8177644761352328) (lf 8177644761352328)) (lf 17073763371176) (lf 215387))) (node (node (node (lf 18098693) (lf 26220194844) (lf 18098693) (lf 18098693)) (node (lf 7930664459) (lf 17065010286620) (lf 7930664459) (lf 7930664459)) (node (lf 14390073069712) (lf 8740320219015244) (lf 14390073069712) (lf 14390073069712)) (lf 33354359)) (node (node (lf 6047406603) (lf 33328787514) (lf 6047406603) (lf 6047406603)) (node (lf 10774259678340642) (lf 8738252460682270) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 47643) (lf 15348109172774) (lf 47643) (lf 47643)) (lf 201607)) (node (node (lf 76309) (lf 17061789054992) (lf 76309) (lf 76309)) (node (lf 17071673) (lf 17066889341996) (lf 17071673) (lf 17071673)) (node (lf 120483) (lf 6909212438330380) (lf 120483) (lf 120483)) (lf 198969)) (node (node (lf 7821947101064334) (lf 11565289984024) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 10354461197) (lf 15417619824694) (lf 10354461197) (lf 10354461197)) (lf 65920747) (lf 212331))) (node (node (node (lf 37556871) (lf 34134096924) (lf 37556871) (lf 37556871)) (node (lf 14642600461) (lf 27400369180) (lf 14642600461) (lf 14642600461)) (node (lf 8600134121530564) (lf 15421646356564) (lf 8600134121530564) (lf 8600134121530564)) (lf 16271600185)) (node (node (lf 73231) (lf 42786880) (lf 73231) (lf 73231)) (node (lf 15986880051) (lf 13765131145246) (lf 15986880051) (lf 15986880051)) (node (lf 128667) (lf 7327988395808776) (lf 128667) (lf 128667)) (lf 215313)) (node (node (lf 8139287) (lf 12526301506576) (lf 8139287) (lf 8139287)) (node (lf 28642216581) (lf 33317486636) (lf 28642216581) (lf 28642216581)) (node (lf 64346853) (lf 6204153822991396) (lf 64346853) (lf 64346853)) (lf 204101)) (node (node (lf 26147) (lf 8738251655375896) (lf 26147) (lf 26147)) (node (lf 8318658068976780) (lf 27409815610) (lf 8318658068976780) (lf 8318658068976780)) (lf 122479) (lf 209269))) (node (node (node (lf 22720877191) (lf 42762284) (lf 22720877191) (lf 22720877191)) (node (lf 62740135) (lf 27409815580) (lf 62740135) (lf 62740135)) (node (lf 111255) (lf 15352396292104) (lf 111255) (lf 111255)) (lf 32298555)) (node (node (lf 54345359) (lf 17482447125582) (lf 54345359) (lf 54345359)) (node (lf 16257413687) (lf 8953894180286494) (lf 16257413687) (lf 16257413687)) (node (lf 48719) (lf 7331836686534664) (lf 48719) (lf 48719)) (lf 217373)) (node (node (lf 9855475836790792) (lf 13763252097040) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 9816541705) (lf 30094180396) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 16240641863722) (lf 60657319) (lf 60657319)) (lf 215375)) (node (node (lf 10351220159693830) (lf 13764325838872) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 107089) (lf 17069305270336) (lf 107089) (lf 107089)) (lf 29679209) (lf 21915252752)))) (node (node (node (node (lf 99975) (lf 15419375140888) (lf 99975) (lf 99975)) (node (lf 23800925861) (lf 12528165338140) (lf 23800925861) (lf 23800925861)) (node (lf 15192072721) (lf 33317511232) (lf 15192072721) (lf 15192072721)) (lf 125683)) (node (node (lf 19668491) (lf 24457020982) (lf 19668491) (lf 19668491)) (node (lf 15179469329) (lf 8948396622106654) (lf 15179469329) (lf 15179469329)) (node (lf 56994505) (lf 29976772656) (lf 56994505) (lf 56994505)) (lf 33354337)) (node (node (lf 23798817417) (lf 17488084270200) (lf 23798817417) (lf 23798817417)) (node (lf 17062723103) (lf 17065010298920) (lf 17062723103) (lf 17062723103)) (node (lf 58915) (lf 12113433092108) (lf 58915) (lf 58915)) (lf 204075)) (node (node (lf 19528687039500) (lf 15413589063704) (lf 19528687039500) (lf 19528687039500)) (node (lf 20748875) (lf 8739492632498230) (lf 20748875) (lf 20748875)) (lf 17073762832552) (lf 213345))) (node (node (node (lf 51712645) (lf 51150876) (lf 51712645) (lf 51712645)) (node (lf 10492233063875594) (lf 30089959452) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 43603) (lf 8952251086848076) (lf 43603) (lf 43603)) (lf 6741826535768509494)) (node (node (lf 10342375949) (lf 26894700608) (lf 10342375949) (lf 10342375949)) (node (lf 63794867) (lf 15414394385438) (lf 63794867) (lf 63794867)) (node (lf 38427) (lf 29976719408) (lf 38427) (lf 38427)) (lf 206083)) (node (node (lf 11416119813) (lf 8736601314180112) (lf 11416119813) (lf 11416119813)) (node (lf 35395) (lf 27400369196) (lf 35395) (lf 35395)) (node (lf 117349) (lf 12116141563924) (lf 117349) (lf 117349)) (lf 210235)) (node (node (lf 7824008685366414) (lf 8948395816800280) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5984585725245949964) (lf 17479207804982) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 8812479994762410) (lf 201071))) (node (node (node (lf 3359904263) (lf 21223997470) (lf 3359904263) (lf 3359904263)) (node (lf 46487207) (lf 34124362780) (lf 46487207) (lf 46487207)) (node (lf 8600133718083732) (lf 17483234336852) (lf 8600133718083732) (lf 8600133718083732)) (lf 31773241)) (node (node (lf 21378702987) (lf 33337176128) (lf 21378702987) (lf 21378702987)) (node (lf 8470160935) (lf 8739764289181726) (lf 8470160935) (lf 8470160935)) (node (lf 25475661) (lf 7329637663262728) (lf 25475661) (lf 25475661)) (lf 214291)) (node (node (lf 8138247) (lf 14038120559632) (lf 8138247) (lf 8138247)) (node (lf 8036632260609156) (lf 17069305270316) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60132005) (lf 12116654317604) (lf 60132005) (lf 60132005)) (lf 213321)) (node (node (lf 91811) (lf 20430484504) (lf 91811) (lf 91811)) (node (lf 14918915599) (lf 17483234322490) (lf 14918915599) (lf 14918915599)) (lf 17074804303) (lf 215971))) (node (node (node (lf 20573393541) (lf 28505319468) (lf 20573393541) (lf 20573393541)) (node (lf 50155151) (lf 17070110579740) (lf 50155151) (lf 50155151)) (node (lf 114327) (lf 15346491738124) (lf 114327) (lf 114327)) (lf 66975475)) (node (node (lf 6581132813) (lf 17070927179860) (lf 6581132813) (lf 6581132813)) (node (lf 16257413673) (lf 14591099689000) (lf 16257413673) (lf 16257413673)) (node (lf 114383) (lf 8599298724896776) (lf 114383) (lf 114383)) (lf 215327)) (node (node (lf 9857679021582344) (lf 8739762410133520) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5912387943877872708) (lf 34124390444) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021161) (lf 16791205081136) (lf 16270021161) (lf 16270021161)) (lf 211285)) (node (node (lf 24606232199) (lf 14039203747864) (lf 24606232199) (lf 24606232199)) (node (lf 10892384785) (lf 15420568410176) (lf 10892384785) (lf 10892384785)) (lf 29678185) (lf 14590444349456))))) (node (node (node (node (node (lf 34309) (lf 17476662393872) (lf 34309) (lf 34309)) (node (lf 6587436581) (lf 8951007156935704) (lf 6587436581) (lf 6587436581)) (node (lf 13040393745) (lf 15420836846656) (lf 13040393745) (lf 13040393745)) (lf 64874163)) (node (node (lf 27017945737) (lf 33328787500) (lf 27017945737) (lf 27017945737)) (node (lf 16378902432910) (lf 30094180380) (lf 16378902432910) (lf 16378902432910)) (node (lf 111193) (lf 15349981412364) (lf 111193) (lf 111193)) (lf 33618516188)) (node (node (lf 9575649051678728) (lf 30115946592) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8471209515) (lf 12529510149160) (lf 8471209515) (lf 8471209515)) (node (lf 30257029793) (lf 21511565324) (lf 30257029793) (lf 30257029793)) (lf 199973)) (node (node (lf 79387) (lf 7895887229528080) (lf 79387) (lf 79387)) (node (lf 31327621829) (lf 17066889344054) (lf 31327621829) (lf 31327621829)) (lf 33481412265) (lf 210263))) (node (node (node (lf 6836920372497540) (lf 17476664491032) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31319216777) (lf 21235776540) (lf 31319216777) (lf 31319216777)) (node (lf 30253883081) (lf 15420035743816) (lf 30253883081) (lf 30253883081)) (lf 65399525)) (node (node (lf 44899979) (lf 42762298) (lf 44899979) (lf 44899979)) (node (lf 10703754299199504) (lf 17475986544670) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 59093657) (lf 31733923948) (lf 59093657) (lf 59093657)) (lf 31777377)) (node (node (lf 7330463521249416) (lf 10877012555792) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 11197297584796726) (lf 8952246255009832) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 117443) (lf 8597100238495756) (lf 117443) (lf 117443)) (lf 201009)) (node (node (lf 10069198377858070) (lf 10878095211544) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 54368971) (lf 14180669234230) (lf 54368971) (lf 54368971)) (lf 29152811) (lf 200035))) (node (node (node (lf 51726981) (lf 30115938332) (lf 51726981) (lf 51726981)) (node (lf 6588487181) (lf 24444431388) (lf 6588487181) (lf 6588487181)) (node (lf 108179) (lf 8740320487450702) (lf 108179) (lf 108179)) (lf 66973427)) (node (node (lf 27552717451) (lf 28496930880) (lf 27552717451) (lf 27552717451)) (node (lf 84629) (lf 14039999610910) (lf 84629) (lf 84629)) (node (lf 114379) (lf 31197024312) (lf 114379) (lf 114379)) (lf 214279)) (node (node (lf 40184453) (lf 19342579728) (lf 40184453) (lf 40184453)) (node (lf 11428729413) (lf 34124362796) (lf 11428729413) (lf 11428729413)) (node (lf 30722629) (lf 13078754262052) (lf 30722629) (lf 30722629)) (lf 213313)) (node (node (lf 21650550928) (lf 15413589071896) (lf 21650550928) (lf 21650550928)) (node (lf 31864494789) (lf 28476211258) (lf 31864494789) (lf 31864494789)) (lf 15195216429) (lf 213361))) (node (node (node (lf 9804452357) (lf 21918965790) (lf 9804452357) (lf 9804452357)) (node (lf 46485135) (lf 30089969692) (lf 46485135) (lf 46485135)) (node (lf 60999) (lf 17488066179184) (lf 60999) (lf 60999)) (lf 17144231350488)) (node (node (lf 41755279) (lf 26894721096) (lf 41755279) (lf 41755279)) (node (lf 13081309170838) (lf 8740314044999710) (lf 13081309170838) (lf 13081309170838)) (node (lf 59095765) (lf 7330462296989704) (lf 59095765) (lf 59095765)) (lf 213273)) (node (node (lf 41758355) (lf 14038120562704) (lf 41758355) (lf 41758355)) (node (lf 19172871) (lf 27678252076) (lf 19172871) (lf 19172871)) (node (lf 27037223) (lf 16789594468388) (lf 27037223) (lf 27037223)) (lf 211277)) (node (node (lf 10280714512909316) (lf 14176633782296) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 6020685853485730830) (lf 34124390458) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288291535) (lf 211867)))) (node (node (node (node (lf 4650039322884967428) (lf 26212332568) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7663276581) (lf 8951419473799192) (lf 7663276581) (lf 7663276581)) (node (lf 10891858449) (lf 15421642156096) (lf 10891858449) (lf 10891858449)) (lf 16271067733)) (node (node (lf 7048439726935172) (lf 26220196918) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6588486161) (lf 34124390428) (lf 6588486161) (lf 6588486161)) (node (lf 23374361) (lf 15348102881294) (lf 23374361) (lf 23374361)) (lf 34290392767)) (node (node (lf 19499129481) (lf 17484863044704) (lf 19499129481) (lf 19499129481)) (node (lf 11056284949042202) (lf 8949360036965416) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 15491736383648) (lf 6696319497816076) (lf 15491736383648) (lf 15491736383648)) (lf 197927)) (node (node (lf 15482395) (lf 15412519550992) (lf 15482395) (lf 15482395)) (node (lf 8177645701663940) (lf 14180660314166) (lf 8177645701663940) (lf 8177645701663940)) (lf 31332864681) (lf 221527))) (node (node (node (lf 5511685) (lf 42752028) (lf 5511685) (lf 5511685)) (node (lf 15966585310344) (lf 12529507520540) (lf 15966585310344) (lf 15966585310344)) (node (lf 28105347729) (lf 8953899817431112) (lf 28105347729) (lf 28105347729)) (lf 125653)) (node (node (lf 7118946179815563) (lf 29389859) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 7933290003) (lf 7260508821941278) (lf 7933290003) (lf 7933290003)) (node (lf 47699) (lf 29973573668) (lf 47699) (lf 47699)) (lf 197891)) (node (node (lf 13383187) (lf 19344144400) (lf 13383187) (lf 13383187)) (node (lf 66944671) (lf 24444431404) (lf 66944671) (lf 66944671)) (node (lf 118435) (lf 15961736376332) (lf 118435) (lf 118435)) (lf 205107)) (node (node (lf 21650814607) (lf 8947708622027800) (lf 21650814607) (lf 21650814607)) (node (lf 8247326714725514) (lf 14592986097718) (lf 8247326714725514) (lf 8247326714725514)) (lf 65919723) (lf 199017))) (node (node (node (lf 10231303) (lf 51175452) (lf 10231303) (lf 10231303)) (node (lf 14641550861) (lf 17066889341980) (lf 14641550861) (lf 14641550861)) (node (lf 6128138514200037396) (lf 17070110597198) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64868023)) (node (node (lf 27418237578) (lf 30089971264) (lf 27418237578) (lf 27418237578)) (node (lf 93751) (lf 21235793950) (lf 93751) (lf 93751)) (node (lf 108187) (lf 16798746208360) (lf 108187) (lf 108187)) (lf 203023)) (node (node (lf 14588969297028) (lf 17061789063184) (lf 14588969297028) (lf 14588969297028)) (node (lf 27567426181) (lf 28476211244) (lf 27567426181) (lf 27567426181)) (node (lf 64344805) (lf 27959271480) (lf 64344805) (lf 64344805)) (lf 222127)) (node (node (lf 18979) (lf 12527362665496) (lf 18979) (lf 18979)) (node (lf 31863442061) (lf 34124365882) (lf 31863442061) (lf 31863442061)) (lf 62248653) (lf 200053))) (node (node (node (lf 9808654857) (lf 17476666063902) (lf 9808654857) (lf 9808654857)) (node (lf 62743183) (lf 26872942620) (lf 62743183) (lf 62743183)) (node (lf 114393) (lf 29966233608) (lf 114393) (lf 114393)) (lf 33355371)) (node (node (lf 27824823947) (lf 27431592012) (lf 27824823947) (lf 27824823947)) (node (lf 16930540702870) (lf 8952244912832542) (lf 16930540702870) (lf 16930540702870)) (node (lf 113365) (lf 14311925772296) (lf 113365) (lf 113365)) (lf 211229)) (node (node (lf 6414433838244998) (lf 19356745744) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 52792967) (lf 28483561516) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 12117459623978) (lf 61197991) (lf 61197991)) (lf 221517)) (node (node (lf 85543) (lf 17062862815256) (lf 85543) (lf 85543)) (node (lf 8389164252632206) (lf 14595394670656) (lf 8389164252632206) (lf 8389164252632206)) (lf 15195757161) (lf 219519)))) (node (node (node (node (lf 83589) (lf 14044985595928) (lf 83589) (lf 83589)) (node (lf 14107824677) (lf 17062862839832) (lf 14107824677) (lf 14107824677)) (node (lf 15192072777) (lf 30094180416) (lf 15192072777) (lf 15192072777)) (lf 25579782195284)) (node (node (lf 3938827) (lf 15419383005238) (lf 3938827) (lf 3938827)) (node (lf 15179471377) (lf 11566095290398) (lf 15179471377) (lf 15179471377)) (node (lf 23368217) (lf 29973626916) (lf 23368217) (lf 23368217)) (lf 17556546632894)) (node (node (lf 21647137417) (lf 33337176176) (lf 21647137417) (lf 21647137417)) (node (lf 17062723131) (lf 14591099699240) (lf 17062723131) (lf 17062723131)) (node (lf 54887) (lf 11701116228620) (lf 54887) (lf 54887)) (lf 197931)) (node (node (lf 19520230533132) (lf 17474107531280) (lf 19520230533132) (lf 19520230533132)) (node (lf 8177645701663880) (lf 17066889347126) (lf 8177645701663880) (lf 8177645701663880)) (lf 16042568028328) (lf 221531))) (node (node (node (lf 18106885) (lf 51147804) (lf 18106885) (lf 18106885)) (node (lf 14376786475) (lf 17477328719900) (lf 14376786475) (lf 14376786475)) (node (lf 15421268400272) (lf 8951426453121100) (lf 15421268400272) (lf 15421268400272)) (lf 31780407)) (node (node (lf 10342373899) (lf 33337176122) (lf 10342373899) (lf 10342373899)) (node (lf 10774259140674578) (lf 8949358694788126) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 42571) (lf 29974097958) (lf 42571) (lf 42571)) (lf 201987)) (node (node (lf 11415071251) (lf 17474107488272) (lf 11415071251) (lf 11415071251)) (node (lf 17071665) (lf 17479207775276) (lf 17071665) (lf 17071665)) (node (lf 124611) (lf 8316587332369420) (lf 124611) (lf 124611)) (lf 201017)) (node (node (lf 7824008820896918) (lf 7892864646271000) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14649952781) (lf 8741141899952182) (lf 14649952781) (lf 14649952781)) (lf 62772939) (lf 199021))) (node (node (node (lf 43848327) (lf 34142485532) (lf 43848327) (lf 43848327)) (node (lf 14641547789) (lf 30089966620) (lf 14641547789) (lf 14641547789)) (node (lf 7755433910044820) (lf 8741145926484052) (lf 7755433910044820) (lf 7755433910044820)) (lf 31779433)) (node (node (lf 10607664651) (lf 29394496) (lf 10607664651) (lf 10607664651)) (node (lf 8470687271) (lf 8739489411272734) (lf 8470687271) (lf 8470687271)) (node (lf 8811378329097370) (lf 7328125834763272) (lf 8811378329097370) (lf 8811378329097370)) (lf 216337)) (node (node (lf 6565383) (lf 8738250581634064) (lf 6565383) (lf 6565383)) (node (lf 8036632798268098) (lf 34124365868) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 11704337454116) (lf 62245573) (lf 62245573)) (lf 206149)) (node (node (lf 84643) (lf 8949357889481752) (lf 84643) (lf 84643)) (node (lf 8318657665534092) (lf 17069842143290) (lf 8318657665534092) (lf 8318657665534092)) (lf 15195756111) (lf 203659))) (node (node (node (lf 27015844487) (lf 17596460) (lf 27015844487) (lf 27015844487)) (node (lf 50157199) (lf 17069842143260) (lf 50157199) (lf 50157199)) (node (lf 108231) (lf 15961199519240) (lf 108231) (lf 108231)) (lf 130811)) (node (node (lf 7258857692533894) (lf 15421668114516) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7664849433) (lf 12529507522600) (lf 7664849433) (lf 7664849433)) (node (lf 65119) (lf 8177086256685064) (lf 65119) (lf 65119)) (lf 220445)) (node (node (lf 9857674860046344) (lf 8739487532224528) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 14112034313) (lf 17072526508076) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 8316591358901290) (lf 119401) (lf 119401)) (lf 216399)) (node (node (lf 10351222038742022) (lf 8739488605966360) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 10892384841) (lf 17481623703616) (lf 10892384841) (lf 10892384841)) (lf 15195755057) (lf 21915271184)))) (node (node (node (node (lf 75403) (lf 21917392920) (lf 75403) (lf 75403)) (node (lf 31317118629) (lf 21223193628) (lf 31317118629) (lf 31317118629)) (node (lf 6056785156821258256) (lf 34124390464) (lf 6056785156821258256) (lf 6056785156821258256)) (lf 65399525)) (node (node (lf 37558923) (lf 26220224566) (lf 37558923) (lf 37558923)) (node (lf 15183667729) (lf 21223200798) (lf 15183667729) (lf 15183667729)) (node (lf 65385173) (lf 58540088) (lf 65385173) (lf 65385173)) (lf 33354305)) (node (node (lf 28093784713) (lf 10464704606224) (lf 28093784713) (lf 28093784713)) (node (lf 8471211551) (lf 17477328732200) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 6697144131543052) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208171)) (node (node (lf 9998687764228108) (lf 20430469144) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 20223499) (lf 8950598866604086) (lf 20223499) (lf 20223499)) (lf 120427) (lf 215393))) (node (node (node (lf 39131781) (lf 27423184924) (lf 39131781) (lf 39131781)) (node (lf 10492234942923786) (lf 29382684) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 42515) (lf 17069842161740) (lf 42515) (lf 42515)) (lf 65400563)) (node (node (lf 10346570253) (lf 27423184960) (lf 10346570253) (lf 10346570253)) (node (lf 16654588003474) (lf 21235790878) (lf 16654588003474) (lf 16654588003474)) (node (lf 6237280849675981850) (lf 15349990849584) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 207763)) (node (node (lf 9716662359303172) (lf 8947707548285968) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 101059) (lf 28476208172) (lf 101059) (lf 101059)) (node (lf 30724709) (lf 14315164835860) (lf 30724709) (lf 30724709)) (lf 212283)) (node (node (lf 21650813585) (lf 12527360038936) (lf 21650813585) (lf 21650813585)) (node (lf 5984586550283113484) (lf 8953897401511990) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 121453) (lf 203119))) (node (node (node (lf 9802355207) (lf 26213908510) (lf 9802355207) (lf 9802355207)) (node (lf 50160299) (lf 26862452764) (lf 50160299) (lf 50160299)) (node (lf 45639) (lf 8953901428043860) (lf 45639) (lf 45639)) (lf 6777679273082794040)) (node (node (lf 27821153931) (lf 34124365859) (lf 27821153931) (lf 27821153931)) (node (lf 5588619561984091158) (lf 8950870523287582) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25475613) (lf 7329775102217224) (lf 25475613) (lf 25475613)) (lf 198933)) (node (node (lf 14433815) (lf 19356742672) (lf 14433815) (lf 14433815)) (node (lf 8036632797480068) (lf 17481623703596) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 6697147352768548) (lf 29151847) (lf 29151847)) (lf 214345)) (node (node (lf 84517) (lf 17062862812184) (lf 84517) (lf 84517)) (node (lf 14918913551) (lf 30094180410) (lf 14918913551) (lf 14918913551)) (lf 12886153900119142) (lf 199555))) (node (node (node (lf 22720877189) (lf 30107549740) (lf 22720877189) (lf 22720877189)) (node (lf 62750375) (lf 17482429013020) (lf 62750375) (lf 62750375)) (node (lf 126663) (lf 15347297047564) (lf 126663) (lf 126663)) (lf 66975467)) (node (node (lf 10876100109) (lf 17070935568468) (lf 10876100109) (lf 10876100109)) (node (lf 16257413657) (lf 15415736555560) (lf 16257413657) (lf 16257413657)) (node (lf 130783) (lf 6202638773266444) (lf 130783) (lf 130783)) (lf 217375)) (node (node (lf 21649238665) (lf 8950868644239376) (lf 21649238665) (lf 21649238665)) (node (lf 5911824443228325896) (lf 17488066179116) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 15194165801) (lf 8600953361059888) (lf 15194165801) (lf 15194165801)) (lf 212309)) (node (node (lf 48057991) (lf 8739763483875352) (lf 48057991) (lf 48057991)) (node (lf 13040393801) (lf 27409815616) (lf 13040393801) (lf 13040393801)) (lf 6633282059200667696) (lf 14594739316752))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35d99e6677800a09f840a04a99ce13c84ee66b8d663878d623928546394814935dd9de09f840a35d8d623878f620a099bd3d8cf6e002827e3dc827e10f99ee04a8f626734f730fc96653dbdbca6774f6313a8bee67d4d773928d76002812a0eb96a6394814a2dc8485394c3ae6eb4d77002827e102812a673814605399aa66b81fa1504d670a0809e679854e0fa4d0b359801d2e5c3a20f983ea16e809e67984ee66b400b04a99ce0028ab267c84926708a460eb84aa66a878b0518485153caca13c99f50a0c3a216b83e60f88aca02799f613d99ad002c12a673858e66c8282001800a014805e01a99aa67a878a67c849215399c11e2c79e342454f16499fa16099da30199de09f840a04a99ce0eb814606581a207c87621e799f21218b3e2dc99f6052878a35d854e3928d62394856e16885a66798a8713899bd0a0c58e66c812a673828267c84aa12499aa6708082051819606881f21d88582676825a16499fa67c8a86677814609f840a04a99ce0eb84862cf8b7267d814a1e28d761538e4e35a8f722e54d7730183aa2a18b963088f6e17a85651e2c59267e85826768c060ea99de09f840a04a99ce3e68f9e3588d6a3948e4e3d8856e15385a617a9b8e66f428316399b20a099aa020859216099fa67699de1e28d0a1d8879e67a8a8e35d8471342c08263998ea0688ab73428d02050478b224889667a86bf19f86971e786bd11cc67a2a388961a5428316399b20a08d0667e4283305812a673848e67083ae2d9815663998ea09a847216099da677828267a8ab634087892adc67e1af9b9a6ed479b24e88b11e2c79a1e289ad159cd62394856d0a0c25a301867a2a3889635d8696061828111cc12a673848e67083ae11c427f04a99ce0eb827e2ad83da009808266a848e12a85666704ab709f9b9267a867a04a99ce29e8ab22ad99f267e84aa12499aa6708082051858e16099b267699de068889601a876235d8695362cfbe3944d7f0bd8c2b3628dd90a0cc2a0a08d7e3e95bd319f86bd6eacad22cb4dc319e869630a8eaa36fcf823e8476f13f99e509fc59267e812a67383ae639858e66c99de09f80820f69b922a999ea67b889610d8cb657e9baa581427f6778582676858e66c859267e83ae66a805e6e499ea19e8a8e2258d761a5827e1db99f22ac8b660f68473009848509fd9aa6e499ea16499fa2a3858e66c805e19e889616099da6778d761a5825a301812a67399c211c8d6236f8e4a3e6827e0a08c2605e860217f854111cc13216399b216099da096859267e8c060ea99de04a99ce38b8e5211c847a15b843a2d385a667999f613f99bd35dc25a30183aa3a88eaa3588d763948dc23e8856e30985f209f5bcf3f08e4d6e7cfbe3874f5b35c8e25371ca3e3618f592d8cb4611d4b5f2d78b6226b4c2f0b685dd159dbae67c447304c848e11c44473f08e3104ac4466e7844630b856604a4c2f0e99bc5159dbc610ec60e6e9412b16399b2111843a6e499ea16499fa2258a8e67783ae159802604a83da2a98ab267b99f212e8cb66708b4611f8e2e3588dc5159c58e111843a6e499ea16499fa67783ae15980820f68aa667b8cb666c88962a3806a19e8c2e3e88d763aa869666d876208c8199159d9de1599bcb1689ba5159d9aa163844610e9b9267a859216099b267e88962a3806a19e99de676825a30185663948d6236f8ea23e6828209f8696309818618085fe57d5bc712e99c1111c4466f0c59267e456709685656efce526eecfbe39a5bb719f808e2ae86b56ecc89222599ea19f808e2ae86b96ebcb66121444711199bd6eac93e22d4dc73e68c2d35fcd7e37144471119ba716099d92b0cfbe38b44470e8858e66c99de0968c06169856e3948d623e684466e499ea2a3889632c8c25111d9de16983a2301858e66c825a15b8e5635a8e22102844667b8ac20f95ba33888fc23955b9f13299e5005c01615b47b327887b16e6c93a6e5c9de22c5b930eb808e2ae83d92ddcfae38443cf2a280660f3415b2dd815a1215b8f10f859267b99fa2fb8a7e2af8b056e2c3a602783e96e1cda26e0cfce37c5b7f2a88b256decaae3435b772358dfa3ee8f156dcd7e634d97ed4d9c5fa17a85fe4d95b0b2068af66c25b6f5818afe5ae5b6b11784522a98b252cecf963b04b3727d89462198a19290cb3a2908b356d9c9f62528a1d6d8c9f6211874e1f65b3327e9b316d7db220de87330c9804d1c9c73223887252dacb6e2da89ad6d6c9560c15b5725583096d4cfc63bf5b4f271889e0cc9b4b3c08fba3795b4726f83322829b433788fc63ce5b3f1ce87756cec94627d884e6cb89862855b3727e86da1d388421f65b331b687e16cbc6da6cac9f621387d96c9c9f621689d22854fdf37c8fce3724ef725683093a9ce023d08fdd055c156121483f1bc869220f8ea63f08ef56c8c2ce0c883796c7ca9e2c95b1b2e78ba229d5b1727c83126c35b1323f88e604587296c3c6322f9c2be0d3414b67d99f22f999cd050c14205289ad) (ReplayFast.packedGroup 6 0xa0ca3200399e600099da00299ba0e78aca66f84ba13399c266b860e04d847e38d8fae3968569014cd0667c81a601499f5069c00e6798002676800a66e839e13184d213799c266f99ae0a085ba0278e363d683ed014cd0667c800e6798002676800a66e839e0698fc238c828267084c212e99ae66f809e16e83ee3898fae3df80510f0c00a66e841201b42830e7860e1268b61069cd0667c800e6798f7a014cd162f88bbd004c3ee004847d003c00e00299ba10e81a6003c00a66e839e00399be13284e213f84fa67399c267d99ae122856638d8fae384806d003c00a66e8052670800e67c849a0a0400f003828301499c200299ba01b83c238299ae3ef85062b099f5003c0526708002676800a66e839e12299ce13584da66b99f62d38aca6e28e1e3888fbe3f08e0a3d38d0667e8a9230183ca0038a3d014c002676800a66e83b612f84f267399f62b28b963878fbe382806e12884a61b999a9000c00a66e839e6778002673841e0f185ca3828fbe387805266f828267983ce67084ee35999ad0f3c282679805266f83c61728e0a3ef99de00299ba00099ce1078ac20f08d710a0c05266f83c61728e0a3ef8e2e38799de00299ba00099ce107839e16b82820f983e26708a2e2a1405301499e60f185ca3828fbe38b800a66e839e13884fe13e8a2a67043c7000876e67340536778002673866600299ba10783ba0e7805267084e613a99ae0f399aa1a599f20528a8a129854628983c50f3d9de00299ba00099ce1078a35014d9de00099ce199800a66e841e0e798e663a848a1728e0a3838fbe3f08e2e393854615081f2303850266b813607e847a66a8b4667c819e1d8879e67a80522ad8195014c5ca3868f323ab805201f99b211c83cd303d9ce2fd99f528dc4a207e85ca1508a276f38e0d172d9de00299ba00099ce107806d000c5ca677858a39a99fa3828e1632c8fbe3e08e2e3e8800a66e8c0e66a800212f99c21258a923088a362894c0f172800200299ba12f99c2303849a67c858a39a858667e8e1a66c8f320198eae66d823206787621e7847267a4c0f00084be67085ca00299ba13284d666f83c266b4a2700299ba0e784d636145cb00081a7677800a66e841213299bd067c19e00981a5101c95224240372568305000c40600d99e6000858a67799ee67e8cb604a866a5aa4407002803667980021168e5267c99e6677866a00d800267b8cba102800a39a8e0e3f08e6e181845a63a858a04a979a13486423408d2a610400310299de00299ba11099be16b800219a860632c83cf16299f900dcc26677800a66e841266f842e67b8ade00d83ce67c8a262a68b2e254858a33240370ee8c0e17280361014c27679800a66e8c266708e7212599aa66d82321554e73677866a57d4c276778c263878fbe3828e6b00299ba0e7858a16199fa66c8a9201983c9289ca9a2b784422ca40030e78e6a39c8fbe3e08e1e38583e60f88a2600083c90f3c00a66e99de0e7841266f84ce66b8e5212e99c22d1813611e8e363eb8e120f3858666c4e5300299ba1269bc5361cd8666b4d7716183052b0cb4e35d4a2b67d99ae159cb4e361406f00299ba0e7806d0f0c09e0e783c20fa8a2628b83c62b08d850f0c39e3878e223ef8fc23828e320f18a2a361406f0f185660f08a8a67e806e67c4d8704d847935dcaca35d4d6b2b28bbd358c9ce22c4cd73228cc72548b223334c2700299ba12e84be66f99e610482812c2ca2e0fb4ac32b08e09229c6de013403700d857d1dbc3ba00299ba128848a12999aa67086e767c86970519bad01bcaaa00299ba014806e019806267a99b266a867e2298695159c39e2a483c511dc00a66e848a12199c110fc412677443b673827f10799dd053c56a005c5a2677400b005814e670800a2d399f628b99de16099da15985a21db401b3618fa9002c27e00599de10f99ee16499fa32d8582676801a2af99f6002876d04accc62398cd5002c27e677814e67083a6002840a04a99ce199843a16884761819bba38b401b160801a676456705399c20e9858e16499b267e825a30185661b9401b09f801610f99ee05399c20e9800a163859266c99fa3018a7e1b98d6238b8f4a11e801a28f46e709f8016677843e67b8cb629f840a3d78f9a2c28c261b99bb1005c14e66f99c20e9827e10299de005858267685a60f98e2235a8e5605399c20e9858e66c825a15b8c066f04d770e98e1e38b83ea2a1c01211e401728c827e05399be67083a61028d76160858e67699b2005825a0048a85392c54634d860535dd9de66f85a66e94d7367d850666b401705399be67083a6002827e1028a2e28c847a38c8e3635a8d726778e2239685a600583e1357cb4e67d4a8715b9ba20f8454f357801d053c27e102812a67399de0538666679858e164858266c99fa676825a30183aa2a199be169856e3958d6a388854e0f94a87677812a673814e19984e2679414f35d99e62a1800a04a99ce392814605399aa09399ae07e9291392c3a2)) (q (ReplayFast.packedGroup 6 0x6d8969566ccbda3684e7f1e292925a9853a1559af62909b2639f969566bcfa25aa45d327285d166ac26a0a044c327184c163ac95a33258e7322960b3118cc9581cc8233256031a386f92f9c9f257d8be65ab86223c04f733dc96ed57fcd5a5bd4d7b0078f3235e4d873178d8557ec2aa0bc55f727c864a2f955f35a895ef3d796a9549c2aa1808efd516c43a369538b2ce8dd53b8d54a54f8d525514db33a78db12f6cfce3b84ad32b48bd94d8c78a14c82fa2519b260679a3a05e96c235496c53eac53614c92990bec78a00899c603480da4e242eb0be88c60ba4fa70e192912becafa5a94fa334d96a53e7c9d638ac9f60e08e293dfcb3e3a44eaf2208ead230c8c623085c128bc88228b4f7b05e87fa084414b22081493ddcb0224a80da1b188061c14f7335496e93dbcd3e5bc4f6335296fd3d7cd4e5a94f5b3e58f913d3c8ea2418cc93d0c9e23434f0f34e96ad3c0c9fe3208d253bfc2f20bd826a09d80de5a796921e6c8822778c5e1e64eef35696f93abcc426e54e9b0738399367c91e3674e8335196e939fc19e05e9a39361c8822778d8539ac2c2280837e0da830a0c081ba39a4e7335096a539bc2765a78283311828139ac2860394e671958d25398c2760cd4e5f2208d85396c29a0a2804d395caf61c145d305e8331173c5ce24185d1394cc9a16e48b32208c5e22c4e4b27d8e2903ec10e6d540e703e80e60134e3b3f18e7d38cc87a1a3889938bcfce3984e2b2538a1d389cbc63844e1f1b18e173f38f0e2354e133238c9629d4e0f3e58eed381c0d60bd478b57d878a5818d525804d9f09d82f1366c9f60fb4d870a588b135cc1d26cd4d673228cc9358c706357c8d20bb4d1703582ed309c3220134c0f2488832282428322082812fbc1d66cd4bbf2208d612e6ce9e3814b9719485d52ddc9d22188a191e2d5f61e2960a35196012d8cdfa16f8b473ee8e652d0cf3e2cfcfba3744b0b3218c7e29d4aeb2358dca3f38f0d1e2c78a57d45af16b8df12b9c926279831e049834d2b0ccfe33e8a752adc88a33e8c112a1c1d21f64a3722089da22c4a3322088b128bc69a22a4a2b22088a91e2cc46320878a33240532d68051289c3160cd478b32089fe243895a24f894a4d895fa57f89b62798cee349862251682760f1952619695ee57c85e60ac83160bc876f0cd86e710e8dcd0f1c3120aa83c60d341273f782f1048c2aa1444023048802204946972b48a9a2cb46672f18bd229d464f03586fd183c276130c87a13045cb32085bb27f8cee34945af3f38f35168c32606e8369134c91e21e84d115acf423a645673f38fc9151c1f60cc454327d84c5144c9f218a831e0d344f71c284eb3bf84e73f18eb9137cfba3c044d322882f2133cefe3f18dcd131c94a0fb44c322884bb3c08fba379833511fcad2348447706c821511ccc3230f8a7510fce9a6c38f42380443b3f18de10fbc9d628743e737c8fce3a243cf0c49b160f1c3360f0cdf23f38ddd0a0c9de24f88b109fcc8207ecc52069c93e332418b1b186fd053c926282414b276869a22b414717f89320bd406f1d69b2d003caea2b98909002cc9a349400700199ce00299ba00384a667c848a67083b6128869666a401301f81a1003c01200199ce00399e600099da00299ba67785a2107866601b8e0a3838fbe3f08e8239b8e4e392864d04bca9a2ca401300199ce00299ba09f8011005cb76367401300199ce00599aa00299ba128806e00199ce00399e600099da18399c200484e666b801666a81fa04b800a66e806212884ea67d8e0e3848fc23eb8e4e366854a062814a2fb87622d999ee014ca9a2e9401700399e600099da18399c200484ea0ed8006673800a66e869600599f20528b3e2a284a60148e123eb8f762e6405300199ce00299ba09f8006673800a66e800e6798002676860e67083b6051401300399e600099da18399c20ed8006673800a66e839e66f85ba103801266b84f667d8aca0f98e1e3ef8e0a01499aa051c69667c84a601b405300299ba12883c2677401300199ce00299ba66f840e00099da00399e616e860e670839e06a809e14483e22dc8e1e3ef8e0a004806d005c3b61e240130ed800a66e84a211d814666a400700399e600099da00299ba0e7801667e8a92301801218399c213084ba13199ae66f99f602785ba2b283ee3878e223ef8fc23828e5615b800610f83c9004c002676801667e8c0600299ba00399e60e781a6670801266f84ce01499ae04d847e38d8fae396814d004c1a66708002676801667e8c0600299ba00399e60e785ba15a8e5e3e08e2a38e828266b84de67d8b4e2b280110a0c1360278b0a11f41a700099da00599fa301800a66e800e679839e13084ba13199ae66f99f616e809e2b2856a6e883ed005c01628b83c667d81a60a043c72d0828334199f1014c4ba1348d5e670401700399e600099da014801600399e600099da00299ba0e7828267d84c613484de67099be66b860e027813611f8e363eb8e2610f83e1) (ReplayFast.packedGroup 6 0x22a82fa24f894a254937d0bec2fa33b88aa3c08c8227f8d222ea86221da8696008878a3db8ae614d86763a58f963e4843e2758a161fa8c463744de3218838d374ccc23438aee2df8bfd10fc78a00888aa0be86963db8cee3c086221da8ae614d89fe10f86763a38fc63788c824e38afe5b68b033108cc910fcf6e4e0968238089d628586763a48fba374843d2b9d6ea3bf968522ac76a1a580221e299ee3d888aa2b98b0235496ee25189363994b0335493952b9d6ea25189362b948ab008878a22a85361da86960be89fe35493965bb89d60fb8a162c0838e219823e0918a425ae9b6e03799d12c0c76a5bb83861558b0137cc9f20aa834d2c0c76a5bb878a008869667b83864d8929d2bfc9c609d8a2522ac78a00882fa1a5876a3d899ee27f96ea4e489d60fb8a1622a85564d892991dac6960be80221e28d621da893e25495ee2bf85f635693912bfcd5a2b9d3925b78afe5ad476b33b8d623c0862226f8f6e57b876a19d8e8e3f18de2289826a3ab8d5a4e482765b7476b3db8cee3c0862214d939219795460aa8ae609a82763ab96dd1a5c0221a5895a2538d623dc46970be95260be8cee27f80221e2869617e87691a5c0223dd82fa3588cee27f878a2c0853655383ee0e08ee218a86763a28fce37c9b1635489fe1a5554f35496ed2c0c0223dd82fa35889fe1e296f65ba89d60fb83820e28a163b88faa155929a1fa862a2c086766c9884e3a596c25b38f9605e81b236b82113ddc0223d8d68a3549685358cd5657f42fb008878a0be96b23d8893e2528952358937d3d8c78a00882fa5ac8f6e00882fa1e296b25a38eee59d96fa4e696f214d8f763d886753ddcd9a3a28e923f38fba37c8dd2639966e6c5954e0e192a20348ad23dd82e959dc62e3a08d463bfc9d627d8a16366939222a8faa4a686760348e922b48fba5b78dd23ab826a0ba48ab0e1886655188aa5ad443f0ba80d2037928e21996750bec02259f843e256894e0be443f008878a669843e17899ae3518efd66bd8e6599443f008967e669968e0c5878a66b96fa5bc85363e7954e27c862a639867610f966d66bc78a008967e669968e18b8e823668f9e0e28faa15598e61989af15a3d686351968d669c0225acd9c667396fd33dccf633c8a753ddc26a3dd567f0088eef3528eed57bcd5a5a14ebf3ee8ebd227c87a09d8a266d2889d4dfd6b25a096da4e38ec303785f62b44d6335885f63529399358cec23528d613f2c6763df82f53ddceae5b94f6f17885f6639937d380c26a09d8eae59f456b380856a19d4f631898eff639966d3b0cd4a5a34e736768675376cdda1bf8e9e3b14def3a78ded399d6ba2bf96e1358d39a5af96e62bfc0de2b4c9c609d82ea1b98a2522ac92e03782aa0bd8fde144476b17886973999669131cf625bb42fb3db96ed008c78a0be8e724e18d625a889f6275894a28587ea5a980226c9886621396960679292155969a272817a1ce80d214e821a6698da61c68fc66918ed22fe877d008cd625a889f60be894a275802233b8c823488c46343869633040231e296a65a48afe39c938603782fa35896a225289d627d8a1659c96ae13189c6272969e5a58882310886221188aa4a48556008969a1e3853a2ed8d0e6758cf62b499d1131c9f6131894a3dd8ce227b8afe4e180de24b89d627d8a161fa831619085ee31d82b23bf8dca3748dd63f38fba3e58f223f28daa3b08d1a67087061c28bf62ed8386232969a4a4897e211821a1da9695358ce724e182fa1e289e626f89265a995ee24f89525a7969209d80de20b8afe0538f3e3ee8ebe3748d6157bc2fa5a98d425ab8c825824e7339c82fa549cc823dec95a5824e735a982fa256878a5ab8e725a889f627584c62858f9e0e2953e4a4855614e99b25a480da2bf98e659c96ae3e7953e19189f6131838a4a4895a2758a161fa8316198965e67295f60bf8df23ab8fce5a7891666e4f77639965d39fcc8a3344afb31181290bec78a5aa8f764e186023d796a22758afa5a999ae5ab8cee549953e3de92921558e7e14e89460be4f7b27d838628788e61978d253ddd5ee54f96aa59c83161e28f5e5a889f62758afa2538a1e285838a1fa92925a9853a6e3969a06c8f765a49b265a589ca3de8da63f18de267c4f770368f756e3c78a4a496a614e855621388462909696067817a6914e673268e6557bd5ee3e796a12a1ca021b688522a15b8b5a78d872508d85002ca0219680096d5c19201359f721e889d67cc17a0ce59ef17e85f64e559eb27184d309d84d1679c0da08659db10e8e8d673cd525be4b031e285fa3ea8a4235496b62c09af53ddcf760858ebe3ee8da9671cd3e35196f5549d3860aa831227c834624c95263728dd63f38f9637c8ec20d386224e189322be89d627d99c22398d263e8cfa25ab59c34e189f62878a160e387ea21988565a4969a03799bf1b1870566cc7ea27c9b2621396965a68bb606c873a3de99b21f259bb3ad8da21c1821608686c21b181aa05e969a))) (q (q (ReplayFast.packedGroup 6 0xa089de3ee4fc728a8a320a686b53f0cb2204a4f6f008938623482b25978c522778cd63db9691302d4760308a3e4e1892626f93623cf8ebe24f89da217884a5a4969a1b18c093efcf721be4f6f24f8c8a3148a2a333868a2bb86f928fd3863db96a22498a3d3dbcf6e0304fbb28a8faf02286b528fd4760308a3e4e18fb24d88f3a3b4969602d80223eb96923ef822a3ee86c21ba86c65a687da261873626887722df8c423434fbb3ee93613efc02203080b651d8fb24e193623ce8ed23eb969228f8a060e496963ef86c21ba86c65a681d21f6824e1cd81621dd4fbf00880c251d8fb24e193623eb96923eecf3e3af893e314812a2bb86fa1a28fb72778a293ebc93e2c8872e23f8c423334a3f51d80c23ec80b6008938628f969224b8fad3ecc93e26f8f513ebc0c224f8fae3d4cf525a84faf02d80220308a3e5a48a060e48f964e193623cf8ebe276893e302cc5228a868a1be8aee3024f971b086c65a681d231ec74e1f64c0b310812928fc69a1c9478724f826a05bcc5228c40c351d93865a7891e2718276030816e08f82461e1969628f8a0a5a88386219953e5a482aa1a382ee2bcc4ce67d478705b824608f80c251d93865a78276271891e0088862217884a5a896925a693621b18f3e3af8b3e1c182ee2bb82b211783f2597416f03094764e1969e09d89c6247802205b969631e81125a4868e67d8f063c28b3a30a8d5e1bf416f05b8f950c6c3f2173416f03094764e1969e09d89c624780224d88f3a3cf9b523af8b3e22882ee30588d20ac965e3359692033cf721c140c351d93865a78276271891e21e8ca243b90e602d87865a58c7a0918a3e28296a20e18866215953e5a496a65a689f20c482aa03080ce1a386c61ce8f2a67d816e3be8f063c29b822f68e863858b3a30a87c230286fa3678af20c64a3f5a593865a78276271891e0088f3a6d499f62288a3e1a38c165a48fab2548b221ca8eff23f8ccd31ed4764e18276271891e0088c7a67d8efa3c29b526e08dee3ce8a0a5a8838654f83120aa8bb30d2833206a81622ec4c7b1a2868e1c996911e1d4764e1969e09d89c62478c7a218885e21296a20e496925a696a64d886c63ce9b522288c163bf82b25978c8a1e14eff09d89c624793623ce9b522288c163cd89e621e8e1631987873bf89e228085ca33b8cca0d88d0e236878626b4c7b31e8f975a8894a3e1c9d22854f832ed87c131ed4764e1969e09d891e31e81623a7831659c4c7b00880b628183920738bb3154824d1c9cb221c94a3f00883d21188b2216ccaa21ab43d30f583d26f4431b2ec8bb62eb8a3e31e8f1a16c8d7a0c68df13dbc93e3d4402300894753dac07201e88ad3d9c6a628a4f572aa8aae33088fe1c74f532738a153d2c7721f08bda3b34f0327a8f013cccf6e67b483f19e883d0f1c9f20f1460f271860d370ca8e3704f2f2809b5d3cac87a6d34e9f2799b45346c51a3ea4c0f2798c0d0f8c38250f435327c83510e8c3a20f8456f0ea856d15cc3aa15c43eb0e883e911ec3a611e469319e86911f1c9ea1f148a321e88a1226c87a226435b27c83590d2c9f20d2435727c83551f3c9ee34647cb27a87cd1f0c9ea1f043cb27a87c90e7c39e0f24e473a78e4535bcfae35b4d0b3f08d09029cf960294edb3e58ed9390cf963904daf3e58dad36dcfba36d42633ee8261360cfba3604f133ee8fb52d5cfc62d54ecb3f18ec9363cfc63634ed33f18ed13a1cfce3c44e7b3f38e791d2ce861d24f273a18f853c8ce863d94eb33a18eb1365cf323654c7b3e08c793c7cfbe3c7454f3ef854d31ecfb231e4b573da8b5528fcf5228f4f1f3d28a3d3c6cf5628f497f3cb897d3c5cf2a25f4f133c8897d3b2cf2625f48d73c688d536ecf1e2354db73c588d5364cf12235474b3b28749098cdba0984d8f36d8261029cd920294d8336380a5007cd820074d6f35b801d4dfc2be0d3c9f20d353632498a0b2798a0928bc93a2768a2d39fc9f26c3447f27f847d2ddc9f62dd4c132568e7d0fbc9fe0fb46af19f86ad1aec67e1ae488f2228c11055c3b6055426722382650f6c3ae0f64a2327d8a21287c9f62874a1b27d8a19285c9f628548bb22088b922bc88222b48b722088b51d7c6861d746b319f86b11adc67e1ad47db27e87d9121c3b612147df27e87dd1f5c9fa1f547e327e87e11f9c9fa1f94d3327f8d31348c9fe3484d2b27f8d2915fc3ba15f437728083750daca020da436f280836d0dcca020dc4d2727f8d2534bc9fe34b4e032518e012adcc8e2ad415b0ed81593e9c9466c94f932809b213ddc1d66d84f732bb81290deca020de4f630c7862237c4f030d2897a1f14b431b688521cb414f24989e60bd8b420534eff35096ad11fcc9611f4ee333b80093abc9fa1b68909399ce3a37d45a328085a1380c9f6274885a2864ae73208cd122aceba37382ee23482aa1c1953e20d8fa51dacc1604a44e71398ed11a5c2ca0c144eb13a86f9070c1ba070804d10fc76e0ba42fb1e280221a5876a) (ReplayFast.packedGroup 6 0x3058aee39b88a13eece0e37f4f9706a820d099d38630089d639d96aa24c80024a496a651d9382285969e25189c609d96920358af609988a93d7c43a2894f03272843a3b4833225e8775324c652553457b324857a2234eeb2358b3a1c14e9f2ba82ed39bdb5222a4cab01c8119302cdfa3ba8f01300c0020e64bb32348cb60bd4b6b24f8282310826a28a82ee1a28b4323486fd1f4cd4e5aa47032da87d21d743fb1b687d906fc2b217c82f503fc6c61f1406f2aa8ccd000c0021fa8c0267080fe5a58c0251d89ca4e1838654f82aa00087ea00890ea43c96a620687f65a4969a25181121b68b422c896aa24c806e2758c0a5a788b22ec82f217c965e3178a3239682da0fe81ca02c406f06f806d03fcc0200087ea2748a224e18c020e1953e0aa89d200087ea00896a632a969a1d38e6e5a4892e39d96aa2bd8e9e02d822608b80fe6d887aa1e988e21b08aae1a287021ae8ec622c8c2a0bb4e9f00087ea30089d239d96aa30295ed39dc94a2854e6f3e98c0132ad6a630080022008fa65a44c0b4e18932300838654f82aa51d80021fa80222718caa09d8bb20bb4c0357c96a200080225a9882e20296925a681122548b222d0472709d969e13ac9da1e140eb1a399f61dc8eda3c1401b27084e9000c00203a801a218969621996925a988565a6938624b87265aa8af630286c651d89ca30084eb1a384ea67d4e5734d96ad302c26a27599ba51d4c035a7875b24d8d99139c6fa13987711c9c0ea00085411bbc6c639540eb5a88f5e03a41bb0b3804d03ad6a203a81b916ac9a61f941bb4e1801a5aa81ba3ce947626f826710e8759092c65e17241bb4d889b226d969e24f936226e96963108a2a5a9878e3508fba34340eb5aa938609a8e6e51d40cf36d8fd61f3401b00689d60008a22006c0ce006969e4e196a22498266000802269f80ea5aa85f259794763d48f363cf9b822cf81ba54f82aa09280b60bb41bb0a690ea43c81b903ac0ce0009a7e006969e4e196a2249802243a90f251d8f523cf8b3e16a99b60bb80ea0a882aa54f85a239645ab4e196a20008266006969e03394763d48f3e3af8f366e08926279802202d82e6092953e277893e3148c0a5a4994628a868a16a8e161be8c66181caee33345ab5a48c5224f86ee3e58fce6a840cf5a88f5e09a801a5a782825aa401b5a893862499676006826626d8a0a3ce9b523db401b5a896aa006967626d9386249800200899b628281123ce8f3e5a49b523af8b3e22882ee30588d2033401b5aa96765a889b621e938624989e6099800200880b60b98a0a69f8f363ce9b5222899f61a28a8e1c996921ba8e16300801a16a85866a5401b008840a30886060068e75092c3123a7834a05881aa09259cb1d387d5670c9d628856774e1827651d4f0f25e87c5099c0026a7414f0b38265000c14e51d938600096aa24c99c217c965e59d8a0e0e188622198856284953e5a596925a9969a0c48af61b18f0e37c8dfa3af86fa1a2868e5a799c73178a29670c14e51d938600096aa24c9676283838621888662158a1254f96965a496a65a683120aa873a1b18af25a788b20bc8dca6e08bda0d387c21888baa2ed96ae66cccee34a48b309a88b12bcc9ca09d8d9e1a38af166bcd7a3c6414f51d938600096aa24c99ae0538386275953e0c482aa66c85f25978f0e37c8dfa2cf82ee09a99bb09d969e24d88b166cc14e51d99ae57b838654f83124e189c609d843d053d4764e196a226f8f523ce843a053875b2899671053d38600096aa5a8814e17c965e51d8f523cf8ebe0e499ae24c802243a90f209a82765a789de3178a3222e88e224e868a5a486fe1c286c63e58cb65a69bb667e81d21f6859a03a80fe1d68576013414f4e194763d48f3e2cf8ebe26f99ae00096aa24c802205382ea234826a09d969e31789de22e99de1a281121bf969166bd47600096aa59d838654f95ee32ad3860aa831227c80b624c802221e89c609d8bb236785f2597968e5a48f0e37c8df62e69b5267d88a21ba8caa36e4f0f1888f0e39496ad669cc9a349568f275967f2518a153c3c64659c4bb30c48dca3739b8210e8bb106ec1ba3c34c2f2a886b506ec2d61968c9a30b8f2e06e8e592f7cbde1f0567700095f157fc4ce0bb55ef4e0969d553c3f21774c2f0fe8c2d4e0c9ce24d8a153eccaf61c24f6f32c88a13bfc6223944a3f33b8d21030c73a1f0400300880c20009382000824608f8a3e03094764e189263d48f3e3af8b3e3bf893e008826a1e189da31488b61a28fc25a49bb61c28aee1184f5326f9361000c0c224f8f5251d80c23ec8a3e4e189264d88f3e3af8b3e0008eff3db82ed000d38651d80c23ec93623cf8ebe2498a3e24f802209a878626189da31488b61a28c0a5a49bb61bf859a1b086c6000969a08987d9302c1122c88efe1cb4a3f030802228f8c0a4e0d6a2273886221990ef31090e724f812a3f3ca2a28c8b1a3eb4be72f995f63eeccee5ab4c0b0308c0a24f80223108fc204a8b1a)) (q (ReplayFast.packedGroup 6 0x3cf8f51072c6e207287d90b3c3220b3836d053c322053401f05c801d3e0c9a234a4e4f0ac8e4d06ec2d206e4bdf206873a1b18f8103ac81a1ce8bde03a5b972749b95049c27624783120495baf2158a214f9c91a24a93e550ec2b20aa94396e9c1ce0dd530b27b89ea4c24e1f27a8e1d6e8ccae1be4eeb27a86c63ba44d327182b21345b9b0c48df16e5c8622885b9324c80d606f5b8f1b19b75298ca622e95b8b1ce974d049c2be049937d395c6c63955b6f23a8a1d6d7c2aa0498df1033c6c60334e570358e552b6c2be0ac93592b5cada2b58909674c9b622856af0ac82f15aac68e67d4e4f0aa9569111c44639356a71db82ed5a7c5ae51d569b18080d20ba569707a9b355a4c94a63945470aa831224782762718c022288efa3c29b8237b85460d24eb33a18ddd007c17a05986923ac801d371cdc602e801d59ccfba1f255ff2618a1557cc68626b4f233c8801d54fc0da085547726d8a094a4c9060de4b132c48b1e29d447306c84720f24be72c88cd12f8c1b20d247d30c795f1000c7d2000894e36696a61f480020e2929251d8be65a5817a0e0953e253882a2f8969257f96aa34d892a2bd96ae59c9b892f3cbce2f08a751adcaae1ad567333b89ca0c4868e3ca826a5978df63ae86fa1c288d202d834e0c186222418d25597c43a0ce55ff2f887d22758be651d82fa43b8be25a487d22f980020e294760be92925a5817a067838254f894e5a7868e2be8c466398b1a59c960659786ae18f866269a4be300087d225389d62858be60e294760be92925a5882a05e89ca0e0953e0c4884e045969a1ce81b22f882a22349b5a1f1826a57f8ee52f8c82a1ce81b20d28df637f8ed2383877e2f883c92f9c0021f494760e0953e0c489f20e2929225389d23e98a165a496a61fa88465a686c606c8be65aa892a34d96ae33b9b463198c9a6d7965d2f9c0021f494760be838254f838a4a4894e2748a16211969a06c8fa65a486c61fa96a60c499d21f28ef22e68be60d4834a59786220a88c8a5535b5f0af8c0a0d28db637f896e38387c56d1cd223498baa1889b461f255f70c495f56d3c3120d35b473bc8b9a0d45b271a287ad6c8cdde6e08bda380ce020d25b0f6e083516bcc13e06547d71b687d56a7db1a6a5ccf63435a7f25d877d691c3120cd59fb1ce8e8567bc9060c059d706c83515a8c6c603041e30de81db07681e201347d35a896a667587d1677c5ae28259d75a896a635096ae5498001674cbaa2ed96ae673ccee670cc8234859bb33699b72df8d0d1d2c74a00759472c68a752aecaba6f456770459b594e1c8262824fa30b08309380c8d21f14b5b1a28fa92c0c63e0c7937d25ecbb61f283ca234847325e8349115c62234942672f48bc611c40af2d68ba5008c0ae1154003008826600092925a98b0220d882a5a48e025a54b0300882662758fa2099802215096aa27596765a99386000929251d969e09d99465a480d62bd84f65a58a22211969a1b187063ae8ec66d48c2a2c0594709980222758a0d57fc43a0cc478723f87e5008d6a25a987d2008969e277938651d80024a496a25a9883a3d48f3e3ce8926310893e1e18a2a1a28f025a58a2e5a480d657f4f0305e8f01335ccee32686563494a130ac85f2367476b196836d008d6a25a987d24e196a2249947609d89be00092925a9883a3d48f3a6d499f61a288a23058f3e2cf8ebe1da93860088faa33580b659782b20bb476b5a480d62848aee1da5677099938624989325a885425aa44f71a389c213d99f557fcebe2cf8b6957cc64637c55ef02186b53e8c9362874e570aa81b20bb8d5f2cf8c092ecc6c606c8bb23024c0357f88a12eccebe1c14a131c287062258d5d283c94628748b324b8c1622e868a1c28bb21bf48ab23482f51c9cc9a1968d31099c2661fa80024a493865a98c022838a121c9969639596aa24c8fa25a79476272817a22c834237a843a3b695ee5a6884e5a480d62bd88a957bdb3e1a299c53e8d38639596aa24c87265a580024a489c251d817a09d834237984de67d88a21a38c165a487265a58266300884e5a6873a4e1947609d80024a4817a2708e565aa8a0e1fa8fa233b8d0e2df834243cc77e43aceda37a4fcf33b865e3494e571c982663008a122838022395969e0a08c4228a808a3dbc12a39bcb222c686b5395c0024a487265a5947605e89ca4e18276395876a37983411dad38624784de1da88a1395cc0251d938609d891e00092921c9969605e96a609987ea0088aee2c89692035868e3c088a91c9c2663008a1228396a61fa80024a4938621688465a4969a035892e1b187265aa8af61c18eba3b19b5230a94762c0969e3178a2a1e38d0e33b8e552c0c2762718f6e0ba47270998c022848a0e43a90f21c9969e3108a2a1e386a63438cf63218b011c9d38630094761c982662169692211969a1b189ea24b80024a480d621e8e6e3198c8a59782b23a74e6f300947627193861c98266216969200092920358a125a9892e3328cd2) (ReplayFast.packedGroup 6 0x27d878a019839608b81f201c995e19c995901cc08601c98da647805701580e101cc48a19c9975019c07264b401301d806227f8a0226088de0048082160858a1618a326f8994219885c6167992a64b993201980860e78e0a6e783a2025809e63480aa644408729e8a962a48a8a66599a202186bd020c01201d806223d89fe27d88fa28083920898082650821e19885da0fc84e21e283da64e99362ac8492653422727d8a020e4994227d8a020e488f627f88fa087866217683f2138878a2d3807364e848a64d401301d8062264898e23d89fe27d8a0226088de10282261638596161807e223839264f822a0878662103842210983b20ff840201c87161c68a2a0a7803e01280126c687a108ad98208a4227102806227f89f62808392089993e17e85f608e9436352942508ec8f62378c46333859a2a980820f6422701d8582089422b658997e10a9bea638422727f8a02650992e64f866210485c664c407701888f627d88fa280862265485de17583f2161947604f807617d839264f413f27d88fa28088de65b830101dc9fe01d863a18a93c101dc9fe280934a18b935d018c06208a84be08a822604f8062295807627d88fa28088de1638392589839508ac22601889f6280823a08a98f108ec22627d8a0208a822604f8062648823a19a992508ec4322cc9915089dbf204fc06208e813e644994264f84d619c993904fc9f6280822604f822b08a839504fc22608e806204f9925089c23a018822612fd92219c991d089c9f6280854a65f839608984bd152c9f6280854a0898395152c54a12fc9fe280866213e85c6160840e114878908ec062637823a27d8a020e5822a19a992110cc49612f991901dc07610c9916656848e13b995510cc4a2125991e13b997101dd8f264098fa12284ee63f406310c8d960188a0227f80764a5866223d88fa0fc85da1608e1a114529727f89f628088de19898e64a58d3e35296494a5c9fe27d964e3559659365c43204f8061038c0e20e74077018813e01d4b3327d88fa28088de1638d9501dc06201d840a27f89f628088de0e5839219898e64a5840e1088ade1718d76043859a2a78b314a5c8fa237858e112830501dc40a26489f623e8a0226088de10985921638d0e2ac83920f680760c14f330c78df1386c9f628083960428391112caa61124d7727d8a020bf8391112c44a01d83d904fc9f623e8a02237839204f8d760874d970e4813e0c1421f23d89fe23e8a020874063018990e19a9909018c062295c23a65f854b19c998508ec66e19a9979038c0920388e19018d96627d88fa28088de07c823a3cc8062365854a23d88fa1618a55365cf3227d8a0266198e210a80924a599922a4839e0e48e1a0b880e336580e14a5c9f623e8a0223785961524f3323d89f623e8a0223783920c1858e1619962295c5d665444c72958ba510cd8f610c929627f88fa28088de64f866a65098d613186626398552290878a03e8f314a5d29664e4133123813110cd8f64a5993a6fc843207d98d211384c765288f627f89f6237993e3348cba131444f11385556fcd8f64a5993a6359942637c66a64f58d723d89fe23e8a0219884be1329936125992e16085d94a5c67264f443327f89f64a88d4a4a544231088432656842a636443310c841e635442365e995e10898dd6fbcc3a29d5983661841e658596f0e5822e0c1596b565868e562595327f8a026609952588952b54a95a5654d98227f8a025559732105c6465c0440f103997a656841265a440f1039952107996d103c416103995d6fac13e6505be73af99bd6f8c9f628083913a9cea61f3598f6599941660ca02660955318e863618b9551660c9fe28099825c4862a55b598327f8a021898632561596727d8a020e5547727f8a0251d89fe280996654b864658f596727f8a0218a862e54e5627089830513ec8f627f88fa280866213e85d9588c64a190957154ac63e5e7421f19884ca176413f27d8a0208e839502ac9fa280813e08780a92b2c09e2b25477588952a18e96252b2caca0fa4b4f27d8a020e4992d152c3060e4442f3cd81ef244947502ac0aa07b442710b998e65e842665744472568cd110bc446660842e65644471078436659413304c8b4e152844611e5bdf253838a2dd5bdb1b187fe1f15bd747691d60135bcf24f89de3108a2959ecbaa1f954731c58aa201e86b922fc8a26d285d101bca9a01b45af22f88d228285ae0d3411f2ac8ba501cc0720474e2716e8cee389528f4a3947205e96795a7c9125a75b7b05e821952ac84628552bb52a818605d92b952ad25a05f94a9597d65e37d4c572778c566de8a296f2cdce10e832d6f1db420ce4b730568b7205589ad25ac33a51682110d0c9ca061833d0cbc32e25a83416f0c96e1f0538b37f8e0e37e89f26f0470b24c8af603582f64e287096f0c1b21b18db625b87c5235c9320bc47332698379052c93a05241c30b381c10b4ce0e23541c307082ce0dd83720b487316eecd26389ce2634a5bb3)))) (q (q (ReplayFast.packedGroup 6 0x300c91e300483f016883d006c7f600647871e18d2d69fcbaa2ff48cf23387cd693cc4228b5a4724f8c4235959ff4b88d5a4ca59f367c8d4a356932d67cd2e635092dd643d816356989d10bc80e67c842d0f2c1b264383c967cc80e3c359ef2f599793c7cf1e30859d702d8fa9654d842350983964fd95264f97e5654c82e65459970349995668c05a66b4a3724f8a35665c5ee0bd4f0f2f69b8206c83570d583522348f0d071c85207155f322195f1664c526084598f0bf845d65fd97e4b2883a5f959870b28071660c0f21a5597f20c882e4b7597b075884a1d387dd65dc53e14996650fdc83a203974d02cc3f602c478b14985321e248af1bf80b60c146ab1aa88ad25ec1b225e59731cf99ad65bc1b211cc47223487c9659cbd6210c74e21087d5658c0d6085595f02d86954e1c9ba4e1595b1ce8e0306c8e0164fc82e64f59570ff80b1654c80a5f6450f2ea850d3e5cbaa2ed8f96603594f2ed94c5228c276228594b5e3863e5c859473359715650ca3222e893a6ed593f1ff98112c9c47e2c99b1e343593b25887c164dc0de2a4593330599b564bc63218e94a164ac2be18c835532fc63a32f59273178bbd648c3ee23985b9647c9ca0f1591b6e085110b6c1aa6cd41c71b687e103bc0ee0b681c5645c6c61fb86fd139c73a1395913058833d0fec3fa603407f01f829d643cef22e68349095c2f602d825531ec84a31e4e67399861d642d9da0ce590305e868e3ca528725883393c7cf1e3e651a327281860ce4d1b15686192d3d1a20d447ab1d3884a1ea45373468b4e14d9285104c31e10458ff05d83393c1c68e3c196a163ec16209456a31fb96a163dc3f2326865617758f31ce90ea1dd58e317f9b5d1a9c6a610758df6c38e89636c1b21ce9b220ce50f305e90f21c558d318c9709105c64a1054f073c198d1635cdb23c258d324689c222656ab1ce928d5a7db06596caae1ab4a7711f8a75589cc5a6fb562324a89c21a3889a32d86f9580c81a580534b20a817e4d2928d44bc94644b55531fe9b3d139c6c613947c71fe87c552ac8f23484bbf24d8bbd51dc9461b6884e1c848a71a088a54f9c81e086534b08492bb36c8edd4a5cda2085464f207864d1c2c82a1a387094a3c82a05f8b8e1df51a36e18211232c9f22324b333268d21232c73a06c87fa2cc834a2328eca37d512f2138a152c9ca9a2c951031ce8a7941ac63a18c9771419d80e1ce87f61df4fdf3168c3a1994f972149b313c1ce0e3c14f571ce8bda3a188ca0304f4b3d2979218e97c53d2c62a19198352b5ca4e2968b292aeca4e2968b251c4cad62c943d31c4870e0f4408f0238ab901ec6b21ab9bb601e8aa21184a6b36d8f15298ca5229a8ba5292ca4a298478305689ad1dec77a25887813bec4621148ade6c74c2f1c38c2d39dc1b21f14e1b507868e4fc48df23789ad2aacaaa2ab88b9008c46200881192a9cb7e2a94d9702d8f95363c1b26d148771f787e61b6887535dc0d622c4cbf18c862a5c4476b554876a5614b4f34685261e24b331ce81b20d28fba1f1453714d852a1e24aa72599a7d2a4c62a0aa8f323f78145131c68222189090f4c3d2118412f04b8a9a13141c707183fe2a446df693889667f42c723999ed02cc2c602c40631b78061108c3ba0ec85d90c2c2ca10883092a4c6de02c476b18a87692a2c72e1c88aa26f44a7b21e89c23b24a5741a90660134a1b1958c9a0b2954d26dcd9a2398fcd0dcc3720dd898a6db499307583fb21483f9263ccee3499bba2398c55260c62e18994a123ec2d619483751f8c1d62f587e123dc85628688e223a87da269836921fc9c25aa476b189862e55b471b4ae928d1c5c9ca67c44f724584f5113ca9a3d5443324c8431090c242113470318d962106fc93206f46bf26f9a45098c87e098460f21f8d8d109c9fe10945c727494a9168c9324f9454b252960513ec2d61da44e32758e75054c9ae054870112fc73a3d2443331b85f232f40e70df82c20c285a2039442b1ce9bd9109c8861a0895a3208909108c8e6176441f24d89ce28a422b3268229104c646675440f19f868204389561c843db26d9bc607b413f29d867e02a813e3568d4246e91ca6f385ca5499192188902641e83da19790bd0f6c9b60e8c2760f14303452829725698e508ec316020422f25688861a08c8a08ac2ca24242275a7834d088c67e6f3421f0b585dd04fca7602a92164688d46487915a172862219f9bce47b91a2423910214a80e244b952640e85e639c8afd03ac95a58140e319585c902acd5235391a1027c5fe235401b1b189ca24b868e09d99f60068efa2f680e9021cb0e6514083247860d01dc94e0fb40730fc85d9019c4fe11740630fd80b1015c07e1e79bce0a74013018807600482e204f858e16582960199986658998e08a808607c994208b822263880566494067018801204f8586163821e019842235d993e64b841e64e406728089fe19888fa23d8062004813e16185da0fc84e213e821e0a5859616382e2) (ReplayFast.packedGroup 6 0x1718a163c9cc2e04a4d7752683161078bbe09a89ce44d913e174974213886a6242c78e3438cf632181f9193c0a64e986c21b6973624b864d062cdea3b68de63af80a64e9949a1cb974228b973624b80d620181891cbc9ca05e955113dc51e275851e5d7972a30592aa1cb977625280a64e9891e526827628587ea24285f604a96162bb8b225cd80d613d9742211974e66f8eba10e8cc32bf9709242c94a52680a64e9890a5de8cc25cd80d62b49709330c94a285949a02993a63e9884e5d0974e1ce970a2cac9ee271887a0c58afe3388eb1242c0a64e9949a3208cc25c28ad203580d25cd8b22585472f147975e5ca80a64e9891e52682762718c164aa85fe5c283162bf8ad234f8de602d80d65de84de5cd8cee67d89463e98d0e1a28a165d08b7e51d87ea6e290f1147c51e5d792aa5da8e3e1cb970922cccb25dd472f52680a64e9827626f89261cb8a090b9c8b209a82ea0bb8cb60b9460b5d08a2e5cd451f5da92aa38f949a02993a626f89262828f3e2cf8ebe3ce843a5c28c1652680a64e98316289871609a974228b8a36276973635d97750a4c94e2758a163109bce0a0829263a812a3218c2e2a8878e6a542b70e28541029d72a029977a242976a5888b2a5ca80a6242976a0e086625598f2652692aa5c2977a338862e0c587ea0b88d865d789c634f9776311966665d896a05d81b20ce974e3778dea10e88462139b8239e8dae3a3819e5cd834e186851e19d9a720ad86092cac90a2ca9769588c38a2db4f275ca80a65de8f26352976938fce3e20c9735039c95a0394f272538c01147c51e67941030408305250cc522504e3f20983f66cd974135accca30f8b2d099c26a17440a75ca82665da8d565dd824a029426702981670e08075029c2665da80a64c692a9029c2665da894e02987ea30040a7526972a559930e099976a25383120298f865d089ca05e833a1fe8dde5d39b822f5835206a95fe1f740a7526972a5c295664c382665da8312344913a44c962205c817605e81665d0885a21197365d386c606c8f0e6c18dde37d8dfe38e8e0e1f28e762d28976258861e1868a2611e825a38d8e3e35b8f2602f82ba35a80a5588d6665ca970a559930e099976a2539622361975d588ccee149949a0c489c60ce896a3778de610e81b26e08ebe1378e8e5d3851219d85c62f5884e23497426709736588977525ad49a599997605d89691fec31205e87fa63658d33e997414c6c38a01d42674c6972a44d913e35597762568265115ccee11555ef04283054c6cc824c5c9a65dd53132de96253d7c6760f9812134ccd4a5de4b6f1508d3e5dd475f2db875d269cd565ca490b5ca8d5635297765499779229cd565dd469f269898a217869e3d7432752689be0c98322269899e0c3898a28091362a1974e34c8a0a1fa87f25d0833637984de5ca8d5635297765de89526938c825d7890a67d88a61a28f5f06487a534cd70a526872f3d78f39173c9521cb43b30ee83b2173490319781ea34c89a226a87e6240837921cc55a223486f21b8a2e21c528318c862a5c3453731b82be18f892a06c831e0d6d38a0d6452314d8002148963614b9281148c51e14892dd4c3c62a634422b27f82293ffcffe6a252d71279aa93ffda921259a093fec26a6574c032758a15181c6c627a892e21e82762718c020bb8c163728dd63858b3a319860666f4e4b21e8afe37b8db92cac9d639244072cb8b2a32284053abc19e27881410f5cb1e0f584593a6c8c66468ddd265ca862658ead182c60a6ef856d03ad2d603a930e356931103acffa3a6931a4c48d524c5854203a838d3fed3123fe8d524c54ffb092931a3a6cd464c44c4f2528ae5099ca3e0999605222c88a24240eb03a8ffe3fe8aab320826628f42f30ac85f20bc4a9b3138a9a04a436f0b5836e3a683791e7caaa22e8a321e7893a57b46bb2a886b9632c70e1ab5897604989635298a134ed8ca6db8d3a3538d3660d456f301856d2a0ca820e75b9f18e83c55abc5e65ab567f219967d6e1c38a3924e0724b8e05656c9ba2099361654cbda6e0831265658f32728bbe107826a1a298f20cb48f721588f5370cc0637047571d587e5632d9526e18d4635698c96e1d8c235298cd34edb6e60f8d3a60b5b6f34f8d5235598c5654d95260c5b3f0eb83b2114599f1df90ea0cf4b370e18b35662d98a32c999d4a4c31e0af863e0d64e5b3968bbd397c1524a442e724b88d20b98705250c9423975b2331d85c1380cbda6e08e016c7c9de33b8d0d386ce1a500596320c996123dc1d223d8386261898a1f689020da4e6b07c997e5f8883660b40e739a83220395b0f09d9b5d6c1c31e18a835165bd82a350982154fd732350972934bcc9a2f5865634b4f673528cbf35698b9312cbda6e0996d14cc53254f447306c9b822f68f0e1888d2e2ea847103dcc4a24f8f65018c0f6018476b32f876923dc38623d444f254844d674c912674487f245887d2dac9de2da48bf27188bd4e2c8064e24af32478af1)) (q (ReplayFast.packedGroup 6 0x1d69b965d797425c2887e6d28afd027d30e526831202993a605b976a2758006027977a59f973624b98e25dd81ff3118549027d49a02993a605b976a00181fe55982aa0c4863a0d38df637e843a2cf809e5dd84e22189742272826507fc16e5da80060e18b6d05bd72a05b975e352977a355827e5dd416f05b8202373416f526816e37981fd05bc0a64e9892652689be00184de67499f61a2816e5d382e636782ee02d83265cd86da214872225488b10c9d49a26f80a64e9892667d868a001887e1bc97423d489e2212874e3ce87a610e81620d283310b9c9fa52689be02993a624999f61a2800644d913e0aa956607482e65cd887e5d089e2212874e1f787da07287a61e88ae223b81920638ba233d8c2626b42e700180a64e982aa55981d20a889262149b320c9837a5ca8d4a5de8d1e2658952229416f5ca8d3213799d2305816e3ce820310e949a07fc9be099416f33b949a26f80a64e9913644f8f521fc97422788d0e2e88b9e3848d2618883a23f39565001d2aa00187ea05b93825da8e3e20c88260fd97365d0874e1b6869a24e89da1c887a63da9af105bc16e5d741f7269976905bc0a64e9891e07d401f27188a1001c2025dd92aa52681fe5d0801e00180a64e9816e0b9975e24788be0d2c3165c242e700782025dd894a07f89ce4e082af3148a3228a829a3c9416f25280a64e9949a09a82765d789ce05b42034aa949a02993a608080d65cd82ae09a82761e6975d0abd2aa02993a608080d65cd893252681fe5d0817a272801e001832e37984de228975e4e0884e3179621080d72a02993a617f949a07f9742272801e08082ea373843a099ca265c2420302993a6526826a09d99265d741ff5ca801e02993a64aa8fa65cd80d607f975e24d85c65d382025dd85fe09981de0ba426702993a65cd86c64aa80d624b801e3758b3a1bf868a083cc5e107420724b8c520628a2a09a868a376420307f975e0078c5255441ff02993a60078fa65cd892e07dc00652689c62288f0a37b8cc1079cf821e141df09a9925062cc5228d401f02993a6526976a26f8f523ce843a4aa970a0c5833a05d9665001d49a02993a64aa8c1600795660aa831207f80060359736062976a26f8f523cd8f3a6e0843a0d281f607783325d7826a24e89de28c418b4aa80a64e98006035973602d81fe007956630598d2526831202993a605e818a5d782762478f2a077868a3779476654974d062d49a05e89ca0c480a64e982aa1078bbe1a2826a3c085d237d8dea062834a3b6974e06a87761cd9b2d001c1fe526801e559831202993a60aa8c164aa82025d780065d089ca05e81e61078bbe1a2826a3c085d237d8eba3738dea062834a0bb8eda5d381aa24b877619397361cd9b29079d2aa52680065d0817a27281fe00795660c480a64e9976a6f18f51001d2aa007956607f82025d780a64e982aa305949a28b973624b80060bb826a2ef81e65da8ebe6ec40074aa801e55981fe080975e3058a2e526831202993a60aa8dca2cf9b823cf8be20d28f525d381aa5da9b622118bbe1b88caa0014203526831202993a60aa89c609d891e0bb8dca3738b3e6e0843a6d48f3e2f881de17499f63d4974e05897421a2976a1d389d221187a507fd49a00795660c480a64e982aa30592aa08082065d7827624782ee3728dce6e0843a0d281fe07742074aa8c161fa820e4e09769080d49a0c480a64e982aa035820608097360d28df610e81de5d7820e28b976a5d082662ef41df27182760cc401f4aa80a64e981de00780b603580d258597361fa82ae5a397690abd7361fa83f61b693162c885cd007c01e5ca420b254960505ccc82331401f07787ea02993a605c975e247949a09d89c613d81aa4aa913a44c970a2898ad23798dea17f8b3e1378dae5dd82ee67d84e20a982ae2a3976a20c801e19c8209077c4f605c975e5ca81aa4aa970a52689c60c5896905cc4f606a81de07a8171083c832209860905cc0a64e9976a2498c1652692aa44e91325d383f621b8f523cd8f3e3d18bda3af8b3e36c851e09a842a5d08a2e27697360359bda1b199be658820e0ba82ee0b987461f2843629f8abe2c181720a982ae3c8442b02993a65268f523d18db23ce8ed23cd8bda05e873a1cb87c610a820e1a286c25cd80b624e8721147c0a64e9949a0fd8f523cf8b3e3af8f3a3b48f362f6974e2498c1607997421cb842a1a2973624e88b5079cc1602993a628b89da28d97365dd80d60b941df305841e2ef826a1a284f652692aa077832e06281ea5d341df305841e1a284f64aa913644f851e062974e07781e6396451f30592aa526817a5d08a2e5cd8bbe09a84f602993a65c283160cd89625ca8d7614785fe5dd451f4aa80a64e980d606a82ea3728bda07a974e20180fd13dcc164aa851e13d95526369775376cdda0ba58db1078bbe02289ce24d949a5ca8d3e5de9b1e285878e1ad87ea5d0884e05e962363c974d554d2aa5c2841e2ef808a1a289ce24d8d76062974e) (ReplayFast.packedGroup 6 0x64f0b0864d181ccee2c9416f30e816d007c01e0298a8e3c742fb09d8abd0abcc522ef41273b3877d001c0020498ca200196b1049c8a60498995081c5661f341270ab81262528002351947e15084e22758f9e0e187ea4e4929a2f996c23e985c65ad96ce1b180d60be966617982b218182065b742fb0ab8002351947e23e82f92f9c1260ab800235189d6138947e0be87622f98c426f3812a1c390e52f9c2ae0008d460498f9e4e4947e0be96de23e966617982b267a8af23058fc25ad48fb0b58c8a32448a726582ae22988fa5514bb306c8265229c8a60ab88fa2f982ae27b812625293925b082aa2748fa61718a165ad96ce1fa886224b86c64a680d606c8bb23028aee3348c66309d38a36d89722f84be70ab81262528be60008d46441910a4a696c251f82923e985c60c496de5ad96ce24581b209982965994be70ad8125229c76222980020ab8126351929a27582b659f947e4e488520be90ee5b748a722982e207c81260e38541229c2ae0498be6309884e00081f21d88d462294be72f98c4a5ad4c2713881252f9c1f21d8819e2f9817a3098c4b23e82ad309d392441910a1d882ae049894a001800218e82920be96de1a38afa6398b1a19886ae69a4be70ab8002351947d2afc92e345499700196fe5bd88fb3518001214c9c609d9b9d1f5c1b220186c60aa8d5e381400700180011afc92e0358bb119bcc6e2659929001cd120ab86be51f8d120ab86be33b812627580066e1866e0028386599875a214466f34482ae1af866d001cd120ab87d61af81262af939217f8006551838e1d699225b7862223e40072af8d120ab86be33b800a001910a441865e26388512afc12634482ae1af8f9e19bd5461f5866e335809e0b9968519bc1262758be66e1866e55193920e896de24d8abd304c9c63984be74a68cd60499546027831231b8e7e0af8df637e843a2cf87165b08fa65ad892a6e4938a4e496ce25385c52dbc9ca05e83125978e7d265c2be4e247d75bd86bf33b812635494821af954a3e7800a4e5966a179899624d87d65b8499735486be5528cee520911244389965b88c561979bb9265c1263e7939633b800a59a85e61f546bf354948204983461af8abe5b88996188863239496692afc9d628583ee3178a3a36199260a68a2a0e3878e21986b5265c1262758d521af8a161fa83ee33b83a24e5838a4a789963359669265c3120498e7e0af8df610e87165b18fa617196ba5b489164e286c606c8c666d146bf04988e624d894e16e96e24e586220e842af04982ae1af854a418905e2aa46bf52182af2be86be04982ae5b2894a27482fa445911a2c68b0e33d8c463328d0e31f9b190abc12607f96fa1d881260ab86be4a884e227582fa0ad8856219939a5b596be00690ee5b946bf07f81250abc0021d8812625281f214f882a0ab8c8233484e20be99ce2c8842b2f588690abc762049894a13889d60be86be4e6842a0ab96e510ac00226596be2c8842a04a966e3058a7f17984d1265c276035887e6359b791afc2fa445911a1d881f2067817a00081263e782925b982962be876a2c68b2219896be1ab868e69a43a70c480810d3c3121af83c20d341a71b982ed049c12600081a63a096f1069c0023bb81270008a7e06989963558d5a5bd85ca320910a3448aaa0e9865663a8125069c1a629f8d6200041a729f8c822af81a65b78d5a0004abf31090fa43d8aa929fca7e5bb8c822af81fa5b64abf29f96ee33b8abe00296620009682549938e51e8b0717982b22b8cafe1b98d9d2afd5422af8c82172952631186224e3947a06983a25b64abf5bb8a7f5ba8d520004a3b3179b1d0b7c03a01282de1314a370ac85e627ec4f638149a72318a090f9c6760f99b15265d10635690fd25ac2b238148fb0c4891e6c348ef0ac999522fc042012832a57c48b7637867522cc1b231292950e8c9c60e848a751f929a5b096ce228c9ca1fe4897035860521bc6e65ab48535bd93925a196de51f8a121b98afd1f7c3126d747d70ac8d9e373843a2bf96891f1c7f23d4478726e8a09153c7fe07b41274e49666049947d0e9d54619796f904dc3a604d8092153472732b869b1a6817605f94ed1b8c58e650469b4be818649a46931a49a061229a011a4c4a21239a8501ac89601a8dc119ec67a356987919ec4fa1509885193c10a3bd460f06c831205d8526084860b3688da6380843a4a145cf0e18349147c1da3cb44fb354988113dcf7e19d4437251884e57f87d50d5cee637d835510ac9523228be50fdc0c6371435b13e89aa1c9434b07388f9049c63217981250ccc9c609d862a0f14327322895a35a8c110b9c62a17a856a2c042670af8c761928359080c6c620187c907dc67a2a386923a88eaa36f8c2228e8c06183854d05bccf215e40a709d99f5027c09e09a949a02993a609d975e0a0977664981f5027d72a05b976a275800602993a6526967e5cd809e5598386))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,32812),(1,44),(2,34291150495),(3,8142874722520726),(4,114241),(5,150287),(6,2038623142391593497),(7,215649430980113407581558491593241),(8,2143431396337335214212),(13,17131724417160),(20,32140284620),(21,4493938032979027085),(24,13835337014407),(25,8425033529643656),(26,8050397439509),(27,17144229513944),(28,16929599869590),(29,34284585113),(30,7473132551364777),(31,14588969297037),(32,7982875423769),(33,4494115958587740834),(35,28507736741),(39,47767606),(41,6128138514196347417),(42,30115951217),(43,32140282060),(44,6978139837763719),(48,11759150178277958),(51,157513921144741622433232223254),(56,66974391),(57,8774262013637265),(58,28491950096),(59,27025810055),(61,17141943347917),(62,13834129845393),(63,11757088458445326),(64,7611458537465989),(71,31871047845),(72,19662509981209),(73,7425738431041672204),(74,65399016),(75,17074301016232),(76,2021521471400058893),(77,7009926146103710212),(79,4367733418503521393),(80,8811378329066123),(81,9859947972275208),(82,28642218644),(83,23932512403),(84,2310156276534588028047),(85,61429403),(86,104107),(89,34284584601),(91,124599),(92,17556950848169),(98,33476156052),(103,53551245),(105,10033596720490504),(110,6836922120737924),(111,19257708261896),(112,3501489495608205956),(113,34279887505),(114,14321487258247),(118,6836922119429764),(119,59091477),(120,1792762621682012202116),(121,17555464748174),(123,47270111824),(125,264453986200507045062829318605828),(126,65400021),(127,66974433),(128,11759150042456590),(129,14539889451785278),(130,34290919625),(131,59091652),(135,16930540702879),(136,65383107),(137,1750392832935080982),(138,8986886527348377),(139,17140997254809),(142,7982883289625),(144,31327609481),(146,66974367),(149,677982337413522838503043606),(152,14816060118673427),(153,600553625773413312766478),(159,66974421),(160,65383060),(164,8776399171699865),(165,65367705),(171,33479305876),(173,33479275153),(177,33193800340),(179,25543392915),(180,6038981728046451734),(182,27836912143),(183,4439367833563511960),(185,4261783722024991),(186,19248976242696),(188,9859951067148820),(190,5047027274703186961),(192,8953967872900150),(194,6450994481279624),(198,25549431977),(201,8776741021372569),(203,38125447180),(204,2995146320525849),(208,9997659120350228),(210,24603868817),(211,3417148868537364),(212,19662099985422),(213,14642206966562318),(214,17555458441375),(218,11016497343630),(219,7894380652082328),(220,15487425658510),(221,13078217174158),(222,13078081645710),(231,20079519484420),(232,5849485163033),(233,7982875949593),(236,49901219),(240,147229),(241,3241227008094740),(242,1016014860589587770385),(243,3241436388276756),(244,3826420063579496617),(245,15763782323336),(246,3418735993173004),(248,7927568107846684),(249,1173121189871107613),(250,20217226874374),(251,34284613792),(253,141381939357200257403511378953),(254,2069681326796583246912),(257,1102436881185352412123286),(259,14320680120977),(260,10071468409634321),(261,12524007226911),(263,32808217284),(264,33065617046),(265,17556937978518),(266,8988466942677136),(267,3418735867608593),(268,13237654558633497),(269,32002907849),(270,213789),(271,1659296984070367240),(273,33484820633),(274,61164169),(275,17143019446473),(277,66972735),(284,7448935515048132113),(285,4902736579635454472),(286,20492642702858),(287,34291176167),(289,61429386),(302,23445697213460),(303,1016519721563463126084),(304,4087445892379668),(305,16934844335766),(307,174873),(308,4087235848452633),(311,215893),(312,65389264),(313,510976471268150377484868),(314,33476155925),(317,19318913396784),(318,8950866227009601),(323,12117488508015),(324,19662509981206),(327,1792762621681474276484),(328,44113969),(332,4902736169602916878),(333,2182526809497419281),(336,65389216),(337,4087232486191633),(338,34290919649),(339,24202297253449),(345,211839),(346,19731230257200),(347,21043877537298),(348,21043475932690),(350,33618519735),(351,32528492178),(360,14595412521561),(362,16383070516878),(363,1750639124755791386),(364,16040145817797),(366,66972862),(369,30255718093),(370,66974398),(371,30247042705),(372,9997656972077073),(385,17556813756616),(386,2519424499641710289420),(387,1443935918967503377),(403,8772543758283409),(409,8988677133927586),(411,572219426876885858787854),(414,4582845845371918401),(420,5992634760847917),(421,14868009003144),(422,8739762410117645),(423,14114511200901),(425,16798347274957),(426,7755433908709509),(427,15696548434117),(428,14595962014340),(429,16313948932740),(430,16040144767620),(431,960674628299739376657),(439,2253678528049456635916),(440,16797136165029),(441,146201),(443,3027449752200131940872),(448,21239725623),(450,572450119405485661891601),(452,2291601657314299973782),(453,19526673773585),(454,27418194957),(457,4474758353593326093),(459,11686650724760081),(460,13975596903566),(466,256661320673644413977103364),(469,16386830994574),(470,59091616),(471,16451657373322),(474,17479216169535),(475,19322528609300),(478,11688643994617868),(480,8811378329081498),(481,24202298040397),(482,22565642769),(486,55939732),(487,8601302889474189),(490,8318657934729868),(492,16245767637132),(496,11759150178276422),(497,12391575387912729),(498,11759150178274318),(499,13449173917031486),(500,19670831480345),(501,2784589441151505),(502,14321487285390),(503,1587452352362983956),(504,17551438220433),(505,16383071587470),(510,3242401413741073),(527,1034822491254899875849),(528,31998188233),(532,4474265143097881),(539,10033602097852948),(540,17212950832691),(541,4295322396969738382),(543,23376050819604),(546,8672084219759766),(547,17212950832818),(549,603065874758944771600034833),(550,11970670340647492),(551,1660426737913969177),(552,5439181568529),(554,9857681042977288),(555,794076782710791342316096580),(556,1984404021099373064),(557,1173121188927124494),(558,16797136160916),(559,17209723291294),(560,10913279717174822),(562,1126911498020117294097),(563,13449173914914366),(565,9859946764315668),(567,8811240487490714),(571,9857678891561489),(573,30253334161),(574,33468273311),(576,17556546625183),(578,603199422489406258602673314),(592,33477995161),(602,9856648237298193),(606,3085762854474521263633),(607,7786519121491432474),(608,8949346196026908),(611,17552105897122),(612,27836125841),(617,24202299088919),(621,34284585119),(638,674479279879324183569),(642,24202299093072),(643,30256763552),(644,9859950664497689),(645,30256771280),(646,34273579673),(647,30256771232),(648,30256767136),(649,19528694905364),(650,16797136956100),(651,32805067465),(652,16797136956052),(653,1317342343380087313),(654,66967765),(655,66972910),(656,33347178664),(658,63822540),(661,3283766948358286364),(664,62232739),(666,295536007888346133676176406),(669,2356471999755073979554),(670,7516303142908367898),(671,4087237056412185),(672,20080190573060),(673,14252096437905),(674,1996074744839839223940),(676,4261783715721736),(678,65395429),(681,11697514579270156),(682,17556951106722),(685,34289608370),(686,33347178691),(687,9856644067895313),(688,8989294401258658),(690,20218434833935),(692,2994733600485896),(693,33347176104),(694,8736602387934743),(696,2994733600485910),(697,34290913496),(698,5066204208534424598),(700,1533938094002418198),(702,127720),(703,19527755381273),(704,38401764895),(705,2995146326817305),(706,8777913827689634),(708,4367733621030212258),(714,4474266358397465),(716,34291178679),(717,15491462938257),(718,217929),(719,215833),(720,5911824443227778568),(721,215863),(723,738988346639628114956),(725,7516304245514867754),(726,8777703224578117),(727,8354875116201114),(728,5174288396266005526),(730,1551523243637121153774088),(731,2713670806944273),(732,8812546831262891),(733,15490927116433),(741,16929599864470),(742,221983),(748,1172956300338697876497),(751,32808217236),(755,4602202692574348450),(758,211791),(759,11760322838567497),(760,10068163423644689),(763,27836912273),(768,59093200),(770,7568867561991580686),(771,24202299085329),(772,19527747515417),(777,1018473647945519507741355025),(778,221977),(779,16039743163012),(787,34290913505),(789,33614573781),(798,14252498297486),(815,8951415976536129),(821,130743),(829,17279518606498),(834,7081983121665035268),(838,11060210013074970),(840,34291182830),(841,34291182782),(842,34291178686),(843,66952887),(846,66711776),(857,33484288183),(859,7154040715702963204),(860,14252499091089),(862,7298155903778819076),(863,15240887951174664),(864,7586527292834713607),(865,109209),(866,199475),(867,1206513730503194565162001),(868,7498148007314492438),(869,9579994502144524),(870,59093152),(871,9857472864203286),(875,217873),(876,221969),(877,7588219999861902358),(878,7786378383466204182),(884,456167575509434280014939463728),(888,7930873647545496),(891,221981),(892,19662099985433),(897,9856648229432337),(899,217935),(900,8989020060222626),(901,7444104811786046486),(902,2346562741221358864920),(903,7444104398663094806),(905,17554119163042),(906,30256742041),(907,211767),(908,6128983214411520585),(910,213819),(912,217901),(913,221997),(914,558107830212641235939862),(915,8738252460667415),(916,66944183),(917,813100675710062962705),(919,605631542721451687497252506),(920,9998695281210393),(921,10106306902643738),(922,15420027600913),(923,8776947720344196),(924,19593791303728),(925,6019629290723229201),(926,211771),(927,19662508932634),(929,7444245549811274778),(934,19597013317151),(935,558107830107083554433032),(937,10106658568592446),(939,8811376969587339),(940,5138402540597580826),(943,215881),(944,1533796807164049945),(946,7516303143849202714),(948,213837),(950,217933),(952,66940575),(954,558200063828146558086152),(958,4476204769075349640),(959,66940479),(960,7514824228755220497),(961,2183831177381321289),(963,14536653850295825),(964,215929),(965,7570346339377648666),(966,7281835314229838882),(969,8777704307526276),(970,1588262417285523468),(971,1792762621681473227908),(972,19662107328025),(976,33618516173),(978,17484837060127),(979,65398935),(980,24202295917081),(981,1951464593711159725300250),(982,217969),(983,1173121396163755545),(984,19679421414937),(985,17483226720321),(987,8777703634588292),(988,65398889),(989,15489719176337),(990,65399961),(993,30255718605),(996,25543124622),(997,1059666607034915618603072),(999,59063961),(1000,14864923570824),(1001,59087561),(1002,8777703231672968),(1003,15695473642133),(1004,3027449752200130365448),(1005,32805857988),(1006,171807),(1007,3029760204362087697476),(1009,4403550420481710280),(1010,812829860432145820680),(1011,66972831),(1015,17556412662946),(1022,14868008937993),(1023,3176526772429676589),(1049,803786456370349717811658764),(1050,4583551040603061791),(1082,170781),(1084,997784324694294672401),(1088,7516303142908893722),(1099,30256766665),(1128,19526677969434),(1184,8738247345995295),(1187,5984762471740103185),(1188,19661703626254),(1198,170769),(1205,1626381703966952278029),(1218,17482433740304),(1220,1182855642612630435746978),(1222,34284581521),(1234,1043901079115808383502),(1240,24202299088921),(1241,6415121025106489),(1247,19662106279450),(1248,59091664),(1249,24202298038801),(1273,4902630614198654984),(1294,12528158519831),(1302,146193),(1308,31328406153),(1309,15489718126728),(1322,34291178707),(1353,66974361),(1354,8947705116130871),(1359,17479200178230),(1363,16930540704406),(1403,7611458537466001),(1405,19670830431773),(1406,9857679023157780),(1408,3027305320353377849926),(1410,65400024),(1417,16867739141282),(1430,16315023724741),(1436,10105484690099214),(1437,13835337804948),(1438,14252095642735),(1439,30256763537),(1444,65389239),(1445,27836912287),(1446,9859944751048721),(1447,1121344505137535272394820),(1448,22967089928777),(1449,850136516596331980808),(1450,5984762472009325073),(1451,9857680237408788),(1573,17484865921102),(1586,8213655246444741),(1593,65384631),(1596,2254563516436635204108),(1597,34273579670),(1598,7330465535302669),(1599,9998689912501265),(1600,813190677333598021649),(1602,22071307678732),(1603,17070110589518),(1604,10002063475094548),(1605,5911824375046506504),(1607,2713461426762260),(1608,34284600480),(1609,59091604),(1611,8949346196012572),(1612,33612163693),(1613,2182315153505402393),(1614,11759151923371590),(1615,14183081222720),(1617,17550329020470),(1618,7471605118696991),(1619,7256723219578908),(1621,6979101910438023),(1622,24202295128593),(1625,34279889609),(1626,3826100226458157086),(1627,17483226720320),(1628,141381939357399861166017612804),(1630,31998188177),(1631,13763248169536),(1632,7612422758410375),(1633,16929599869593),(1634,16798746210920),(1635,4185544539601449621),(1636,4902735617156455436),(1639,510865574243478872270860),(1640,141381939357255427117420122630),(1641,34291154103),(1642,65382933),(1643,276136600307031751799606276),(1644,66968766),(1645,33618507885),(1646,32806860397),(1648,34291184366),(1649,29584632516),(1650,16383207119558),(1651,66974446),(1653,8777703231672841),(1654,164637),(1655,19735533105232),(1659,34279889553),(1660,34129101328),(1662,3811453721503374023194),(1663,17061789090320),(1681,65383095),(1683,33476156105),(1695,6637715496242290736),(1703,2254870369535062803618),(1729,19662509981198),(1730,2180902467831573027401),(1732,8706509853774489),(1733,19662508932637),(1734,8530935485400226),(1736,5588936221332884502),(1737,8318657665505349),(1739,15489718391438),(1740,16383207117454),(1742,30253355662),(1743,23666706056),(1744,181021),(1745,1206513730503194565161998),(1746,174877),(1747,19662099986966),(1748,213845),(1749,1894291770786889143430),(1750,13833189533832),(1751,1587452352362197524),(1752,15489719176334),(1753,33479309472),(1754,4475677003494018184),(1755,34150085185),(1756,17481622392896),(1757,5174290599591316502),(1758,4902736442195976712),(1759,17073763356869),(1760,211743),(1761,30256738961),(1763,2649236786990756434454),(1764,9859949053882897),(1765,30252810385),(1766,19662099986969),(1767,2291070043870736916),(1768,3027449892937618721860),(1769,13078217174161),(1770,16455287541928),(1771,15491464511633),(1774,8989225404431522),(1776,11759150581194310),(1777,24270330934284),(1778,37722793996),(1779,65383108),(1781,1959034955528779376716),(1783,30252806801),(1785,7587727005261271560)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26650,get4 s26650 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26650 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc805a00e804b331922e355920d00cc05a00e84c6153803235489f619f90a641289d633b88be002914617982b22b8820e47f40332ae91ce48b854e427831624a8032012904217f8d1e47d829e27182760dc889e2b4819a47786f21bd90062189a81131c05a00e84c648b85d334f9235131c03a01684c6151cd4648e44c73548039109c3866e54373272868e227419b17f80d610f411b1ce80ab27290f100ed1b201691ba2998a6e29c8a5a293803a04f8d3627d91ca010c9d634c403b00e8ff201691ba2998a6e29c8a5a29381ce010813e0e18371010c65e109403b01691ba131803200e81f246c881215189fe02a854e40989322758cee22f800a4498c6e0ac80423e98aba45e811a0358af663b8ee9010d1ba4098cee27f89d622f800a44985f20128a6e15f907a1a1888626b830e07c89ea00c8042460819a1ce817a69499061749a0e0d89a59174c9ca1848b25153c9fe2758cee3e788bd02ad1b201680aa46e454746c805a46e842734d91c90f2c31626f8f5205d9bc5099c1b23388812153422f3309abe6ac848e687405b099805a08b42fb6779b4d08bca6629b8a722968a4e04f91b1016c266131805a08b82b63fc422f08b842642f422f27d822e449834606c929227584e222f87ea3368cee472854e46c405b09984c601682f90c0c64231d87cd0bec94a42f902633c8d6a41e912646482fa46083023fc83862dd43030ac91b2204894a138885a22591790becd6a464902641e827627183161ce80ba3fc85d237a8eda46c928e00040bb0e18541016c266131867e0169bce27584e21fa902646480ba3fc967e41e917a00691b102ec67e6f3919227082aa1ce831e02e83ca3368ce22ea99c247240bb0aa88c9016c34625289f609984c627a867e6f389d6138805a46088623e98fe63fd80ea0aa892e1b1887a22f8cee40487d237e8db63199609016c4e21fa89d619f9bce0c7834627d8ca213189ea00c804a010803a0be902e6f582aa21e891e2f888be4208df637e8cda271854609d9b522cf8eca0298e560bb874601680b90bec31e3e983020aa8be237e8b3e0be88522958abe09d909d0bec4e21fa89d627d831e0aa8be237e8b3e06c834622f8cda33b854e42b8dc60be91d1153cb9a3f88dfe3838bb619188ce1f243033e981b213887ea275834627d904240a86c622f8cee4148bb659c8411099c54e0c0894a09987c663990191f1c2660c089f61f1822e27588be33b914a103cd460274267131854e1f1840e0c08dda27d831e1fe89d613882b622f87ea33b8e3e34581b24778a5648d8852245826538fc9f627588be33b84c635190ae4048a7b18380051fec31e1fe8d461ce89ea39f8df627d89d622f8cda33b8a7a37147fb4278a560ad89c61fe9005376c59e25289f60b78c824148d4641043030c08d5f2998a6e29c8a5a293813e48347c70c0854e1f19042109920d345d0066f791dd1f1c30215387c640e8d460d990511f1ca6629b8a722968a4e109813d193c37e19344270e08541103c30243289f643489d622f8cee35190e10c0c7c60c08d5a4344303345862a0c78d4a356840e29582260a882be1098301103c4c61fa87fe20391ce1039005345c54e1f190160c7862a19f8d166f38d4a40c905208985ca0af86564064d17131880a41047c73528d5a0929235153ca6e29c8a4e2998a5a1f18d1604f920e1f18d1615382b229b8a722938a66296813e35292363b8809d153c54e29b8a722938a6629687c6345813e295c67e6f391f5153ca6e29c8a4e2998a5a13187c6345813e357859e33c89522958afe10e8f3a483854e4734a574238d4a29590ad357ca6e29c8a4e2998a5a1f18d1604f8e01345c94a33c8d6a3768d163578e034278d760274d5f2818d460d990ae35d8d5d345d1f635192020d9cc820d98d15376c94a33c8a060a882b2345809e3208d4635748533e991cd1f1c8521f18dda27d89d622f8cee371833242b4ddb2998a6e29c8a5a293813e19f9bce47d833242747871fc87851f1c4c6214867e4388cee6f389fe431905a22f8afe27589e210e90ca4308f3a1f1485335190d23518dda35a909e21491f5376cd4a42388523704dc719f9bce4804dc319f8dc1357d21e45282d63574dc36f391ed295c032012804200e8a5619685c936fc0de6784d771798ae10d9c5ca0d9854135ac67e314841d358c76e57e4d5f3228d15131d18a2998a6e29c8a5a29391e2354813e35191e627d91ea252854233b8c8217289d6131836622f4d3333b88bd347c67e0834d1727d894a1314cf33228cd328082d61314cc729b8a722938a66296813d330ccc212884966b84cc368f848a68c4cbb6869a2e1269a6132ac62a5f346bf0aa86bd324c18605d92fd312c1860f64c3b08d819d2f9cbe632b8cb26bd9ac61289a5d2f9cbe630e8cba6b384a26994c3b6b584a269d4be76bf8cba6be41f75169b7902ec0ba07d4b273a18dde1c5412727a873a3a18125265da3a686848a68b48a70c5892e1a3817a09d8f29) (ReplayFast.packedGroup 6 0x2ce853a041870633491fe47e8d4662f8cee19789b66ee838603a853e5ed85e618986763a3843a1cc4cd30418b3a1c195ce0c48e7e6e08e8a18c8cc71798676330c52a0014c3335494192cec1061c18ad65d84b1f35198bd2b5cd4633598bd1ccccee2758c5a3438ba20018b762a7470735481051acc1ea1cc9b2d14ec10614e98b61a7cd5662a453b041835f2b58d5262b40ef0b586b207380ee1a78f2d041c35e2a798266088d3660a8c3a30c97224f489325e383161c180ea20a8b1e5f7810658b80d223b853a3758dae6de4b1f6e48dce10e87151c1d78e2a7870621cc38626d47075658b021a8cdf610e8b76001435f609982234d982a30e89d630c93d23e986066098fa65f78af633b89d627d972224c978e1a880ea6e480d620d8dca3759b822ce8b021bb8706565980a1b088461d39b62288999a0d789ad1a8d78e33b98265c885f231b82b2464918e2189b963008386239959628f994a2c08bd23f78dfa3d08b466c6887216f4107251876227589f6464918e0fb838e018ccee3f3865e6ee890623f8d2a2c7837a0d780623cb81061a8872932fcbaa0b74c3b6099822353981d30cd8226098d3633598291bbc93203586ed2f8cd7e3b147f71fc87f662a4b770c591a1099c2661044abb06c86c62019b452aac32e0ddd45a08642cf0b381da0dd44231088b265498ad511fc31663f44232ae831626f8a062a784222aa8b262b58be209285ca673839218885061368bd62dd8b021408df61fa843a0ce816230c825203a44232c98ad627f8c9a2788cee00288be05b8c463d0812a3d38ba211f84226a74c3320e880e6224b7730395952b5cb762b54c0f35695c92ddcd5635698b52c9cb762c94be319f97212ddcd4a65b4b6b0639b552c9ccbe60a4aeb05d832d2b5d82235398252aed7b2356978d2aad41635693d12a7d7f62aa8a9e6184aab6198aaa35498692aacd4661b91da475854b2aa85492a7cd5a619499b2669aea32e84966b24a732c095f64f048532708851068c9ea1ce83163388e8500fc9ea440402b00f802a0684a6f2568b0a332449b206868e1de448b1228499293c9de22e44af19183a1126ca4e12684ae4b5449b685849a68a419700f802a0654a673ce93611e1d1a26d08785296c31e3998b010b7c2de36645030aa89260be435b0d685020dd46831a095f5295c9ca0f341130448fa9293c48a6b09ae61259a49291d90a19d49db39c98fd110da421109a251e0d28255a862656041570558781265cb1e6c4449f26589da6ac849e68749db12b849a68c499769b9ad21259aed17ed45e17e949d240c9024d98995266ccba12784ae6ab499717d85e24ea437b23c8e5d054c1520de497b2e887ad078c2d619481e124ec41e3eb8bbd22adb4a21f46ff24b8ebe2cf88aa1bf4903240936a4d99375240c90258385f258e49031799366586488f30c888d1e9c9e21e948df0359b79233caa22a78a29232c9be303489762b8382573488759f838d1acc2d607383791abc95a35940271ac80261ab47972a898c912ac99a52a44a7217824d128c79630e449323688dd122c48a12884aa1239ab5122c492688848a68d449312484a668447fb1fe9805214c91638c47fb13e98851f1c3660e546df1b79a411a4c9961a49aba1239aad1a4c4a21259add153c6923ff404314b80410bcc9320bc40f324b854d02cc0f202c40a724780a503dc9da03d471f24b8b691aac81225e468714b93490f4c9ea3d5407b0f48079105c63a10546830f08715111cc862b784450bec9be0be440310085dd121c9da1aa40272918026121467f356809d079c65e2f581ea07945ab2f582c219781ea240837a23f85a9153c80639543672758a22300894e0e342df2398a3d04fc87a2ba8a11010c17608440330d983460b78032454813e45689f634f804245c43670b780320d9813e19f915a1a0854e45c468341b901e280868622189d63478cee002915626b911e27182760c3876e284467f0d9813e00c915a25383820fb803245c82de153cd3e454437f31b82b2385436742f82de35490d10b7c6820df867e5a482dd0d4c3120d442df19f83660df82de00c917235191650b7c94a27d8c8215382dd1bcc64a31d8ea657d436704f80324568032459837e1a080320d98d4645c468300c915119fc03204f9159184c9d20e19b65174c10e6d6413f00c8a062998a6e29c8a5a293813e459454709d96ad0dfc03245b43730af822508ac9be398420f255867e1a0871e1c881162b540fb354809d016c37e0b0820d00ec37e0b080f900cc37200c803a0168546012861222186822518d521bc87c6410822a17447c70cc8d3e43492363268cd11bcc09e34f923615390420ac8e01184cd5242745470dc803a1518d5247d454700c893a131c67e27799c50dcc03a016804a016803a0dc84c6412437300c8946016803a0dc91fe247922e4298afe09d833237990da2cf96ae4518cd232685450dcc3723479215131c54e48e8d4648b43732818049083c65e6e94033)) (q (ReplayFast.packedGroup 6 0x1d8c020e0838a1fa87820ef970e55a92ae0c584a25d188a21c597523778de637a9b823af8eda6d388d2027817a0be8bd610d973a12689161a3835d128cc021fa85c629e97510efc2fa042806201d838225383be12884d25788b6e61f44d330087ea17195e2129d89e18396f5128c06201d838a0be93290efc10a01880760e082fa1e0894e27184a20ef84a66c58b6e37d97ae10e847e00144a727589c656095ba0c5817a1c58dea3b680062e3928e126873a56b912e57043bf33b89fe27588be30087ea3e9860600183be0f0c3126c583c263f43bf05d8cee0ee853e43595820c5847e2768dea1788dae390953608680b66ee84a63d08b7e2e784b638483be28f84da11844a71648efa1328459128c10a01880760e082fa1e08cee27f89d622f838a25389c649e92c20c49b160af8df637e8dfe10e8e3a383833a128869a00144a327c900a30087ea33b887a0ee8fa617192ee4c189161b18db63198a3e2ea86663f787c22ad8976346413714a853e4a7411b04d8e0a2a0410b0be865a0be806204680061288d5a57883121e089c66c582be0f38df66e0822609a843a3a287ea468833a63f8162130987e33b89fe27888be4ca8cee0ee92265949bba04284a5130c51a13044a715483ee093850628f44a304682fa1e0800601889c65db95da0c49b160f38df66e0826a10e8e8a468833a63f9876058932233b83ba4859212630852a19d85e259285520429bba0fb8a3e2f484fe14184a66da43ef239890657b43bb3168ba23d04157209817a0f6411b01882fa271811a356806216a805a0be8006643932a5f2817620383160f6411b3f388fe239805a4c885aa626865e630881214f976e48480320b0800605d97c2046831611f89da37a85e236b964a084810206a80b23cb411b5db86265f041030a38101018ccd60be811a27193aa50b93be018935a16689d622193ee33b9b1637d843a14e9b823a28b9a27c8ada1898316055867624083ba0e392460fb82de2398bd62ae94090eed3ee245887a15483ba4ff81864e543bb33b87f221899ee239940a16e8d221b1880213f8dba16d9ad9055c52a4e540630be811a4ea93be1899046412859a27f865e33b89d626d8fce34a9bba0e188e623c8bc62f58fde3008d0e12881562ac8ba24e5822e21a8062155411b04682fa39387820e8867d046c2fa166865e33b89d616e992234a88e63238c960e18bc62f58c0200c87ea0ee91425c392ae5d496260c58d0e2df9b1a04697450eec59a2758cee09d891e0be82b217984d25ab8ae23058dce45a8d0e10e9b1a1c683b9225c09e2c197c919fd56a35d9581166c8960be859a19f86220e88ad519fce5219f4ad75768d5a57848973b8867f0be867d133c9c636784ce029467f1a8865a2c18599196c67e5db421f326865a08746a35f28d5a5f043bb27183b9166d426356942d0eec32e14e82764ef429f0c48ab9011d3a2178936d00bc3ba00b80460eb829e166406f01b89d630f8d0d199cbd600c8665130c5e219d442f0c489c60cd8e9a13042fb54982fa10b894a092838e0fb442f09288960be80e21a88d5a4d5809e49099ce18c8bd610b94051a8d3521a88b1d225c24a225473357583325ef435f2fe86f90bec24a0be41d30748c790bec1fe0d780e20be8ad61cc85c90bec39227185ca67386220e88b1e35689120279b160af8df60be843a1fa93ba136850663e85392c7c5ca18883a26738cee0e48c82271903a40d93f64e89b1637d843a3118f424ed8ba213684f214e8006199816222385821534ad74d58d5a4d447f32188f850d7c35e1fc935635681fe4d447f30d781fe1a8c5ca67386a2508891218886562f5809e50182be1fc82f91a8c5ca35693b635686564e886a26c5435f17286220e8889613888662158706335835d225c5ca18883a21ccc8961958731225c5ca18883a2356865655e8b06558481f00f8df51ccd57e2c1809d1c1c2b21798af22b895750d7c09e557801a55641f70ac85e618d8fc9059cb7620781f5041c14662d98221cc8146041835e1c1816657247070d7814662d982204187061cccd3e62e470760898b62758cd66e1809e03a97b20b9869f14980050d7c14662d869e608414705198262c78146041835e1c18a0622580751c1d8261c197622538d9a0e280ea30087ea6c58df610e83121c58a9e1718a7a62347072b598250d7c1460d79825051cd52051453b0c58339051c1460418c3a25380760e0838a03a95960c48c0233597225e38b0237d843a14e87162a7453b21685c65f78536602414734d9829041c10614e870662d814634f98ba33b800a02797b2189941662d85fe47d91f23f3865e26d9bba23988f23008cee34a89d627d8732316843a3438e8e2dc8ab21288676001851608b445f676832d051c1061c1941662d85fe14e89d657283120aa8d3e62e8b3a0278c6e39f863237e9b822cf8b463a2814617080b60f7888661186060379642117851619d48872218a0d2ced8b634f8cd662e47070418c32) (ReplayFast.packedGroup 6 0x1a388d209a88ad0a9c0620048d46133932a110801e3e795e22538c021fa884612940631108062004801e2538c023e784a213397d263395ea4cc83320a998850ccc7ea1108012018817a22887166298dde3798dea2139b823af8eda6178512245868e12688d20d742a70188012110801e3e7894e30084ce4cc95ea1fa8846629860e5bf401f0048332154859e004867e35197ca488922a50b8b2a18b8ce20c58afe3778e7a1878b52020861a3018de61378566271891e2278a8e27b8c220078f9a31c8d8a1f3856e2b182a6392467f15482d619484ce018801211089c621e97d263394364cc83162bf80823778c161ae867e61746bb27589461ac8fa630098a61fe87ea1ce85a666e80a919fc06200497d22bf8dea36b853e035883608681765bf44cf11089d66e18442004855217383330cc8d46133942e0e895e10ccc01201897d250d833257a45530048552351889650b455300480625f4855250d466b18d862e5c345b74ae8219169c9ea67e459b1cd87a1154cb065df44cf18b863a56044a30c48316560448326289aa4c48d0d112c68e6904443018801234e443709d85510bec17a090425f18d862e5c1424322a832d08bc9e26a7401310d84e2150894a0048062271969202782fa198876a09782b63de8afa12888fe3198c8631f822e090844233883165a4809e31184e21fa89d643390d2001852605d847e2768dde37a85e21598dae54c87ce0848b1a2c880862ea81aa6a7875621a4243110957d08bcc463d38afa0ad969202784e249d92be6c58ce237d80060f38a5a10e826a119853a00d8162090844a08b425f01885460e3825e1fc88560c58ce22c193fa50193562078a710bec01210d969202789d6138894a0188f9e02e8482166825e31180062c1903e4108ce20c5863631d89ee1fa89c621e852605d847e2768dde37a85e21598e8636b8cca04a93721f3873608488fe3218c7e2c68b222ea81aa1f99a9e21a425f18d8c7627b887a4ee915e458891e0be85e629f82b23728dce2cf84ce38b85663859b522a385be6c88ace097459b4908b064af44a35a4809e0ad8f9e579932e110c3c200144370048062128895a2718c460a58f4e02784361108d4a18d95d60c49b1637d9b82001843a3a283c20cd84c24c7826a57b9645110c2960278c463d3895a57986326c580066e083c23a283ce4cb84c209a95ee59544371288f7a31f8c8631982960278c463d38afa25689c6224887a16689ee35286365ef920e48184360c58ce2039800611f81761498dde2768e7a1598e86178861a18787ce1cd964616984662ea81022c88b1a02186ba6138cf62de9b1a06798721a38441166cf7a31f8c862be8c46631923648c97ce0398316001932e055817662083da2789a9e20c8b1661644a312885463528732508454750c95e60cc97cd128c9c61208d4a50897be09d8316338862e2898dde3798e7a2cf861a0be855a151809d120c9c650c82765f38a263798b3e0be809e23e98e659589523b0985910dd31e4839206039401301884a214f8d46004848210d43770dd847d120c0063de8c7e3218c463d38f9e5a4876a2be84e21fa89d62718176120831611f8a463778de637a9b821378dae08680b600d826a166956e144860e2319756211884e5d299025cf459b27183ce17890de438953a2c68b226a795b221f95bd120c59a5618df60c4843a63f44370048d465a48c4613887ea14f89c6001817610d93ae5c48276247889e2aa868a02d80d2035961e3ea973d10dc00605d8c46275894a14f89c6057905241393c20c5847e1898dea2768eda1788cca04a937a3218c7e2c68b2233d9a9e4fc8d0e5008b7e126415f09d82fa013c6e612e40133568d4610d8d5a35197c60c5895a487921a14f81f2271801231198e63de8afa3d3977223c88fe3218c7e189800605d847e2768dde3798dea1789b821378dae5939b160408b1a0218b225778cf66148836010821a06a80b602c8fa200d8f2e09a82860d8887e013987a3ab8752120815d128c0623518d5a12845530c489c60cd8de62cf891e0f1866a57e44a32718c4615482963de8afa3218c7e16d89d60ad8f9e404900e4ac92c6128876a37d9b82001843a3a2853a1308c924a28b1a6a745b73de82965f19326486921e5dc80e618995de0019b160f39b8209a8e8a0fb84c2593455331184365a485524b192b22c19249154c4e21fa89d625289c6224887a1fc80ba21988561da85520c585b627c833250093ae386940e29c873a37d8eca3b48cda66d877116dd35e56f870655b45534f083a256144375f1942a2bf85523798b3e0be977263988fa254843516ac2c215c459b5619b165c4457319485d617785760ffc3fe147455357783325f1454732282d62e544d321199c9097cc0624789ee271887a0078c223378f9a1f38d8a2d285720978f1512ecaea00144a34ac9b1649f436f194836d10dd7c650a98523b0964d0efc4ba21f42fb2478545042c2b21798af1018ccd601882fa042894e))) (q (q (ReplayFast.packedGroup 6 0x2289751143d5ea35195e1103c40e5df44c34e08c5e28e878e10744a731886a50ccc62619a97d1078c01201181060cc81322738936129865228585c600c84863179926107828a1e38f4226a83b207844870a68485129c33204c89361d687f2129433301181320cc8ee214e85ce130850e128c4a2144453b61f8d4662144a305e813224d89ce28587ea12845136278d4662944c324d84c619482d61ac84c1143c04613dd32a3519331133c046633985e50d853e20a88dd130c9ce24d8c5e6498fc60a6828a2948c5626a81e10ccc33204c875a129cd860e344a331798f10ccc1322739b860cc8d4601181321288cd664994365f4988609a862a64744a35788d4633595e90ccc046335833263343c3317841e649829a2758a3a22186b50ccc132011987e578942e27281de6e742f70358aa9097c8fe39f9b0645092ae06a81b238487565d440df0ac8c763388e2e39e8566170861e03787cd095c51619c825504cc0120118106361804634e81320048046041825e26f8ad601286a235689de317862a50b92260f18502263826a1fa8656001879a28c865a0f09856238932a1ff87e2643425f04c801201181064859212630942657697c218a81226e08e8a2638656331865904cc04634e81320048046041865e356804a489898d04cc0464849216004810634e80e3197898d037c3de119850d030c9ca358404701180c2273894201180c20978c522ef829a107894a1d693820e387f23c940c30119692011825e00480c20ad80ea0cc80de02784e21fa894a2db8a9e171988a18396dd037d5260ad80ea13887ea2528d465d98b6e2a78006171860e62440c301184e21fa89d6150894a0978012038838e22181f21fc88562a78332128809e505984662286320af9b16179892e1b18df637e8dfe6e0843a2cf8e0e3a282f603081fe5ec80de62e8ce214e867604c8a59128c31235181fe5d99b1637d843a117d1a200143e73ee96a10ccd5ca07f8d4657440e326c89ca2878a163788a9d011c012097804603883323618d4a12843330388f6601140e332081fa54985ca18899ce0118c0e1088d5a50585021fd8bd662240470119a4611780e2011cdc20f984a63618392130906a19883320119a990ccc2820a69bce31184f604a8d460cc8e6d130d5d635195dd129c3e6117d8aa35198b10f9c27e54998aa571975a5049b161799b823a285ca188867614a96d90efc6320f940470ef80450ebc55a66142a71958b320ec8665097c01209782a611796923e7824a12985121a783ae13082826f3808a3108d1e27584ce13844c3351903d0ebc2826f3808a3108d1e1388f260a0826a6f384e21fa89d669387921e384c200183ae0ed817632e8aaa17980d644a45133e7824a1298d1e27584e214482826f3808a3e7824a3108d1e27584e2154904e13345530a09bce022824a31084e21548f260a0826a16684ba1798e71154c2826f3808a0928c4213885521898f26166c28209a84e21fa9a4e5cf8006035856f05d8aa9154c2826f3808a0928c4213897121798f266f3868a0a0826a13887ea69397a612e80d61bf8de5144c53e48c8511129cd1e27584e212985123519001144c2826f3808a31084cf3c984c36f38c4203d8909129c28209a92c6492932e4ac86261798cc219d8e8e3a4843a2cf8a265ab89ca24b92fe69392f1117c24a3e7969203a84e211780ea1388d4650597b202785e60ac831618b84a619d8e8e3a4843a2cf87163818a9e2169845129c69e03a445f62e976650797ba14f862617982b20c586763a38e9210e8b3e1c58e062a7885a612441b3f188ce04a42a709780121068d4a0a943ff0b08c8a19483fe17742a70a984a6691840d0a9c4c2370863612982a6179828209a8d4613d80061e281761178675130cd464c7441b09780121308d86106827e128441b09f828209a97c64c9942a1069a4e61480d624b84ce6919771133c31618985e65ab843e3728dce2cf896639e843a3a4861e0cb867612396f1130c24a2c998b1097c0ba09742a73618d46508425f00482a635284ce691825e351893e13184f6691828209a8c42277809e5ef9206591831607e8c8631f80061308e8e10e834261c80f66a744f70a09bce0228c4227781fa04a8c8631f92062a89a9e39b44cf35284a735198a9110c67a62042a702e82a6004824a1108f6636184a3356828209a893e26f98e65f38a263798b3e027943224996ad110d8b25f18d86106d87a272828209a8a2610e8e8e3798b3e3778e2e6f3808a310893e50a98e65dc96ae18985e623086760ba841a3db964d0efc5e617d96110a9c0120a9435f23f81d10a9c6121d8824a0a983330a0826a6938d8669180060cc89be35697ce61694320278a26248886d0ccd42a5f198526319772179862624b852a13d96ad0a9c42262c406327183bd007c68a1664013004806235197ca133932a110801e3e795e22538c021fa84a20a9987e1a088a21c5809e6278dde37982ca2139b823af84de615851221f8916) (ReplayFast.packedGroup 6 0x69815028c276271843a64480a1065d96a563407f065807d011c0d624b8ebe2cf8045007c87a029801e25f41e31118325057d7e61a397fd054c01205d81864b3414f088829104cc8a260540a3271887a6d48eca02987366c9404f4b980d258f404b6058bb60f440472d08abd004c4f60bf8012354809e02882e2011804a10d8106004804e0d18392317842628e89de0018d520aa831224c85fe6c586320578df637e87de149843a2cf826a468879e22e98724c7878e095404b13d804e09780a20b8804e004804a0db89aa0029b6d042cc9e100404b0048d5635480a20138046109865e012809e48197be2638b0604140fb2808151028c4f60bf814e03e8132102810a361831227c804e004804631b85ea0af9b1618c81e237d8dfa35483aa10e8b461708106482887a24689c636d83ce0ce8ace028825a09e83b103ec01203e804e004815e354964614680050ecc3ea0018e2205a8d09097c25e00442ff3358425053c012013814e097cd52575414f0048d3e09740c30b0865255388e604083b205380c20bf414f0a18576053425f13d810a10b8442016804e0978011110c10a001842e3b880120118d8604189c6103852605d804e00484420c58a4618980f9110cd525ef442f013801235498c50bfd98214740c319482c20a3828616a80c2076851e23f82fe6554427013804634e440f17a80f9097cd524c7410b0048d520048d56508804f0048d520048d3e0138046042810610d89d60979b8659f94324fa860e004810a275825e6e180060138046041891a21e831227c8c6e6c582be37d8dfa36d843a1b191a250199ee4fe425f0048d3e09743c3123861d0efcc1e66b42cf27189ca2a7425f0048d5209782ce335810a0d1836601380ea004891a21e831227c809e31b9b160af8df637e8db610e83be11792f50efcfa621192ea1b193010b3d32e097c25e335825e04283120d1804e004804604185465f389c6253862a001852605d847e13e8dea32c836636b842e1fa8ffa086425f0428006149809e057c01217a83bd042c4a2275815e6e1801235482ce0c5825e275815e59f8046181810a013810607c8a0600495aa4d5827617f84ce2b480820188a8e20f86f656d88626c042cf004810a0f0425f130810b00489d60578b3623d810a0978cee00283866e582de2ea8a221fa8d52013804604189c627580120278b064fa94064fe86c61a38f0664c84bd097c3862758b360138046041801210984423549432616819b1a384cd042c15e14d8cee00280122758b360e19b9601380460418d524ee809e5e8810a5ea415f2758012066815e0b3819a335804e011825e0c58539097c19a0578f9e097957d057c04e0048046041815e166840e0048ee23549275103c40e173459b057801235492bd057c15e3358316013804614ec1062718012354809e17a862600184fb14989d9103cb0603e415f004815e3b883c3354957d057c01201380460418d5205793b9066c19a1668011066c01214e804e0118106271887a2758012001852605d85360c5847e3778de637a8b3e3b6859e09d85fe020969a367819a0ba89da30582a202d8622354840e48d92320f0965661683f255389461ac83d63e98c9e30098a233d84fa1fa85a62a98d0d14dc536004459b3548f9e579453b354932d14dcd525f344c30048d5257943c350c815f057809d0b9c2e6027436314d8aba326809d030c2c203042cf3548e2a49d40c319482cd013cd860048d52128853a649826a01383620f080c10d8c9360d884c2177932d130c53a649826a004804e0d884fa27297ce2898dea3b6831617f843e27389363178a2a1a280d61cb859a44b98a1013c9361fc84c23178a2e616853a00485fe649826a4cb80d601382e914ec0123548012184853a0f0c4c20f043631308361184c012347903e0388539030c01224c85fe57984fa0c480c1183ccd602745df0e18d99173cd52490459f0979431166c4a2616453b34f9431144c9e225e44cf27184cd143cc7e22340a727180a513dcd56004404732880450dfc9320df44cf247889d131c8061af44bb06c8b4d052c14a1658a2d128cd3e004440f22195b1097cd52004413303e8013004804604c8105078c2be2d89b1504ccd8610381f209781324e087ea1d689ce011838e0788c5e649841e09a868a0d8853a3c08dce36984ba44b84a112ec0461338d4650b85e616643631d68333273893622089f633b8a3a3158ba602b8b5e0d88d29078c132103825e078804664984c209a833200184ba149843a3a38676179942e3519435103cd8604c875a24d8046131840e143838613d900a038450f097813201199260f0826a14e8a56143440f04c8936131875a4e0804621884f640285cd097c1321d689360788046451970e103831633b8c5616792ae17797461c58dde6e0860e0e0956a1448bd60978a3d183d14645085ce1d645df1308131173c0e20e3459f04c875a4e089ce0e188626e183c1166d42e25a9855154c65e38945135d1956a)) (q (ReplayFast.packedGroup 6 0x27402300880f2274894a287824a0e340f327480222528a161fa85c63e9969200180f204f801248f93c64f393da4f893b24e78bb61b186123388c761f38fd23f6843a383993a11f413f4cd9346351933d03cc0220018c465a489d22528a161fa85c63e981f600480f204f86724b492e64c2869e4a9892e2ed86c633886420f3413f0048006274894a28587ea3e9852e05d813e5fb82ae0bd413f3e989d22528a161fa9692001813e0ac817614b80121718c760ec80d6121821a069980a5e38da22ed8ce219082050eccc7600497da5e08bb60c58ce219087ce3f4843a304832e13a97dd04fc52e00497165c080d60dd8486271972103cc012274894a28587ea1718fa6117983e5f9981203c809e24b80d604f82b231d895e3dc8ee907dc3aa06283b216781f60facd4649b43b30ea94da0ec94c652f94a652389ee1b1892e33883cf0ac8c761f38fd63f68db63839bc107dcd465398a36528418b11794d2537951e0f3809e149892e07d413f00489d22528a161fa85c63e998225f998120628c52691892e035826a07e812a0278c662bb82b23ba89725a940f309d891e21e801260f97e660489ee03586c603c809e0ac8c763a740f30048c8a33297963058239020ccb21774023274802221185c628887c623881ea6d840233e983ea00480220d9838e1fa8d9a239808248f93da4f793c64f3934e04f86c60c48cee36340830fa8012008838e1d685463e9827603c83ea00480220e3875a1518fa6020843e64886220e89272564958a335865910fc4c610f856d020c01211797e60209811008c3ea00480224f693de04f8cee004902200c85530ee855104fc01234d93e1008c3ea00480323e980223fb86724b8845e15b87120048ee24a98c6e0ac92d21b189ea24b813d15bc0120bacd364b940230fa80220048fa65fa80d660e88360ba8546121c01215b42eb035883627180121219799008c3ea00480320088ee21da82ea1c185461bb918603846ef20d80121bb8ec630a9b9244880e11c1c012196971e17c8705196c87a20d801227a86c61bb8eb63ae837e10e8c120c597010bac012604865a02082ea151476b0088ee20fa801200c8fa645d971617c87061c4c0e215147070ac80121c185cd008c3ea0048fa613180221c484a515bd926000826a14b856d1c4c83600486ee34d8eba10e979e0c581de1c1c176000443f004843e129cd366064487000852e0dd443f20d80121bb8d363ae843a30483165e740233e983ea13180d600489f66048806020854622089360ba86021969636129848664982d6000871209a858e05d80221458aa90bac01203597960c58012649800209a81760ba86e6077408309d89c620180d624c80125e580020c5847e020843e3798cb66f944c70049b710facfa60fa94c652f933649794d653484c620186ee0358d363b194da30a8ee206f948d0fac7521c18fa61cb83661fa838e0fa94e213e94fa51480d614f8d4622c8cbe54843eb17f876a35483ea53d476b35494dd1c1c70600c876a42880e21bf476b24d857633b8c56354803242585511c1c7521cb87061da84fa52d853e1c695223b8949e1e0c5e60ac862627e476b03585763b88d5253d950202789ea1b1887a0df8dca06f47073e987051d4d3421cccd524cf472f4998d5249a471b35184f915dcd5215d4707537870335494e11bfc4fa35195211bdcd3e354951d03cd2e25fa981603c95a1131d4be4cd925e53594c653484c650f46e30ec94d11afc2b206946bb338861d04dc1361499329069c91e09d81a60cb42af09a82760ab98291adcdde077447720484751acc68e52f437705d83751a9d17e004907d1a8d59600494451a7d2b6004925919fd272004924d19ed58a004944119cd2ca0049261196c65a4f6466b61084ae5e6465b17c809d077c1de0ce46470118de5077c32e27181dd131caf6131407f14b817669e807e68246371be86c64f346330c78bb1184d3b2190939d175c41654a9731105c41617544634f885de56944531078462114870e2b79b7d177c2aa0c489c609d876e36741df0778105175c70255545cf09d9bca367401f0078e6116ac586175459f004852a14f9251166c8123c343f706b83f515dc01234f951d007cde637b84de007454704194c914ec95263945370c580a9130c4c242244fb60e801254644272f580320ed842513dc0123548d5a544448f12384f635399fd13dd2da3549321134d3d617c9725133cd4a54744c30049199128c4a267c92da3519325128d9f24c7448f4b7932a355931d117d26600492dd111c0124cf444362097fe352987110dd82e004950d10bd9ce13685c9109c4f2389440b354949d100cd4e53543eb1f5944d0f4c4d223885c50f3d26653780d64cf43b365394d90eac3aa26094ba18d94890ead4a65368642523432753c868e53942930a494a619194d90bfd25e06c94c50a4c63a18a94b9097c2920978caa60f429356795e618b957d097c63a1919795095c5921b84223004980260e97ea) (ReplayFast.packedGroup 6 0x1fa81f200380020549926317826a107832e1a2864501cc0d64f9406f15d806700486fd017d4da34d94d1008cc5624e400f27480226e1894e17180320038066004805e01b8fee15292e101bc05e0198012003802225385c600c806e6059186152406f017806601c8c8203c831201b805e01c8022253806600485c600c8fa645d854903cc0720178066004802225385c600c89d238a90b6152407301c8066004800e27480222538a161fa8e2a03f95a101cc05e019800e008894e17189d238a8fa633b801260e959e5f99812320829d017c066004800e008894e17189d238a9b863e9805e19f845e4b492e64b8869e2ed8ce21bc80724a9405f019801200389d2008894e1718e2a017981a605978a5649186053980a27182965c7808757d80f237d405f3e980222748e2a25385c628587ea0038066017801202180ff0ec8001021c0222748e2a00380660048fa625385c628587ea017808642d95a655c8bb6338814e1a889c60a584165558c761f38fd203cc43a11f800101cc6ae32282ca16285da01c81e1021d79a6108266568405f004983a60f959e46991ae5f998125e5825e0c486c606c8ce21048f0e0d58dfa37f8da23778e3a38386ba186820203f84661568baa2ee89621d1847e0cd833a11e805e0968e3635b80be0ae8d8208583de145850a1988c8a0b285d9019c00e008894e17189d26e18fa60a880f201994d649794be5318c82529831e01bccee2ae406703c800e008894e17180322749b860198fea1529269019c0f2003802225385c600c806653e9086152406703c82a2003802225385c600c89d228587ea3e9808614f82ea320806602d8cee673806e2b99baa152842e6cf42eb06c89d23e989f653890a252d831e18a9b060d58dfe38e8e0e08080fe33b8baa25d87362ae84aa1878c9632389ae1199b1a12040870a881b203c800e008894e17180322748a161fa8fa613e909653794b2320831e11c8aba3688cfa33f8532313808651940f30a889d2008894e28587ea1719b863e980f249794be53182fe53686e21b187ca3bc8b9a10494a503cc0222749b860c189d20088e2a25385c600382a228587ea3e980f20ba8fa600889d238a894e1718a161fa800e0a880f214f829200c81b2351859a54890aa53994ba3ad8da205386c66c182125428dfe05889163838e7608087362fa86fa1a287ae1448d062e78a6d03cc29254784fa42594de53d94b205381b23c3831e33895020d58da22458e3a14c80f2186946632283ad0c1c3ea11742eb35194fd0a8c00e008894e17180322748e2a514943e415854a5138d46515400f0ba8cee0e9800e0c4801232889d2008894e28587ea1719b863e98d86000810621e891a0a8830619c92d21a786c60d88cd64a9436327c82be31b9b762c0430736181062718312004852e05d83b2077978a5f68dde0dd9b820368b0258a8a1a5c742a311797e660483625e5400f0ba8cee328802225389d23e9860638a867a0e9801217195921b189ea5678af624a90b66e1927200c8a161fa89f636183ba00095721a8852e05d831621e89c6077837637780b6036952e335955631b8e160a88306161858e1658ab6116822e662800d0ecc1b20c4817618280410bac43e0e989d20089b8600482ea10f83a6274802238a894e17183b20c480123288a161fa800205d81de37a8dae01081b2129443f008894e17183a600498122749b861178e2a0ec83123288a161fa800209781763c386b50e9c9d2008894e28587ea1718e2a6e18fa60e9925e50f94be53494c60bf8d365368cee10f948e3268aba0c794a510fc6c624a89f20af8c6e3098c090e9c9d2008894e1718e2a6e18fa61bd8cee354845e51394de53d83a60278c9a2ae831e52c43a724a81b219b406711c8da211d402300887f225280660e9934200493dd0e9c06600887f2252890e2389b960e188624e08fa60e98012041934e4f193b221e89f210f8cd64e78f760af8b0231b9b8e4f3443f0e9806600483cf4f88d364f643a701987324cd406700887f225288624e080660f387f225288e66e5838600183a600489c609d95a219a84560f143a71fc894a23a9b960e194d652d9452048862a6e08e8a0e9952213e852a19d85f6179946a63d949d0e9c7f225280831c694d5019c0221fc894a2399b960e188624e080660048106271827602085ba18883a255c83160cd8de62cf8a123359555020db960e183b202083a50ecc0125698d3656740670089b961fc894a24388e60e188624e08fa60198546529943e52f887a0aa83b216e86223cc8b9a10f99ee531443f27c86c636e8c6e335948d0ecdb960e1943e0aa89f23e994be52987f224382925368f3231a8ce237e8b9a36d8fe21b187ce0ec94c5019c7f225288e62748fa617f843e1bd8a3e16e862235494b218194de2a4993604880b65199b823a28676145806510fdb960e183d3354944d0f3c10654143b32ea83d10bdccb20e941f75fb8d365fa413f1958e2503cd4f6547944e52c8632)))) (q (q (q (ReplayFast.packedGroup 6 0x188662105800200980860619a6a06583124688dde6e095f637c939d021c0124f2808e2a7404b011803e03a80fe021801200396920188afa1988416012819e00085b20549a6a065868e0c486721a09715021c5420e3801200392ce1a9958e05382ce004800e5a497860219719059cb8e66740ff00f80ea275967e004804600396922be8662105819e0008b2205485221559a3d03ac04600f80fe02e8f9e004800e5a480620008152062816648f80ea1a7820219c41673e780ba5a4815206282ce138801221a81ea4f498225f7978e14b80d605941eb27b801221e81ae09d891e090832e5e097163778316338864231d82b21598e163a187ce1b0873607a967906bc0124f693c64ec8b8e11f81a343a8499062c0124b393ca2a797d65c680d61af40ff011803e275912e02e8f9e13887ea004800e5a48c4601880020b3815203f818a60880ea602978e2e3873a14d418b27b801221e818a4b4869e1ce83163388eb22dd418b21e80120628276247832e3778de637a8b3e1378eda029868a068971e0ac88ee06999d658a41a3004873a4a381a25e5418b27b80124f393b21ce83163388eb211f40ff00492ce5ff97f25e1971a2ed8ce2190847e31d82063774063314806201b404f02d8b5a013406f314806d025c01255582665c5408f004971a563864a0e8404b00486a203a8a9e012972101bc94a00389ce10640634e0841e1c3812900fc04601b80ba0ad803e54794564d194da5a483aa52e94a25218122179852a15a403f01b8046138885602e82b6275967e003803e530933650f94be1b894c65a88ef22e687d2529403f011806e138885602e82b6275967e00396920ea80620238d4602794de53d94b2338933e0c785e624b812237d9b5e00f826a0a09501023cd4651340731ce86c61fb8e163b38771009d65a0238026127406f01184e203f800e01b926e53690aa547853e01c8f9e05394565428096528992e52e86622c09b823a28afa19d819e0018796178817e51b9a6a2c88325025d692011407301b94da49b951e14f804613893465a494a201c94fe21394e61e094b901cc0fe1ce806e536934601180fe547969252885e649b853e13887ea0ea800619d817e2e38e8e3b4928e1de89c21a29bce542406f0259072011807205394ca15083e23e794d249784e203f800e5a48afa3de94a60a4866206780061e58c66338817e69a806e1ac4073025804603f94a63389336534925e13887ea5a4948e0ea800631d817e14b8b8e01b94be03580723698daa3b48ebe2cf849a1c794c901bcb8e05f84e21fa884e01b94c61f3873a3f48ed24a3877a270868a6f394c9025c096351845d025c096351933e3e7944e18e8046425814e5408f9e13880fe00396922be866206780061e5817e1499a3e69a85561a38b22537409701184e20258d4653d884e0b880465a4818a0014097351909a424804613887ea03f969252c83aa02780063388c760ac85e605f852619d8e8a3a58e2e1598dae17085be1f38216086809615781ae03480c63428e222b2421705f9991066c92e2f8991503fc00e53094f2018cd4653a405f0c580f1011c0fe0178012011800e4b8980261089d659f97ea01898264e0875a215838613e98165688bde0c48ee610e91a20004063004967e5fa9b864f7980209d80626eb8221018c0120e180620c495a103fc05e004800e096819a041938221580fe0978d360859819097c0120859811066c9d6096967e6e1805e004800e097819a5fb93e260f801a60688f656982f611842670c48061066c9d659f9b860048d364f697e6004819a5e5425f00480fd096c05e00480464b98d3611742174e087ea317800606198f1080c31607dc68e03cc2760299b4a0d040833be8451019c6c612f405f0178082548405f1bd805d011c00e011894e03c806660094d605e8f9e30095a2228831260587162138dea13e97ea3b681f2361982507cc49a2e38001019c06603cc046253800e15d80f260194da46f91c63e78c0256987ea228831260687162138de637a983e5fb8ebe1378eda0788d8660a41e32bd892a05e89ca1a382fa5808852126877609e82721b286ce3078c1a2e0997103cc04636180462538c021fa8f9e15d800e34d805e5ff80f256783121c58dde3799b823af84de041825e5f9891a0579b4e21488d26e840f3213959e228981101bc84e1b8404b0c48681011c06e01198425e68ce24f7800e60094d60c587163778de637a8dee1378dae01297ea22980f2151404b53589ca27b93de07885464e087ea213804a13e41e305e89ca21e80a625f85a61a287666059b3a3659475011c06e0f381e2275806e07c800e000819e05f81f64e0992631782561fa826a0a6841e1a28c2e2f98516011805e272832e3778dea3b6877a1dd8b8e25b82025f940470118daa01c41f7000817e151887a270805e09d82fa0cb8dde37a8eda08081f65f94203275912e080983e5aa9819080cd365e581a260441e301b800e03fc7fa34d97fd03cd382) (ReplayFast.packedGroup 6 0x224802a00983120d18ca2004801a00380522758886001860600f81860118b8e01793c6206868e2bd849a0128ed62158ebe18d405f0d1827617783a217c8622394809500fc0124f285de0e885f200f405300a89c60098346004801a003838e2759922283800618881520e893ca06b923d009cca200a8012003802604189ce0958052361959e273875a4e08ca20e3934e221823e091867a0208af654b8a421808dbd014c75a006800e0cc402700680264c6800e00a8012009805256388924d389d622195720018196017405321c8019011c0124f6815e03c402700a89c6004800e009959e56390ba42c867e20a89d655c800611f8de637a8ebe1378eda078928e19e873a01140273e7802a004801a0038ee20018152009923e01492a5009c01a0798006006806e00a800e3b88cee27589c60048fce19788e624188f266c8c0203e87ea0c391a237a8eda00993da5aa93cd009d1a23798b3e0048276284809e5c7873a009406f00a8012006800e4f28ee2001971a0548051019c01204c92e1018d78a2c0971d014c2b217c85cd013ccd65c6404744b959100fcefe5c6402b00f801a003804600a875a275854236680760b78a0e288890e0018baa1fa842a215804e2e3805201980625418d5215140675318d5253e40631a389c201940531c094bd013c9f2546950253794f64cf887a1b18f065a882aa32982d100ac03e006800e2758cee001804e0e2967e07f8022181802a534933653594ca52f8b8e24c89c22068af61a3804a21584e6531404b2bd881a5a79b0900ac01a275804e59f81fe00380460e28cee008800600f804a00a88560148b8e0188baa28f8c6635489f2541934253e94e221e89c224782aa1a38071018cd524d094b653e94e20f98121014c4fa52c950253794f602785a221e86c60d8402b275967e33b834627d8c0223688e22398a3e16e850613687e2014802a050832a1d78491014c24e02d805235495064d094fa538949e0aa868e1798199014c4fa4cf8a9252c404f00180460d1803e0d9838e361804a01387ea49794d2529948e532817e14b8b8e0c7863e2c08b4e37d82fe3b4884e12694bd013c0460d1838e003819e0d9804a006952627d89d633b88be00180523438592165804e2f58a3e66c88fe325806212284d61d596264258d52428406305684ee1f9404f33b89d63438c5a001808654989f621a8062266848a01396762418a3e13685b9018d5260d18cee22f83b6056842638984aa28f862226b89060c396760138079014c00602180460d1838e00383660128d8600695261fa89d600f80522138bd6181965a28f99b223f806e15584ca13587561f9811e1cd845a02d806254184fa49a869a27085b64a34063021806101bc01a01183460e395260018086003819e0128d8601b803d021c52a149926501bc062541869a11294e1018cd520b994b1014c0460d1838e0038366012801a54987ea00189d627d886a0148516155811601884aa66c862213283d62e98b5e0c3807a103926a1a6806d01ec8b619d8e8a6e0937e49581b2524406313680ae16e8aae265405300380460d1836621a8a622928d060e3819e012801a54987ea27d89d633b88be001806204b80522c484aa28f99b22d78b6624186220c396761638692103926a1a6813601bc4ba53e406321a83460e38d86549806228f806e148804e6bd9a3a1c99af901bc07a6c440630d1838e02b8aae2ac80621678d52541869a4a09a3a68f86de01384fe66340632f984f9013c5fa17885ea51a404b3358019011c046006854226d804d011c01a011838650f81fe0124047006800e2758cee0118c4e6738c460148d0d011c046013d43e012c3d2514404700189d600f801a00383823b880465359076497933652385f20ac94d20cc94ca01294c644b870a52f404b270887a2e3852e20a82b205f85f224c89ea1ce86864a38ece3b58ede3b4837e2cf8e463e387be06f88d623b84b212d8bfe031826e04640470068382003819e0cc872e1d48006149803e0068ee2012804601881e620a804d018d4b21e094dd012c00600f801a3b889d6251912e30087ea011804a013c0062e3817e0068ee233b89d600389f63f3865e23c8c8e66c837a2dc830e0c8857e35494b653e9506189887a2709a326958616049404b17982b2149817e13e94b2424909a54094f631b862621e89c227a873a19d8e8a3a38e923a58e2e0df8ed22cf8dae16f86d21df81be085855e1588b922e283f5011c40a027402324d8c5e008403f00681fe00394ee5308d5253a40272728186059401b011800e00f801227584e2009980601288666e1885660f97ee4f8981a006806e60a404b00f8012009804a5698312470800e601804615089d64b9838e05e88a21c5814e6068dea60a912e3b6983e07c97ed012c00e00f8012009980601180ba4b9817a3e793e2272969231180620ab979e5cc982a0be83160ac891e3ca97ee01396a5009c046138854201282362759b8603f80ea00f80120039692)) (q (ReplayFast.packedGroup 6 0x258dde6e08b023cc939d021c4a2007806f20e83c9019cd42006800a000806e49c95a6549883a0f2934d006c01a009d796002957226f8d42353979e5e685ca54986224ec83c60e8826a0a0978d006c00a00083160068d86009806600c97fe60881862dd89120f68dde1e187ea2059b8260497e62c086da255810e1c8809e2a2808a1a5403336180023508086549814600c8099021d80600c9829019d59e56386a200cc82231240270068d860c5800a26f8002279800e1d889e2108887a24480260458d3a27f8cee22f83ba01b806646b91a660e99ee00c8e26604809e18883622c082be1b085ae1b586d21ed8df60d387ea64f8eca10e9b5209e8272255810e1c88ce633a833a1a2816a0ef8899019c00a009806e0038d3a33b83ba27889fe22f81160068d861d884220c58d4e67b803238980665cb86220dc406f5678d4e5684027006800a54980263779b820a5953e2c0959e35095a5009cc460068d860c589be0ce8336058826a3de8afa3d38c860fb82c600d85d22cb823e51c8a9a1ec401b00289be000800e006804a34e8cee0268b76377843a6e08f3a02b93620098822326959e3d88d25012c9be000804a172862201b8dde10e9b823ce80866e693625678822563408726f934e01c93ca6d38822269406f2dd80fe4f2404b26f801e03f8dde10e9b823ce93620118d422089805011d59e1f4983d006c00a003839226f80860458d3a33b83ba02b99ee00686220128dde10e9b823ce9b9a4d8806e011404b0038d3a27887620c5800a26f8336012826a317814a28e8a4e181993e1e385026a99aa232b95a102bc07235393dd021c9be311808633b83ba67b809610e8f3a082804764f93620118a09025d9ce17284f210b8cee002800e0e4831626f800203f833a4088162199854e160850d00bccee311816e691802e29d8129021c76200289be000801e03f843a3ce93621fa808664f895269398e610885d60e8806f01b959d021cc46075874e1f688e223f8cc9007c0ae4f8400b00797960028d86007978e24482c226f8002025869e05d883a14b8a0a3ce8f4610e8db20cb821a09a80b600d8085025c096021cd4e5e6401f0c5800a0b08d862808002003801e0178cee5498116041848e05d81560f6809a1fa883a203997e0ee820e60489562108bc21b68bce3848889017cd86000800e34e84a22c98c463de8afa05d815631f8c860f6883a65f91b246a97fe2c5822d007c00a016800e34e805e033400b00297963508d4e5e7824a5e6400b03e89be000800e0078d3a33b800a009809a046848e11f83ca20e8e6a379814a2cf8086041411b045800e34e8cee002802602683ba1978019045d1aa35391b5009c31626f80022dd843a29989be2088816027983a5f982b217c802a009826a1e69821026d80235397fd021c09e2849839019cd4e2029815007c01e03e89be000800e03f843a3ce9362019824a60f883a12840670198822092983d019c24a601983e20b880a01997ed007c0fa3508d1224989be000800e34e80fe10e8f3a4d8801e65f84a24e1880e1109696625401f26f80020038d1234e80fe10e8f3a4d887ea3508c462498316073801e110878620598965f99b322a18bca26189a2343844e2e9401f26f80020038d1234e80fe10e8f3a4d88c46350801e608893e052993e0d78cc9007c9e226f80020038d1234e80fe10e8f3a4d887ea37984de377856639e8d4246a91b246991ae33889260c589e621e827608e80a60078e862a3868a2e88b9e1cd8b0a1e98162063819206e857254f864231d82b202186ba18687ce36481a611a846e158809a2b199a103fc31626f8b760cd99aa01240fb02b93e201c8d4e09293dd03cc87a09d80a638586ea0bb406f202882201b40eb0048d5a133405f3508afa472805d033d1b246a80e502ec74e21287aa0728b6902bcd4201c4077245807502acf4a18b959901dc2be31d887a27b807603340974539152039408f3af8fbd021c55e098408314b80d620d837501ed97a60340770af887a0c789161b18db629a8dfa1ee929101cc4464f6406f5638bee564406735c9819018cbd621d405318a851a17d8f5d013c0522c38b1a2b0804d017c64e039803a2948a5e2cb404f01382a5014cc9a63d86560c688ea1628ccd012c04a108403304f8d2e00c404f30d8579012c31608a404724893c500ac76e0bc402736786e608a402305d883a0f6401b67b8032389400f00a8012006800e00989d633b800601298025e680460c59b8659f93de00897ea07d8105012c1fe0064047001801a009802a004800e60e98024b8803e5e68b8e20a95a20c580aa1ce81e6605403f0c4801260092e201987163779b8234b979a2c0972d009c02a006800e32880260d1803e04189ce33b8d86221802100fc02a00983123288012006800e271803e25389d63009b8600187ea05481de3778dea6e08eda011804a2e3849a1df873a013912e5e08b02651404f3358061012d7962c0860d011d7862c0804d00fc91a) (ReplayFast.packedGroup 6 0x2d80360a382860ff801d006c00a005800e00180125e49836338843600e8bee566980e2ed86f20069725005c7620038006004979260d8ce227b84360028d8660789c621e831600091964678d5e5f880164b6852e39a847e0dd8dde37a80b603280da02f8e7a1598e8636b9632010813a00a972603083f202a8396346830900acce21908c7618686ba1f3855e11b8bb61d24017004800e00197e25e49836338800a361981e271801656680aa00a97261bc807600c402b003801b34e82960024017003800600284c235780e634e400b003800600493d60028016566801a00a802f335972500ac00600380125e4800218f8b020e88df6607843a0528b765fe401b00380160018012566800a5e4800200697fa2dd8dde6e08cd62c09725006c00e00180124f597e224b801656682aa00284365e48762278802e4b699ee60386c62008cd65c9863e2c083a237e981e3c48ebe2cf8b4609f98322bd84d231b84320bc86fa01a85bd005c00a003800610d80124f597920008346006802a5fe89ca0618b762e38dea36b8e423b680164b681c6419402b0018012003824a60c865e4f597920c584c2357814a60789c609d802a5c982d608780ee0e68359006c006004800e002824a60c84364f597920c584c235797e200697fa278802e4b699ee60389ea3b897260ac8c6e00f80e2607400b003800610d80124f597920009836338800a5fe8b763778dea6e0856636b8e423b687d2566801a5f880164b681ce3e58d3660c853a007c3025c940172e38186272852e20a928e0849b7a12d877a1ce873e02481b603180d22a580160e7401b0048002001800e5e48b7637a8eda2e3818627293d60c581f6206981e1de8c5e1a29bce2938fb660c826a239802a0069725002c00600380125e4983633889ee10d93d60c5800a0e4839a0738046052885e607887a2718c1208e8dde3798c163a184de34d873602998321a2811200787a658c972608c85ee19080dd011c00e0028392004800660d97e234e89ee003800600493d65e483161308d5e311801e5c98c760ac803e60780f607e8c7e321822d00fc92e3048dde3798b3e13780f1007cc46280800e0db82d619498e623e899e26a810a238812a0ee8405002c012001800e60d84364f597920c58002007814a6078c1209d823a12b8de637a8c1656684de36b9696029980e1a28d3660c800a4b6807e05d852e20485566758219002c00600380125e493d612b959a002834a5c9401f2788012001800e60d93d65e48316000802e4b6801e56680aa1f484ae37d981e10e8e3a1ae8d3a0a09a4609a858e198832e1259a8d00ccbaa01e402f004800e00197e224b84365e4800205d852e035808239a89c60868aaa6078daa09a8c5e3af88ba0a0868a3ec9831007c00e001801260d84360d2972634e800e00180125e4800207393d631d864233883161308d5e002981e0a09bce09a829a1a281c200797fa0618b8e0d08dde37a85663b687ce2fc8779007dbce1a282820a289de311800e00193d631d97921908ce21308d5e05297e224b801e6038bb620086c61f3808e3f5401f65e884a02e84da0158251002c00e00180125e480020738ce227b831621e89c609d800a5fe81f60d097e23778e8616987360fe400b0048002001800e5e4864231d89c609d801e247887a31182b233889ee0c584c235789e200297e225496966038bb61f38fd23f58fda3b280a236d8f5a1ed8d022e88b9e2c28dd1007cce20c58bf61f38fd210e8e3a0f0833d002c012247887a0ac81ce31d89e2311800e00184c23578f4e04a836a2bb89aa0ee8d0e2df8b9e2c28cca23881d26038bb62008e1e3e28bfd001c00a00480063568d5603a9526546400700280123568d5600180ea4cf94b25468c4617299ce092827e18886562f5944e50e950253d831e014822651987fe05c94dd006c2d619485a9002c00a0078019009c2c223988fe04081da02c851d006c00a4cd94d200694da00b943e10082aa00294a60c78cee0008026497852e20e8c4632085ca67386222ea8f320898dfe5328f5a277893e374401b0028019009c00a009801f534801e5498401009c00a00c94c226e933624994a653488222828f366e08d425368cee009943e2c08f32523862266940270028026534403300294d2100800a00b943e534801e33b9336529907217299ce0ee86223cc9b823cd99ee19994c6143880a16181ee0a094c900bc00a534801e009c24a10040232e18bae33a874211b8b55007c00a536801b35094d1002c02600689be000831600781520ce843a3ce800a5ff845e656815601c8d86608400b0078316006800a000800e353806600c804a00f8085007c316006800a26f80021d88022567845e05d847e377843a6e08f3a2c088ca02797e605284220f6880e6048d2e017804600740231d883160068002003802e361805e1089526008848d00bc066353801a000800e021802e123806e4f7402f33b83ba278800a27f88be31185ca34386222e7802e))) (q (q (ReplayFast.packedGroup 4 0x3801e4b68436006801633b84c2357996660388120ec8552566401f002801a255801600380060049792000803a043959a00897fa2dd8dde6e08b020079725008c0060038012002801a00e959a0438956361981e005952660c891a10d89c621e97920c58002465919e21799ee603801e5c98b020d88df61b086d61b4843a6d487220ce83361a2818205a82722268d7a3078c1a0088f19007cc9a19582ca16a8695006c006004800e002801610d8d8660789c65e480021308d5e5f8801e5fe801a4b6852e39a847e0dd8dde37a80da6e08dae58c804206a8a1a5c98b02566865e3e480263f3401f0618b762e381a1006c00600380120028016016959a54998325f88d86607891a21e979267b980e1b1836200b4017003800610d80120028d8660789c621e97920c5800260d89ee33880165fe81862dd8b8e3778dea1698e8636b8eda3d6980e1cd849a5f889561b689924b6852e20a9b7a010877a02d81aa1a2872a1f98aee69f40170038006004983610d800a361981e2719792000801600692da11f8dde6e08bda007959a02a86aa0d482da603401f0048002001800e0028d8660789c65e4847e377856614b8ce21308d5e0b096966038bb62048d360dd9832) (ReplayFast.packedGroup 2 0x357933a005944a18a80523d784f651885e60139495005c002003800600494ce10d824a13d4013003800600094ce10d8d46545400b54984f5000c012001800e0028d8660789c65e4800210d801600792da11f8dea36b8eda00697fa20a928e01087361ce81aa018980d006c0120008006)) (ReplayFast.packedGroup 1 0x12003800610d8002533800a004800e0018002533947a10d852a52b84c2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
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
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  intro h16 h64 h78 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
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
  have good : Claims4 f s26650 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [7,55] [16] 1 0 (by decide)) u120 120),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u87 Z980 87),(zp true [11,37,62] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2055,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2055,Z2055⟩,bk49.2.2.2.1.2.1⟩,⟨⟨Z181,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z181,Z181⟩,⟨(R u87 Z1193 87),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u78 78) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u126 (R u94 (zu 61 1 [60,53,29] (by decide)) 94) 126)⟩,⟨⟨Z360,(zp true [41,62] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1433,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u86 86) u120 120),Z1433,Z1433⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,38,55] [] 0 0 (by decide)) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1861,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1861,Z1861⟩,⟨Z2648,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1022,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z2076,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2076,Z2076⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [26,59] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1222 u23 23),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩,⟨⟨Z398,(R (zp true [7,11,55] [] 0 0 (by decide)) u120 120),Z398,Z398⟩,⟨Z1585,(R (zp true [19,41,55] [] 0 0 (by decide)) u120 120),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 21 3 (by decide))⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [26,37,55] [] 0 0 (by decide)) u120 120),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,bk49.2.2.1.1.2.2,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1084 87),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [37,55,62] [] 0 0 (by decide)) u120 120),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z264,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z264,Z264⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk109.1.2.2.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z484 u26 26),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 30 0 (by decide))⟩,⟨⟨Z810,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z810,Z810⟩,⟨Z1969,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),Z1969,Z1969⟩,(zu 53 0 [52,55,37] (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z150,(zp true [14,37] [32] 0 1 (by decide)),Z150,Z150⟩,⟨(R u87 Z1177 87),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨bk43.2.1.1.1.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u120 120),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z331,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z331,Z331⟩,⟨Z1385,(zp true [14,38,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1784,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u120 120),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 35 3 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2017,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z2017,Z2017⟩,(zu 54 1 [52,62,38] (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z991,(zp true [11,41,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z2059,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u96 96) u120 120),Z2059,Z2059⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z186,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z186,Z186⟩,⟨(R u87 Z1199 87),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z377 u16 16),(zp true [47,59] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1479,(zp true [19,26,47] [] 0 0 (by decide)),Z1479,Z1479⟩,⟨Z2479,(zp false [5,17,20] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 17 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,41,55] [] 0 0 (by decide)) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1876,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1876,Z1876⟩,(zu 51 1 [50,35,19] (by decide)),(zb 42 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [11,62] [32] 0 1 (by decide)),Z35,Z35⟩,⟨(R Z1036 u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2082,(zp true [35,47,62] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u87 Z1233 87),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z403,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z403,Z403⟩,⟨(R u87 Z1615 87),(R (zp true [19,55,59] [] 0 0 (by decide)) u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [11,14,47] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk109.1.1.2.1.2,(zp true [26,38,59] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk49.2.1.2.2.1,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [13,55] [16] 0 0 (by decide)) u78 78) u120 120),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1099,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z2155,(zp true [38,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z286,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z286,Z286⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 2 3 (by decide))⟩,⟨⟨Z500,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z500,Z500⟩,⟨Z1754,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u86 86) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1982,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),Z1982,Z1982⟩,(zu 53 0 [49,37,21] (by decide)),(zb 55 3 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [14,55] [32] 0 1 (by decide)) u120 120),Z158,Z158⟩,⟨(R u87 Z1181 87),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u78 78) u96 96) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z335,(zp true [35,62] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R Z1408 u92 92),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u90 Z923 90),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2038,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2038,Z2038⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87),(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1001,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1001,Z1001⟩,⟨Z2063,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u96 96) u120 120),Z2063,Z2063⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62)⟩,⟨⟨Z192,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z192,Z192⟩,⟨Z1214,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1214,Z1214⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z381,(R (zp true [55,59] [16] 0 0 (by decide)) u120 120),Z381,Z381⟩,⟨Z1572,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1572,Z1572⟩,⟨(R Z2485 u128 128),(zp false [5,17,53] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 18 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,47,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1885,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,(zu 51 1 [59,35,19] (by decide)),(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2090,(zp true [37,41,47] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨Z247,(R (R (zp true [28,55] [32] 0 0 (by decide)) u93 93) u120 120),Z247,Z247⟩,⟨Z1267,(zp true [14,26,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk45.1.2.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z429,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z429,Z429⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z753,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z753,Z753⟩,⟨Z1943,(zp true [26,41,59] [] 0 0 (by decide)),Z1943,Z1943⟩,bk113.2.2.1.1.2.1,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1107,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z2178,(R (zp true [38,55,62] [] 0 0 (by decide)) u120 120),Z2178,Z2178⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1361,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1361,Z1361⟩,⟨bk109.1.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z512,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z512,Z512⟩,⟨Z1773,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),Z1773,Z1773⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,26,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1990,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u93 93) u120 120),Z1990,Z1990⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [14,62] [32] 0 1 (by decide)),Z162,Z162⟩,⟨(R u87 Z1185 87),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,30] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u87 Z343 87),(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,(R (zp true [14,55,59] [] 0 0 (by decide)) u120 120),Z1418,Z1418⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 13 1 (by decide))⟩,⟨⟨Z565,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z565,Z565⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z957 u23 23),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2047,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2047,Z2047⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64),(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1006,(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),Z1006,Z1006⟩,⟨Z2067,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2067,Z2067⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [26,55] [16] 0 0 (by decide)) u120 120),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1218,(R (zp true [14,19,55] [] 0 0 (by decide)) u120 120),Z1218,Z1218⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z393,(R (zp true [55,62] [16] 1 0 (by decide)) u120 120),Z393,Z393⟩,⟨Z1578,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [7,59,62] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1889,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1889,Z1889⟩,(zl 51 1 [50,49,59,35,19] (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1063 u23 23),(R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86) u93 93),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2100 u120 120),(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Z258,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z258,Z258⟩,⟨(R Z1279 u26 26),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z466,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z466,Z466⟩,⟨(R u64 Z1643 64),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.1.1,(zp false [5,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 27 3 (by decide))⟩,⟨⟨Z774,(R (zp true [11,19,55] [] 0 0 (by decide)) u120 120),Z774,Z774⟩,⟨Z1964,(zp true [26,47,62] [] 0 0 (by decide)),Z1964,Z1964⟩,bk113.2.2.1.2.2.1,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),Z139,Z139⟩,⟨(R Z1119 u30 30),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93) u120 120),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2204,(zp true [41,47,62] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z309,(R (R (zp true [31,55] [32] 0 1 (by decide)) u96 96) u120 120),Z309,Z309⟩,⟨Z1367,(zp true [14,35,62] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨Z2329,(zp false [3,9,39] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 7 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,26,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1779,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1995,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u93 93) u120 120),Z1995,Z1995⟩,(zu 54 0 [55,50,38] (by decide)),(zb 58 3 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),Z175,Z175⟩,⟨(R u87 Z1189 87),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z353,(R (zp true [41,55] [16] 1 0 (by decide)) u120 120),Z353,Z353⟩,⟨Z1423,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [7,35,62] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1850,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1850,Z1850⟩,⟨Z2640,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z2640,Z2640⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u87 Z967 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2051,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [7,55] [32] 0 1 (by decide)) u120 120),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z986,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z986,Z986⟩,⟨Z2056,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z2056,Z2056⟩,bk49.2.2.2.1.1⟩,⟨⟨Z183,(R (R (zp true [21,55] [16] 1 0 (by decide)) u86 86) u120 120),Z183,Z183⟩,⟨(R u87 Z1194 87),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u126 (R u94 (zu 61 1 [57,53,29] (by decide)) 94) 126)⟩,⟨⟨Z366,(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),Z366,Z366⟩,⟨(R Z1435 u26 26),(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2435,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [7,38,59] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1862,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z1862,Z1862⟩,⟨Z2650,(zp false [33,39,51] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [11,59] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1028,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z2077,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),Z2077,Z2077⟩,(R u126 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 126)⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1223 u23 23),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u86 86) u120 120),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩,⟨⟨Z399,(zp true [7,11,59] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1588,(R (zp true [19,47,55] [] 0 0 (by decide)) u120 120),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 21 5 (by decide))⟩,⟨⟨Z724,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨bk45.1.2.1.1.1,(zp true [26,37,59] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,bk49.2.1.2.2.2.2,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [37,59,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z267,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z267,Z267⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk109.1.2.2.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u90 Z488 90),(R (zp true [7,19,55] [] 0 0 (by decide)) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u86 86) u93 93) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z812,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z812,Z812⟩,⟨Z1972,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),Z1972,Z1972⟩,(zu 53 0 [52,55,21] (by decide)),(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z152,(zp true [14,41] [32] 0 1 (by decide)),Z152,Z152⟩,⟨(R u87 Z1178 87),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z332 87),(R (zp true [31,62] [32] 0 0 (by decide)) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1397,(zp true [14,41,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2018,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),Z2018,Z2018⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z994,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z994,Z994⟩,⟨Z2060,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z2060,Z2060⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z187,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z187,Z187⟩,⟨Z1201,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z378 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1484,(R (zp true [19,26,55] [] 0 0 (by decide)) u120 120),Z1484,Z1484⟩,⟨(R Z2482 u128 128),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 17 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,41,59] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1879,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,(zu 51 1 [49,59,35] (by decide)),(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1037 u92 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2084,(R (zp true [35,55,59] [] 0 0 (by decide)) u120 120),Z2084,Z2084⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z405,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z405,Z405⟩,⟨(R u87 Z1616 87),(R (zp true [19,55,62] [] 0 0 (by decide)) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,24,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,38,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zl 52 0 [53,54,60,36,20] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [13,55] [16] 1 0 (by decide)) u78 78) u120 120),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1101,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z2175,(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),Z2175,Z2175⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [33,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u90 Z501 90),(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1756,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),Z1756,Z1756⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 31 3 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1985,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u93 93) u96 96) u120 120),Z1985,Z1985⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u62 62),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [14,59] [16] 1 0 (by decide)),Z159,Z159⟩,⟨(R u87 Z1182 87),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2225 43),(zp false [3,17] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),(zp true [37,41] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1409 u92 92),(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [3,23,54] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 11 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u90 Z924 90),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2043,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z2043,Z2043⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1002,(zp true [11,47,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z2064,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2064,Z2064⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z193,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z193,Z193⟩,⟨Z1215,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1215,Z1215⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z384,(R (zp true [55,59] [16] 1 0 (by decide)) u120 120),Z384,Z384⟩,⟨Z1573,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,47,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1886,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120),(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u120 120),Z1042,Z1042⟩,⟨Z2093,(R (zp true [37,41,55] [] 0 0 (by decide)) u120 120),Z2093,Z2093⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z249,(R (R (zp true [28,55] [32] 0 1 (by decide)) u93 93) u120 120),Z249,Z249⟩,⟨(R Z1275 u26 26),(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk45.2.1.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨Z455,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u78 78) u120 120),Z455,Z455⟩,⟨Z1630,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u86 86) u120 120),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨Z756,(zp true [11,19,26] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1944,(zp true [26,41,62] [] 0 0 (by decide)),Z1944,Z1944⟩,bk113.2.2.1.1.1,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z113,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z113,Z113⟩,⟨Z1108,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93) u96 96),Z1108,Z1108⟩,⟨Z2201,(zp true [38,59,62] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 59 0 [58,57,63] (by decide)) 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [31,55] [16] 0 0 (by decide)) u96 96) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1362,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1362,Z1362⟩,⟨bk109.1.2.1.1.2,(zp false [3,5,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 7 1 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1774,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u86 86) u96 96) u120 120),Z1774,Z1774⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1991,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z1991,Z1991⟩,(R (R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86) u120 120),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),Z172,Z172⟩,⟨(R u87 Z1186 87),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk107.2.1.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk45.2.2.1.2.2.2⟩,⟨⟨Z344,(zp true [38,59] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1419,(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),Z1419,Z1419⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,30,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 13 2 (by decide))⟩,⟨⟨Z573,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z573,Z573⟩,⟨Z1837,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 1 (by decide))⟩,⟨⟨(R Z958 u23 23),(zp true [11,35,41] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2048,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u96 96) u120 120),Z2048,Z2048⟩,(zu 55 0 [54,53,23] (by decide)),(zp true [7,11] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,47] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1007,(zp true [11,59,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z2068,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2068,Z2068⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1219,(zp true [14,19,59] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩,⟨⟨Z394,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),Z394,Z394⟩,⟨Z1579,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1579,Z1579⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1890,(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),Z1890,Z1890⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1064 u23 23),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2101 u120 120),(zp true [37,47,59] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z261,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z261,Z261⟩,⟨(R u90 Z1283 90),(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z472,(R (zp true [7,14,55] [] 0 0 (by decide)) u120 120),Z472,Z472⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (zp true [21,28,35] [] 0 0 (by decide)) u86 86) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2521 113),(zp false [5,51,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 27 5 (by decide))⟩,⟨⟨Z775,(zp true [11,19,59] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1965,(R (zp true [26,55,59] [] 0 0 (by decide)) u120 120),Z1965,Z1965⟩,bk113.2.1.2.2.2.1,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z141,Z141⟩,⟨(R Z1121 u30 30),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2205,(R (zp true [41,55,59] [] 0 0 (by decide)) u120 120),Z2205,Z2205⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z326 u23 23),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1369,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1369,Z1369⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 8 1 (by decide))⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1780,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u86 86) u120 120),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1997,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z1997,Z1997⟩,(zu 54 0 [55,62,38] (by decide)),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),Z177,Z177⟩,⟨(R u87 Z1190 87),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u78 78) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z354,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z354,Z354⟩,⟨Z1430,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1430,Z1430⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,37,55] [] 0 0 (by decide)) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1853,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u86 86) u120 120),Z1853,Z1853⟩,⟨Z2645,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2645,Z2645⟩,(zb 39 1 (by decide))⟩,⟨⟨(R u87 Z968 87),(zp true [11,37,47] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2052,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z2052,Z2052⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64),(zp true [7,35] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zp true [7,59] [16] 1 0 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z989,(zp true [11,38,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z2057,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2057,Z2057⟩,bk49.2.2.2.2.2.1⟩,⟨⟨Z184,(R (R (zp true [21,55] [32] 0 1 (by decide)) u86 86) u120 120),Z184,Z184⟩,⟨(R u87 Z1196 87),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2241 107),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u94 (zu 61 1 [53,45,29] (by decide)) 94) 126)⟩,⟨⟨(R Z374 u16 16),(R (zp true [47,55] [32] 0 0 (by decide)) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1437 u26 26),(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R Z2457 u16 16),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(zp true [7,38,62] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1863,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u93 93) u120 120),Z1863,Z1863⟩,⟨Z2652,(zp false [39,51,53] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1031,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z2079,(zp true [35,41,62] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1224 u23 23),(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z401,(zp true [7,11,62] [] 0 0 (by decide)),Z401,Z401⟩,⟨Z1591,(zp true [19,47,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1913,(zp true [26,37,62] [] 0 0 (by decide)),Z1913,Z1913⟩,bk49.2.2.1.2.2.1,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1096,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1096,Z1096⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z270,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z270,Z270⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u90 Z495 90),(zp true [7,19,62] [] 0 0 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1731,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z821,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z821,Z821⟩,⟨Z1975,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),Z1975,Z1975⟩,(zu 53 0 [52,37,21] (by decide)),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨Z154,(zp true [14,47] [32] 0 1 (by decide)),Z154,Z154⟩,⟨(R u87 Z1179 87),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨bk43.1.2.2.1.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z333,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z333,Z333⟩,⟨Z1401,(R (zp true [14,41,55] [] 0 0 (by decide)) u120 120),Z1401,Z1401⟩,⟨bk45.2.1.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 36 5 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2020,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u93 93) u120 120),Z2020,Z2020⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z995,(zp true [11,41,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z2061,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z2061,Z2061⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z189,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z189,Z189⟩,⟨Z1212,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u120 120),Z1212,Z1212⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z379 u16 16),(zp true [47,62] [16] 1 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1489 u30 30),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2483,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2483,Z2483⟩,(zb 17 4 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [7,41,62] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1882,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,(zu 51 1 [49,59,19] (by decide)),(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2086,(R (zp true [35,55,62] [] 0 0 (by decide)) u120 120),Z2086,Z2086⟩,(R u126 (R u90 (zu 57 1 [61,49,25] (by decide)) 90) 126)⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1254,(zp true [14,26,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.2.2.1.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1617,(zp true [19,59,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z750,(zp true [11,14,59] [] 0 0 (by decide)),Z750,Z750⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.2.1.2.1,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (R (zp true [13,55] [32] 0 0 (by decide)) u78 78) u120 120),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1102,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u78 78) u120 120),Z1102,Z1102⟩,⟨Z2176,(zp true [38,47,59] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z295 u78 78),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u86 86) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1768,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),Z1768,Z1768⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1986,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),Z1986,Z1986⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u62 62),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [14,59] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R u87 Z1183 87),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u87 Z340 87),(zp true [37,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1410 u92 92),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u96 96) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2044,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2044,Z2044⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120),(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1003,(zp true [11,47,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z2065,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z2065,Z2065⟩,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨Z194,(zp true [26,35] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1216,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1216,Z1216⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z387,(R (zp true [55,59] [32] 0 0 (by decide)) u120 120),Z387,Z387⟩,⟨Z1575,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨bk49.1.1.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,55,59] [] 0 0 (by decide)) u120 120),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1887,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1887,Z1887⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120),(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1050,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1050,Z1050⟩,⟨(R Z2098 u120 120),(zp true [37,41,59] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z255,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z255,Z255⟩,⟨(R Z1276 u26 26),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨Z459,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u64 Z1632 64),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,30,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z772,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z772,Z772⟩,⟨Z1950,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z1950,Z1950⟩,bk113.2.2.2.1.1,(zb 52 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1111,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1111,Z1111⟩,⟨Z2202,(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),Z2202,Z2202⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z300,(R (R (zp true [31,55] [16] 1 0 (by decide)) u96 96) u120 120),Z300,Z300⟩,⟨Z1364,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1364,Z1364⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 7 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,26,55] [] 0 0 (by decide)) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1775,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1993,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u93 93) u120 120),Z1993,Z1993⟩,(m.sepC 54 (by decide)),(zb 57 5 (by decide))⟩⟩,⟨⟨⟨Z173,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),Z173,Z173⟩,⟨(R u87 Z1187 87),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u87 Z346 87),(zp true [38,62] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1420,(zp true [14,59,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,33,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 13 3 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,35,55] [] 0 0 (by decide)) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1841,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u86 86) u120 120),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨(R Z959 u23 23),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2049,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64),(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1016,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z2069,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u120 120),Z2069,Z2069⟩,(R u126 (R u90 (zu 57 1 [56,61,25] (by decide)) 90) 126)⟩,⟨⟨bk1.2.2.2.1.1,(R (zp true [26,55] [32] 0 0 (by decide)) u120 120),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1220,(zp true [14,19,62] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z396,(zp true [59,62] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1582,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk49.1.2.1.1.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,(zb 20 3 (by decide))⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨bk45.1.1.2.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1065 u23 23),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [37,47,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 58 0 [59,56,62,50,26] (by decide))⟩,⟨⟨Z262,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z262,Z262⟩,⟨(R u90 Z1284 90),(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk45.1.2.1.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z477,(zp true [7,14,59] [] 0 0 (by decide)),Z477,Z477⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 28 0 (by decide))⟩,⟨⟨Z776,(zp true [11,19,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1966,(R (zp true [26,55,62] [] 0 0 (by decide)) u120 120),Z1966,Z1966⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 54 1 (by decide))⟩⟩,⟨⟨⟨Z146,(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),Z146,Z146⟩,⟨(R u87 Z1175 87),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2206,(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),Z2206,Z2206⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z328,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z328,Z328⟩,⟨Z1371,(zp true [14,37,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.2.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 8 2 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1781,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1781,Z1781⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u93 93) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z2012,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),Z2012,Z2012⟩,(zu 54 0 [52,62,38] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),Z178,Z178⟩,⟨(R u87 Z1191 87),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z356,(zp true [41,59] [16] 1 0 (by decide)),Z356,Z356⟩,⟨Z1431,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [7,37,59] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1858,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u86 86) u120 120),Z1858,Z1858⟩,⟨Z2646,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z2646,Z2646⟩,(zb 41 0 (by decide))⟩,⟨⟨Z970,(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),Z970,Z970⟩,⟨Z2053,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z2053,Z2053⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64),(zp true [7,41] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zp true [7,62] [16] 1 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z990,(zp true [11,38,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z2058,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z2058,Z2058⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z185,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z185,Z185⟩,⟨(R u87 Z1197 87),(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2242,(zp false [5,30] [46] 0 1 (by decide)),Z2242,Z2242⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨(R Z375 u16 16),(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1477,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨Z2476,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2476,Z2476⟩,(zb 17 1 (by decide))⟩,⟨⟨Z618,(zp true [7,41,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1875,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1875,Z1875⟩,(zu 51 1 [50,59,19] (by decide)),(zb 42 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [11,62] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u78 78) u120 120),Z1034,Z1034⟩,⟨Z2080,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),Z2080,Z2080⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1226 u23 23),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z402,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z402,Z402⟩,⟨(R Z1594 u23 23),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk109.1.1.2.1.1,(R (zp true [26,38,55] [] 0 0 (by decide)) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk49.2.2.1.2.1,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1098,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1098,Z1098⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [38,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z277,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z277,Z277⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk109.2.1.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 2 2 (by decide))⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [7,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1742,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u93 93),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 1 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1981,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z1981,Z1981⟩,(zu 53 0 [55,37,21] (by decide)),(zb 55 1 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [14,55] [16] 1 0 (by decide)) u120 120),Z156,Z156⟩,⟨(R u87 Z1180 87),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u120 120),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u87 Z334 87),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1407 u92 92),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u86 86) u120 120),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2021,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u93 93) u120 120),Z2021,Z2021⟩,(zu 54 1 [50,62,38] (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,(zp true [11,41,62] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z2062,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z2062,Z2062⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z191,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z191,Z191⟩,⟨Z1213,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u120 120),Z1213,Z1213⟩,⟨bk43.2.1.2.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z380,(zp true [47,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R Z1490 u30 30),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R Z2484 u128 128),(zp false [5,17,30] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 18 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,47,55] [] 0 0 (by decide)) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1884,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,(zu 51 1 [49,35,19] (by decide)),(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1040 u92 92),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2088,(zp true [35,59,62] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u126 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 126)⟩,⟨⟨Z244,(R (R (zp true [28,55] [16] 0 0 (by decide)) u93 93) u120 120),Z244,Z244⟩,⟨Z1266,(zp true [14,26,38] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u87 Z1618 87),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z752,(zp true [11,14,62] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1939,(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),Z1939,Z1939⟩,bk113.2.2.1.1.2.2,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [13,55] [32] 0 1 (by decide)) u78 78) u120 120),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1105,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z2177,(R (zp true [38,55,59] [] 0 0 (by decide)) u120 120),Z2177,Z2177⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1360,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1770,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z1770,Z1770⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1988,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),Z1988,Z1988⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126),(zb 57 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [14,62] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R u87 Z1184 87),(R (R (zp true [13,35,55] [] 0 0 (by decide)) u78 78) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z341,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),Z341,Z341⟩,⟨(R Z1411 u92 92),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 13 0 (by decide))⟩,⟨⟨Z559,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z559,Z559⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u86 86) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 37 5 (by decide))⟩,⟨⟨Z936,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z2046,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2046,Z2046⟩,(zu 55 0 [54,53,51] (by decide)),(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1004,(R (zp true [11,55,59] [] 0 0 (by decide)) u120 120),Z1004,Z1004⟩,⟨Z2066,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u120 120),Z2066,Z2066⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1217,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1217,Z1217⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z390,(R (zp true [55,59] [32] 0 1 (by decide)) u120 120),Z390,Z390⟩,⟨Z1576,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [7,55,62] [] 0 0 (by decide)) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1888,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1888,Z1888⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120),(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1051,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1051,Z1051⟩,⟨(R Z2099 u120 120),(zp true [37,41,62] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z256,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z256,Z256⟩,⟨(R Z1278 u26 26),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk45.1.2.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z463,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z463,Z463⟩,⟨(R u64 Z1634 64),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 27 1 (by decide))⟩,⟨⟨Z773,(zp true [11,19,47] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1962,(zp true [26,47,59] [] 0 0 (by decide)),Z1962,Z1962⟩,bk113.2.2.1.2.2.2,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1114,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),Z1114,Z1114⟩,⟨Z2203,(zp true [41,47,59] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z304,(R (R (zp true [31,55] [32] 0 0 (by decide)) u96 96) u120 120),Z304,Z304⟩,⟨Z1365,(zp true [14,35,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 Z2328 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 7 3 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1778,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1994,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1994,Z1994⟩,(zu 54 0 [55,52,38] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),Z174,Z174⟩,⟨(R u87 Z1188 87),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,51] [40] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨Z348,(zp true [41,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1421,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1421,Z1421⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [7,35,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1847,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1847,Z1847⟩,⟨Z2628,(zp false [20,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 38 3 (by decide))⟩,⟨⟨(R Z962 u23 23),(zp true [11,35,59] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2050,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2050,Z2050⟩,(zu 55 0 [54,51,23] (by decide)),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u120 120),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1019,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1019,Z1019⟩,⟨Z2075,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u120 120),Z2075,Z2075⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1221,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1221,Z1221⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z397,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z397,Z397⟩,⟨Z1584,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(zp false [5,23,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 5 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨bk45.1.1.2.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(m.sepC 52 (by decide)),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1068 u23 23),(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u78 78) u86 86) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [37,55,59] [] 0 0 (by decide)) u120 120),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z263,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z263,Z263⟩,⟨(R Z1306 u93 93),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u93 93) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2312 45),(zp false [23,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [7,14,62] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,28,41] [] 0 0 (by decide)) u86 86) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z808,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z808,Z808⟩,⟨Z1967,(zp true [26,59,62] [] 0 0 (by decide)),Z1967,Z1967⟩,(m.sepC 53 (by decide)),(zb 54 2 (by decide))⟩⟩,⟨⟨⟨Z148,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z148,Z148⟩,⟨(R u87 Z1176 87),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨bk43.1.2.2.2.1.2,(zp true [41,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z330,(R (zp true [31,62] [16] 0 0 (by decide)) u96 96),Z330,Z330⟩,⟨Z1383,(zp true [14,37,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u93 93) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1782,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z883,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z883,Z883⟩,⟨Z2015,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u120 120),Z2015,Z2015⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z179,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z179,Z179⟩,⟨(R u87 Z1192 87),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z357,(zp true [41,59] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1432,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,9,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z602,(zp true [7,37,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1859,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z1859,Z1859⟩,⟨Z2647,(zp false [23,51,57] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp true [11,37,59] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2054,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u96 96) u120 120),Z2054,Z2054⟩,(zl 55 0 [54,53,51,39,23] (by decide)),(zp true [7,41] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
