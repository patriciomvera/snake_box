import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s39341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007273) (lf 8707655914397899292686) (lf 57349)) (node (lf 10551960982613777399822) (lf 107214866432028) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 1008898681950502940) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843417) (lf 9372081028500401651824) (lf 1843417) (lf 1843417))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 855781796473192498) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 918841538581725238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 1144037459110920220) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843417) (lf 1098994317488193556) (lf 1843417) (lf 1843417))) (node (node (lf 113809185431687) (lf 3178821) (lf 8707664940288851722288) (lf 113809185431687)) (node (lf 12819243179) (lf 864770297587531792) (lf 12819243179) (lf 12819243179)) (node (lf 8560262138234951729288) (lf 8265006128515753967656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 1062965522482430002) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579221) (lf 1134990677302804504) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174882961) (lf 8265096208204882935862) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792527921200) (lf 6493920523659648335884) (lf 1657386792527921200) (lf 1657386792527921200)))) (node (node (node (lf 1597579) (lf 17114816699) (lf 8707601874500905631764) (lf 1597579)) (node (lf 123705863954585) (lf 138546786885660) (lf 123705863954585) (lf 123705863954585)) (node (lf 483357) (lf 864791188308672540) (lf 483357) (lf 483357)) (node (lf 1810643) (lf 1044957718224109576) (lf 1810643) (lf 1810643))) (node (node (lf 110512261177481) (lf 3522835) (lf 1071986464424575084) (lf 110512261177481)) (node (lf 57728185999397) (lf 900825489529700416) (lf 57728185999397) (lf 57728185999397)) (node (lf 55530505183301) (lf 7084369466302363254814) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 129757338665068) (lf 1990891) (lf 1990891))) (node (node (lf 1225005488064806924) (lf 3408207) (lf 9003074055346641010738) (lf 1225005488064806924)) (node (lf 16040386703) (lf 8855193839290336739344) (lf 16040386703) (lf 16040386703)) (node (lf 12249052438445024641036) (lf 7822239241346715402292) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 1071986467847127148) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 107214866432035) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 9371756720948718764056) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 9298086856935755857978) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175145137) (lf 6125057699778824273932) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 10000343173) (lf 14093884496544902398014) (lf 801730904363253796) (lf 10000343173)) (node (lf 417827) (lf 1080971123556745246) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 1135009369000722460) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 122604942196748) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3178789) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 1044931881915957412) (lf 918844288233209928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 9371810767442782191646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 122606687027238) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715085) (lf 3375457) (lf 10805715085) (lf 10805715085)) (node (lf 62125695639569) (lf 9371783738148436525072) (lf 62125695639569) (lf 62125695639569)) (node (lf 130306960629957) (lf 9298023803242437673012) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416036) (lf 882793497022201864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10330428896601853558792) (lf 878307490117713936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 7822338327135587500096) (lf 974931) (lf 974931)) (node (lf 16980549875) (lf 8560054939110678544396) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11208302727) (lf 2072817) (lf 801734202898137130) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 837768497676632116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 1144024264971190300) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1004399483456716814) (lf 794719) (lf 794719))) (node (node (lf 112159850864778) (lf 3277107) (lf 1062940778772758566) (lf 112159850864778)) (node (lf 2885984269) (lf 1144030866671910996) (lf 2885984269) (lf 2885984269)) (node (lf 57729259970569) (lf 9371756729744811786280) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1071979318270083114) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 3285391) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 9298113855443775946768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 7084387493895012302902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 8707628889501600137224) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080612379) (lf 900827138058944536) (lf 2080612379) (lf 2080612379)) (node (lf 31339772715033) (lf 810734797835190300) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 9298239982621621616704) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 8707718963693170966540) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056315) (lf 792721505279934484) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 109964249595932) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078634) (lf 819754091852234780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777817) (lf 116009215262728) (lf 1777817) (lf 1777817))) (node (node (lf 92918464454791) (lf 3211529) (lf 127554087092280) (lf 92918464454791)) (node (lf 22542605918217) (lf 1144021519950659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575601) (lf 6641584558137745408030) (lf 12953575601) (lf 12953575601)) (node (lf 942183) (lf 116009886548010) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3293509) (lf 1062946276330897456) (lf 10671480971)) (node (lf 11879637135) (lf 1008885487810871312) (lf 11879637135) (lf 11879637135)) (node (lf 5302214667) (lf 7822320299542938452008) (lf 5302214667) (lf 5302214667)) (node (lf 16175145161) (lf 127558314950712) (lf 16175145161) (lf 16175145161))) (node (node (lf 954846693886673028) (lf 3416479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852171315) (lf 9297870665461944008728) (lf 7852171315) (lf 7852171315)) (node (lf 1080977173958426768) (lf 7379562422871689527354) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 132507192107185) (lf 9002677717688710758412) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1089541) (lf 2072701) (lf 792714902036152340) (lf 1089541)) (node (lf 106113677861009) (lf 139648916504604) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362510365) (lf 954863182198259740) (lf 4362510365) (lf 4362510365)) (node (lf 1827019) (lf 950340894631034892) (lf 1827019) (lf 1827019))) (node (node (lf 7379454313395251101828) (lf 3293461) (lf 8707610890496253411364) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 927847087293972544) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 9297978755151535980574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 950352990869733412) (lf 1990819) (lf 1990819))) (node (node (lf 88520417992845) (lf 3375445) (lf 8781695118660283990078) (lf 88520417992845)) (node (lf 1071961176731369614) (lf 7822230214356251344912) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13758980293) (lf 7084387492795500675124) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 6051162634893771505672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 878285499884830736) (lf 10268893319) (lf 10268893319)) (node (lf 134152566751380) (lf 9297978751853001097240) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726248130400632852) (lf 9371900854828492554298) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 7010501415318493364236) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11074117765) (lf 17114816759) (lf 1044925284241702948) (lf 11074117765)) (node (lf 1466531) (lf 1135014319085289502) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 927847081589604380) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 1062965519932293132) (lf 8389369941) (lf 8389369941))) (node (node (lf 1155085) (lf 3326245) (lf 1044925280483213348) (lf 1155085)) (node (lf 1044931881915941000) (lf 1135017070347386952) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302198343) (lf 9371873817837565493278) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1071979318001647654) (lf 15638241445) (lf 15638241445))) (node (node (lf 11879456905) (lf 3490145) (lf 11879456905) (lf 11879456905)) (node (lf 11879653521) (lf 7822284257551779889168) (lf 11879653521) (lf 11879653521)) (node (lf 8707854107422429315212) (lf 9371846808334429126708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 6125057697579801018376) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10330573028832560971784) (lf 1008913528579162128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 8855355973274968883224) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 7822347334334842257472) (lf 581655) (lf 581655)) (node (lf 139104664576181) (lf 6567833600744187363340) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7305658333200028598407) (lf 16980385985) (lf 1044928582776586282) (lf 7305658333200028598407)) (node (lf 10847144912192706764834) (lf 864790088998453300) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551866551) (lf 1135019264605519900) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 1062965520066510862) (lf 1843423) (lf 1843423))) (node (node (lf 43431850270731) (lf 3178809) (lf 7231916403891613597738) (lf 43431850270731)) (node (lf 401445) (lf 1135039060579942512) (lf 401445) (lf 401445)) (node (lf 12101532535098123517960) (lf 7600878305864728363048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 116010288349232) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816485367955) (lf 711652306021744664) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893214353) (lf 9371783759039157452854) (lf 13893214353) (lf 13893214353)) (node (lf 17114718439) (lf 8707655911099364409352) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959676955) (lf 1008913529116033048) (lf 3959676955) (lf 3959676955)) (node (lf 35737953443865) (lf 918821190502694940) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 9298239987019668127816) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 9003074034455920082956) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 1044923084413141012) (lf 1335429)) (node (lf 105014032031887) (lf 116553869975580) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 918833285130780700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 950352988990685192) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 3244301) (lf 1044939577892864062) (lf 84122371432581)) (node (lf 57727649128487) (lf 918841538850160698) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 8264898036627138740254) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 14161281080) (lf 1925349) (lf 1925349))) (node (node (lf 13892837519) (lf 3424585) (lf 8707718983484380266544) (lf 13892837519)) (node (lf 16040468623) (lf 6198817656675055681552) (lf 16040468623) (lf 16040468623)) (node (lf 13758980235) (lf 9298113868637915480104) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1044957721847988286) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087250813060) (lf 3408255) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7852204085) (lf 7822176175558769311768) (lf 7852204085) (lf 7852204085)) (node (lf 696403) (lf 8265006138411358617658) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 792721504743063564) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4630585349) (lf 16980599021) (lf 8707664924895688933396) (lf 4630585349)) (node (lf 1008894837821472912) (lf 878301993499017246) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8389140509) (lf 1144014369366392860) (lf 8389140509) (lf 8389140509)) (node (lf 2056403) (lf 1004392886252634124) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3522841) (lf 8560054952304818077732) (lf 1006739467)) (node (lf 97318121824421) (lf 1008911880586788928) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 9297996769550045495326) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 122606552809508) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956873) (lf 3490133) (lf 9731956873) (lf 9731956873)) (node (lf 4362477609) (lf 7822239221555506102288) (lf 4362477609) (lf 4362477609)) (node (lf 112713566560397) (lf 9297996781644673400884) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 720654014831771656) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671546503) (lf 810737552788455440) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 7822257240352062128152) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 9372080998813587701818) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 6272640659568023879692) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221798021) (lf 2089213) (lf 765703206855852070) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 864783498371137576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11732417495893935570974) (lf 1135012667535654940) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8389369885) (lf 87970460360718) (lf 8389369885) (lf 8389369885))) (node (node (lf 5167521805) (lf 3309863) (lf 8707718976887310499876) (lf 5167521805)) (node (lf 15772115115) (lf 1080976073842098252) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 9298167906335885885470) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 116009885696042) (lf 16443547845) (lf 16443547845))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686353) (lf 9371810759746200797200) (lf 16174686353) (lf 16174686353)) (node (lf 12322920488879339946054) (lf 8265096207105371308084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856897103) (lf 8560027915313891016712) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 119307817394325) (lf 1144021517400522768) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107986125593821334) (lf 8855392002071987912728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 9371873836529263165504) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 8560081960708442816524) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40133852209157) (lf 1144052859925168320) (lf 96767761121328) (lf 40133852209157)) (node (lf 12282306727) (lf 1008913530995081268) (lf 12282306727) (lf 12282306727)) (node (lf 12819292319) (lf 1080977167783411740) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 122606285127700) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794823) (lf 3326265) (lf 1062942977796014122) (lf 43432789794823)) (node (lf 892977) (lf 7084234350616960499728) (lf 892977) (lf 892977)) (node (lf 13490512009) (lf 7822257249148155150376) (lf 13490512009) (lf 13490512009)) (node (lf 62129453998121) (lf 950367285326413872) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 837753097467166744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101190289) (lf 8265006136212335362102) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 8560145008904202862600) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 107212987154460) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 810740295393411100) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9298113889528636407886) (lf 5973385241) (lf 5973385241)) (node (lf 2023607) (lf 792721504877281294) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1335431) (lf 16980599019) (lf 6272631656766815633428) (lf 1335431)) (node (lf 8191210140627843072142) (lf 123156241842204) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140539) (lf 1080962874132037660) (lf 8389140539) (lf 8389140539)) (node (lf 614427) (lf 122604673761288) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3375377) (lf 1062957274937262148) (lf 110511187370117)) (node (lf 31339370061861) (lf 1080971125435793466) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 7822230222052832739358) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 116011631378500) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3391821) (lf 8781713125362212110384) (lf 26939175854093)) (node (lf 12819193999) (lf 6715371526736136437776) (lf 12819193999) (lf 12819193999)) (node (lf 8634004080183119200394) (lf 9372026945722454507560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 1062965523690389572) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691192343) (lf 3539327) (lf 3691192343) (lf 3691192343)) (node (lf 7852171285) (lf 7084360455804573614104) (lf 7852171285) (lf 7852171285)) (node (lf 1728707) (lf 7822320309438543102010) (lf 1728707) (lf 1728707)) (node (lf 16175177905) (lf 1044923083876270092) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2483200005) (lf 1139548161054703836) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 1008911880453030032) (lf 900827138461597726) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1024029) (lf 927843783054671900) (lf 1024029) (lf 1024029)) (node (lf 2056347) (lf 950356287794053132) (lf 2056347) (lf 2056347))) (node (node (lf 10403029131) (lf 3440927) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 97318121808009) (lf 1135012670153392192) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 7600923336363444011038) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1062972118612672548) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417976457) (lf 3490135) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583834161) (lf 7084387473004291375120) (lf 7583834161) (lf 7583834161)) (node (lf 13758931085) (lf 7600923348458071916596) (lf 13758931085) (lf 13758931085)) (node (lf 132507057823949) (lf 747685508200841224) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 878304191582781456) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 7600923333064909127704) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 8855337980866691924032) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 6494019602851450667020) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617319431) (lf 2089201) (lf 1062940782262845478) (lf 2617319431)) (node (lf 125906229436549) (lf 954870334661230632) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405471) (lf 954873077803057180) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 950350790370050062) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 3391789) (lf 792724797640802342) (lf 112709673787525)) (node (lf 401451) (lf 1008922877850550356) (lf 401451) (lf 401451)) (node (lf 15503777927) (lf 7084360464600666636328) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1044951123436044330) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7822347307946563190800) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 9298167918430513791028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 8560036922513145774088) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972861642219094152) (lf 878300893584719896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813353) (lf 9298239960631389061144) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 9371900858127027437632) (lf 1728711) (lf 1728711)) (node (lf 139104664461493) (lf 801717703244398604) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 1062946279820984368) (lf 40134926082057)) (node (lf 127005875314855) (lf 878304194132918326) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371810785588751548574) (lf 1135023662652096540) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 193520556818524) (lf 116008409301012) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 87420906365067) (lf 3440961) (lf 8707746001783609655338) (lf 87420906365067)) (node (lf 7315169293) (lf 756683904920027152) (lf 7315169293) (lf 7315169293)) (node (lf 128107668906181) (lf 7379562412976084877352) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 1062972119417978928) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190675) (lf 3309941) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273685835922) (lf 927825091356753944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758963857) (lf 9298059833138968330294) (lf 13758963857) (lf 13758963857)) (node (lf 62129722695729) (lf 6493893502061884063756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164980977407000588) (lf 107214463729692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276715) (lf 900812289282998300) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 9298239993616737894484) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 1062937482520002574) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155653) (lf 2007257) (lf 738678309751390228) (lf 155653)) (node (lf 10551960982613777367054) (lf 105564055535644) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 1080956277062172700) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 950336496316022792) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 1062947379332612146) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 954870335600754742) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 1135039055815114780) (lf 4362543153) (lf 4362543153)) (node (lf 1843361) (lf 116009483894820) (lf 1843361) (lf 1843361))) (node (node (lf 10671497359) (lf 3195205) (lf 9002812845468741419056) (lf 10671497359)) (node (lf 11879669903) (lf 900799095143366672) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 8855301938875533361192) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 122608297689144) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864371) (lf 1143997876691763224) (lf 64325255864371) (lf 64325255864371)) (node (lf 16175079569) (lf 9298113876334496874550) (lf 16175079569) (lf 16175079569)) (node (lf 132507192107241) (lf 6567707499954620760076) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335443) (lf 16846315707) (lf 9002749779680795328532) (lf 1335443)) (node (lf 106113677910161) (lf 138549404860444) (lf 106113677910161) (lf 106113677910161)) (node (lf 1024059) (lf 900819985864507420) (lf 1024059) (lf 1024059)) (node (lf 1810635) (lf 1062965519663857672) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3178773) (lf 6494001601647080685604) (lf 110512261243017)) (node (lf 57727112224777) (lf 900827140743299136) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042054213) (lf 7600878300367170224158) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 130856850292846) (lf 1925315) (lf 1925315))) (node (node (lf 1225005488064806920) (lf 3440975) (lf 1062977062656868408) (lf 1225005488064806920)) (node (lf 855780697633505422) (lf 9297915697060171284496) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12249124496039062568972) (lf 8264961099116549947444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 1099008065611399276) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 107215269134371) (lf 3691175943) (lf 3691175943)) (node (lf 134702322458773) (lf 7084369463003828371480) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9371873833230728282170) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974449) (lf 6272631652368769122316) (lf 1974449) (lf 1974449)))) (node (node (node (lf 11074084997) (lf 14093884496544365527102) (lf 90170691354660) (lf 11074084997)) (node (lf 1351843) (lf 1134993975837745182) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 1144016568389681180) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 950363984375562252) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476885643) (lf 3195173) (lf 801730897383931940) (lf 11476885643)) (node (lf 8560081976655523119240) (lf 954873085252239432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 9298059819944828796958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1004407181648838694) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879456909) (lf 3408225) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 7379562399781945344016) (lf 62126769446929) (lf 62126769446929)) (node (lf 121509793800333) (lf 9371810779537410097204) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 1044923083607834632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573011789929414664) (lf 918841536031588368) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104703966975552176150) (lf 9371810764144247308312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679959) (lf 8265060184905422045248) (lf 679959) (lf 679959)) (node (lf 16443662549) (lf 8707628891700623392780) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355786375) (lf 2072801) (lf 93469226237994) (lf 13355786375)) (node (lf 1026919682161262724) (lf 878304193998700596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140200686117023) (lf 954875276826345500) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 116008006647822) (lf 778319) (lf 778319))) (node (node (lf 112159649513604) (lf 3359031) (lf 8707908129171172032550) (lf 112159649513604)) (node (lf 352269) (lf 1080987068958376032) (lf 352269) (lf 352269)) (node (lf 12101532535098123534404) (lf 6863008542915004121128) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257831) (lf 1098994318964588586) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816619602099) (lf 9371900831738748370960) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893214409) (lf 7600896327959819272246) (lf 13893214409) (lf 13893214409)) (node (lf 140203773485263) (lf 792708304966385672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959660571) (lf 918841536568459288) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542185) (lf 837756396002066460) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826967) (lf 9372026958916594040896) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 8707745985290935238668) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1106053) (lf 8523849851) (lf 801728704534691860) (lf 1106053)) (node (lf 88521357582479) (lf 112161125400604) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004372998078618) (lf 837768490630152220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 122606285029384) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3260681) (lf 129753110380600) (lf 92919001325703)) (node (lf 57727112241189) (lf 864793393975787578) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575585) (lf 6715371534432717832222) (lf 12953575585) (lf 12953575585)) (node (lf 942115) (lf 122606956314666) (lf 942115) (lf 942115))) (node (node (lf 13892706443) (lf 3342661) (lf 1071953475719856176) (lf 13892706443)) (node (lf 16040468647) (lf 1080943082922541072) (lf 16040468647) (lf 16040468647)) (node (lf 99740291179273090748661770) (lf 9298059825442386935848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145129) (lf 129756532932664) (lf 16175145129) (lf 16175145129))) (node (node (lf 954862087250813074) (lf 3506557) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 6641584554839210524696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069697327248) (lf 7527136375461634375738) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194345) (lf 738678309214519308) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 872488965) (lf 8389566573) (lf 8707655917696434176020) (lf 872488965)) (node (lf 123705863905425) (lf 139651063988252) (lf 123705863905425) (lf 123705863905425)) (node (lf 8389140533) (lf 1008906378532012060) (lf 8389140533) (lf 8389140533)) (node (lf 2056415) (lf 116009215295500) (lf 2056415) (lf 2056415))) (node (node (lf 7379454317793297612932) (lf 3375385) (lf 6494019616045590200356) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 927848738507571264) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 9371765731446508404766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1004396186398179364) (lf 1597603) (lf 1597603))) (node (node (lf 97316511015053) (lf 3391829) (lf 8781713133058793504830) (lf 97316511015053)) (node (lf 1071961176731336846) (lf 9297969740255699828752) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15906480331) (lf 7379535397975390371892) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 89619861569552) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 7084387477402337886232) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206549) (lf 8855446063959214129210) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 7231862344203410636812) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221601413) (lf 17114816751) (lf 1062939682751217700) (lf 13221601413)) (node (lf 1351717) (lf 1144021518340046878) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 954868679756480540) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820701) (lf 1062972117002059788) (lf 6241820701) (lf 6241820701))) (node (node (lf 1946263563) (lf 3162407) (lf 1062939679261130788) (lf 1946263563)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 8265096195010743402526) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 950356289807319082) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879587985) (lf 3514795) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 8265006115321614434320) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9298077846437966217268) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 1080971122617221136) (lf 88520954929301) (lf 88520954929301)) (node (lf 855784546461073558) (lf 9298077831044803428376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 8265069192104676802624) (lf 974871) (lf 974871)) (node (lf 16980549861) (lf 792710503989641228) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1122313) (lf 1974497) (lf 1062942981286101034) (lf 1122313)) (node (lf 10847144904496058220550) (lf 878307492533633076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325087) (lf 1144026463994478620) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 1062972117136277518) (lf 1827023) (lf 1827023))) (node (node (lf 43431850270727) (lf 3211577) (lf 8560081977201117233194) (lf 43431850270727)) (node (lf 3288637453) (lf 1144046259834699888) (lf 3288637453) (lf 3288637453)) (node (lf 13490512069) (lf 8264961092519480180776) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 122607358115888) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213615283) (lf 756688302966538264) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101190345) (lf 7379562420672666271798) (lf 15101190345) (lf 15101190345)) (node (lf 16040911055) (lf 9002803816279254106120) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 1080971123154092056) (lf 10671579283) (lf 10671579283)) (node (lf 94298575369917379513745432) (lf 954849988058529820) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798002143725928598) (lf 9372081006510169096264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023667) (lf 720657313769357326) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 1062937482922655764) (lf 1597573)) (node (lf 8191075032088930599054) (lf 116559171977244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362559541) (lf 927840484519739420) (lf 4362559541) (lf 4362559541)) (node (lf 1007699) (lf 950356287525617672) (lf 1007699) (lf 1007699))) (node (node (lf 92918464454789) (lf 3211535) (lf 1062953976402378814) (lf 92918464454789)) (node (lf 31338833174537) (lf 954865386523361338) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 8855193846986918133790) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 14966587448) (lf 1990885) (lf 1990885))) (node (node (lf 7600770206283894702214) (lf 3490121) (lf 8781505959779352690736) (lf 7600770206283894702214)) (node (lf 12819194023) (lf 7084261372214724771856) (lf 12819194023) (lf 12819194023)) (node (lf 15772278987) (lf 9298167911833444024360) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1062965523287736382) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 9297915701458217795608) (lf 64325255864341) (lf 64325255864341)) (node (lf 942163) (lf 8855301948771138011194) (lf 942163) (lf 942163)) (node (lf 16175177961) (lf 87970325921804) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1409392645) (lf 16980549869) (lf 1062930883168108564) (lf 1409392645)) (node (lf 1008911880453079192) (lf 878304192522305566) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 434205) (lf 864793387331960860) (lf 434205) (lf 434205)) (node (lf 1728667) (lf 950350790235832332) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3391773) (lf 8707628904894762926116) (lf 2885787659)) (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 9371783745845017919518) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1004407181514620964) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773263) (lf 3359063) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288670225) (lf 8855256889685120040976) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 9371783757939645825076) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 720657313366704136) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282224791) (lf 878300893047848976) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 9297996766251510611992) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 7600959383852160712768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 6494001588452941152268) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7231862348606289805445) (lf 17114833137) (lf 792724804620124198) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 878307491728326696) (lf 99517145063557) (lf 99517145063557)) (node (lf 11732696719620923932726) (lf 1144019866924613660) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101305045) (lf 116009215311886) (lf 15101305045) (lf 15101305045))) (node (node (lf 5167620109) (lf 3326247) (lf 8707745998485074772004) (lf 5167620109)) (node (lf 15771984011) (lf 1135019269370642508) (lf 15771984011) (lf 15771984011)) (node (lf 13490512007) (lf 9298239963929923944478) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 950363986388828202) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 106114751733905) (lf 7822320286348798918672) (lf 106114751733905) (lf 106114751733905)) (node (lf 12322848423038629232654) (lf 8855392017465150701620) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826572574799) (lf 8707601867903835865096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 720660063086346376) (lf 107212584484888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 9298113859841822457880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 8265096213702441074752) (lf 1777863) (lf 1777863)) (node (lf 16443547829) (lf 8707655913298387664908) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 22541666230281) (lf 3162371) (lf 855780696961564720) (lf 22541666230281)) (node (lf 11342766215) (lf 1080971125033140276) (lf 11342766215) (lf 11342766215)) (node (lf 17114325175) (lf 1135020364117164060) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 950350790772703252) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961376916589078724614) (lf 3244351) (lf 7231979454286396899370) (lf 9961376916589078724614)) (node (lf 7315267597) (lf 7822104113566684741648) (lf 7315267597) (lf 7315267597)) (node (lf 14564270277) (lf 8264979106917989695528) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960349040680) (lf 1004410480854859824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061901273753084066) (lf 864774695634042904) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16174932113) (lf 8855301946572114755638) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 8707908112678497615880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627467) (lf 92369915805724) (lf 12550627467) (lf 12550627467)) (node (lf 4228341811) (lf 819747494782369820) (lf 4228341811) (lf 4228341811)) (node (lf 6510288969) (lf 9372081009808703979598) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 87970460139534) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597575) (lf 16980598971) (lf 6493992585651732906004) (lf 1597575)) (node (lf 8191210140077751713934) (lf 123158389325852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 483381) (lf 1135006070465789980) (lf 483381) (lf 483381)) (node (lf 1007643) (lf 950363984107126792) (lf 1007643) (lf 1007643))) (node (node (lf 110512261111941) (lf 3457297) (lf 1071964474192019524) (lf 110512261111941)) (node (lf 26940786647049) (lf 1135009371618508858) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 8264952079822667284510) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 127557510103144) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3457357) (lf 9003074054247129382960) (lf 26939175854089)) (node (lf 16040583339) (lf 7084306408210998558736) (lf 16040583339) (lf 16040583339)) (node (lf 1679437) (lf 9372080988917983051816) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1098994320709419076) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563219) (lf 13086515228) (lf 2080563219) (lf 2080563219)) (node (lf 64324987297813) (lf 7379508360984463310872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 9298059835337991585850) (lf 1990867) (lf 1990867)) (node (lf 16175177905) (lf 1062937482385784844) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 747687708834709540) (lf 4630683653)) (node (lf 303139) (lf 918841536971112478) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 954865381221548060) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1004399483322499084) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3473695) (lf 8560081973902582349860) (lf 11476770955)) (node (lf 128104984289445) (lf 1135014321366990912) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377182341) (lf 7822284265248361283614) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 1071979317867429924) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 3359067) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583703057) (lf 7527109330774125920272) (lf 7583703057) (lf 7583703057)) (node (lf 15906611405) (lf 7822284277342989189172) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 765699906710355976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 31337759285257) (lf 864770297587589136) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930775) (lf 7822284261949826400280) (lf 34638441930775) (lf 34638441930775)) (node (lf 974937) (lf 9298059838636526469184) (lf 974937) (lf 974937)) (node (lf 13724936101522781798452) (lf 765688906225369100) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2617368583) (lf 2089185) (lf 1071947981517602854) (lf 2617368583)) (node (lf 810740302977712260) (lf 1080971124227833896) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953575607) (lf 1008916274136809500) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 950352989393338382) (lf 16980353237) (lf 16980353237))) (node (node (lf 79174300680324) (lf 3178801) (lf 8560081975002093977638) (lf 79174300680324)) (node (lf 3288686605) (lf 1080980471888609364) (lf 3288686605) (lf 3288686605)) (node (lf 8486430125394151096454) (lf 7822230227550390878248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1062965521945559082) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 9298086833846011674640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893198023) (lf 9371954894725486215220) (lf 13893198023) (lf 13893198023)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347))) (node (node (lf 972865490711134344) (lf 878301993096364056) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772813337) (lf 9372026936926361485336) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 8855446067257749012544) (lf 2023635) (lf 2023635)) (node (lf 139104664330421) (lf 9002812825677532119052) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 1071953479075741744) (lf 79790579942186610048679940)) (node (lf 12282290311) (lf 864791194952532022) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 1144030862041055260) (lf 1581121) (lf 1581121)) (node (lf 193520556818520) (lf 950367283447365652) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9731956875) (lf 3506497) (lf 8707908131370195288106) (lf 9731956875)) (node (lf 892941) (lf 810727101253779472) (lf 892941) (lf 892941)) (node (lf 128106595131529) (lf 7527136365566029725736) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1071979318672736304) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 3342709) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 954846689523630104) (lf 1482805) (lf 1482805)) (node (lf 15101173905) (lf 9298077847537477845046) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662171752) (lf 8707502790911056789516) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302559) (lf 100066497314844) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 918826688060915740) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 9372081013107238862932) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 1071944681774759950) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90119) (lf 1908953) (lf 747685509006147604) (lf 90119)) (node (lf 88521357615255) (lf 107215269134364) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001260109995) (lf 1134999473395925020) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 1004379691844468744) (lf 1777865) (lf 1777865))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 1098976176351641650) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 1008913531129298998) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 1144046255204073500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 122606553661476) (lf 843877) (lf 843877))) (node (node (lf 113810124972175) (lf 3227973) (lf 855780690384846896) (lf 113810124972175)) (node (lf 16040468651) (lf 927820693310242832) (lf 16040468651) (lf 16040468651)) (node (lf 5302231115) (lf 9298023796645367906344) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 116011630624824) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 3375485) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 6641539518842936737816) (lf 3557187621) (lf 3557187621)) (node (lf 1080987069697327304) (lf 9298239977124063477814) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175194349) (lf 666609714423037964) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1597587) (lf 16846250171) (lf 6494019607249497178132) (lf 1597587)) (node (lf 123705863954577) (lf 138546787147804) (lf 123705863954577) (lf 123705863954577)) (node (lf 8389091357) (lf 918834384642424860) (lf 8389091357) (lf 8389091357)) (node (lf 2056413) (lf 1071979315988381704) (lf 2056413) (lf 2056413))) (node (node (lf 6198790635083801870468) (lf 3195157) (lf 747687701855387684) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 918839888039215168) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734143692805) (lf 8264961087021922041886) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 134154579869812) (lf 1925283) (lf 1925283))) (node (node (lf 1225005488064790536) (lf 3457359) (lf 1099008059235991608) (lf 1225005488064790536)) (node (lf 1071961176731369638) (lf 9371702673355143708688) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249124504285601153036) (lf 9297978767246163886132) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 138551552344099) (lf 10268893331) (lf 10268893331)) (node (lf 99517749035156) (lf 7379517368183718068248) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632900) (lf 8855392020763685584954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 6493992581253686394892) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221568645) (lf 14093884494345342271550) (lf 855774099891798052) (lf 13221568645)) (node (lf 1368227) (lf 1134996726899245086) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 900825483422728220) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321693) (lf 1004407179904008204) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624500363) (lf 3260709) (lf 9002812838871671652388) (lf 13624500363)) (node (lf 1044928033423917192) (lf 1008916280780783688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172895966150788) (lf 9298077834343338311710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1044957720237375526) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773257) (lf 3440993) (lf 97317584773257) (lf 97317584773257)) (node (lf 11216124835161333628944) (lf 7527136352371890192400) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 130305886822541) (lf 7822320306140008218676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 1062937482117349384) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10330573028832560988180) (lf 954852740864573456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407757334) (lf 7822320290746845429784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778263) (lf 8855355995265201438784) (lf 778263) (lf 778263)) (node (lf 16443662517) (lf 8781415867995595816972) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208417415) (lf 2072769) (lf 855777398426681386) (lf 11208417415)) (node (lf 1368103) (lf 864790088797028387) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 1008918473160097820) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 122605076414478) (lf 1040479) (lf 1040479))) (node (node (lf 112159850864772) (lf 3424567) (lf 792726996664057898) (lf 112159850864772)) (node (lf 892971) (lf 1135030264486920288) (lf 892971) (lf 892971)) (node (lf 12101460469257547055112) (lf 7084369471799921393704) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911047) (lf 950357389721616432) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617462112403) (lf 9298239956233342550032) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101190349) (lf 7822257256844736544822) (lf 15101190349) (lf 15101190349)) (node (lf 17114718443) (lf 7231916385199915925512) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080595987) (lf 954852741401444376) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542169) (lf 864777994168942620) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 9372081002112122585152) (lf 2023623) (lf 2023623)) (node (lf 8523800679) (lf 8707908114877520871436) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1138821) (lf 8389615675) (lf 87970862792724) (lf 1138821)) (node (lf 105014166282383) (lf 112163272884252) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998013082) (lf 864790088797028380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1004392885984198664) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3293449) (lf 130852622024760) (lf 110511187370119)) (node (lf 31339370061863) (lf 878307492936286266) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953460897) (lf 6862945487022662680606) (lf 12953460897) (lf 12953460897)) (node (lf 106994141370981130044981282) (lf 116010289201200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480967) (lf 3375433) (lf 1098975073886732336) (lf 10671480967)) (node (lf 12819243151) (lf 1134986279256293392) (lf 12819243151) (lf 12819243151)) (node (lf 13893214411) (lf 9298077839840896450600) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 130856044576824) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639461) (lf 6715371531134182948888) (lf 3825639461) (lf 3825639461)) (node (lf 1080987069697294480) (lf 7600923351756606799930) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 132507192074417) (lf 747685508469276684) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 9002803822876323872788) (lf 1409359877)) (node (lf 123708011454617) (lf 878294296917508126) (lf 123708011454617) (lf 123708011454617)) (node (lf 532509) (lf 1080963973643681820) (lf 532509) (lf 532509)) (node (lf 1826971) (lf 122606285062156) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793767399558) (lf 3408153) (lf 765702100364902436) (lf 7379454317793767399558)) (node (lf 89464347790445215167578120) (lf 954868685058244672) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 117111747322053) (lf 7084387480700872769566) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 950356289404665892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956877) (lf 3424597) (lf 9731956877) (lf 9731956877)) (node (lf 1071961176328683662) (lf 6863008529720864587792) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13758980237) (lf 7822257255745224917044) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930637) (lf 6493884492663606050824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546515) (lf 107212047613968) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 7379535382582227583000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 9298167921729048674362) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 8560027917512914272268) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074183301) (lf 17114783983) (lf 1071946882005975076) (lf 11074183301)) (node (lf 3557105701) (lf 878301994170105896) (lf 3557105701) (lf 3557105701)) (node (lf 69823216705567) (lf 1008911876090232860) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1071972719187050508) (lf 8389369933) (lf 8389369933))) (node (node (lf 1946296333) (lf 3211559) (lf 1098968476816965668) (lf 1946296333)) (node (lf 10994736881380117200906) (lf 954875284275494988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302181895) (lf 9298113863140357341214) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 1004399485335765034) (lf 15906676933) (lf 15906676933))) (node (node (lf 6493974569610265067656) (lf 3539297) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953460881) (lf 8855301925681393827856) (lf 12953460881) (lf 12953460881)) (node (lf 61028197556239) (lf 7822347327737772490804) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574827) (lf 738665109437841416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520954929289) (lf 1134996725959720976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220161190) (lf 7822347312344609701912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 8855365002464456196160) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549845) (lf 7010555458514021908492) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 40133852209159) (lf 1974465) (lf 1098971778305130538) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 900827139937992756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325179) (lf 954876376337989660) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1071979316391034894) (lf 2089183) (lf 2089183))) (node (node (lf 43432789811215) (lf 3277113) (lf 8707655929791062081578) (lf 43432789811215)) (node (lf 7315267621) (lf 1144052856904466556) (lf 7315267621) (lf 7315267621)) (node (lf 128106595147973) (lf 9297978760649094119464) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 950363986791481392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509573) (lf 3506545) (lf 46731190509573) (lf 46731190509573)) (node (lf 102816619585683) (lf 810731499300290584) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174932169) (lf 7600923349557583544374) (lf 16174932169) (lf 16174932169)) (node (lf 17114718415) (lf 1044909887320424456) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 1135014318682636312) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710617616424) (lf 1080950779503951900) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288981) (lf 9298113888429124780108) (lf 6510288981) (lf 6510288981)) (node (lf 2089207) (lf 738678309348737038) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1138823) (lf 17114833147) (lf 1071944682177413140) (lf 1138823)) (node (lf 8191210140627843104918) (lf 116553870237724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 532539) (lf 954862082686615580) (lf 532539) (lf 532539)) (node (lf 679963) (lf 1004399483054063624) (lf 679963) (lf 679963))) (node (node (lf 110510650499205) (lf 3244303) (lf 1071961175657136190) (lf 110510650499205)) (node (lf 57728185999399) (lf 954870335869190202) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 9297915704756752678942) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 116011228725310) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3342667) (lf 8707746005082144538672) (lf 1187857)) (node (lf 11476983951) (lf 7822131135164449013776) (lf 11476983951) (lf 11476983951)) (node (lf 13893197963) (lf 9371954888128416448552) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1062972120357503038) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (node (lf 3557072917) (lf 6715425574329711493144) (lf 3557072917) (lf 3557072917)) (node (lf 679955) (lf 9298023806540972556346) (lf 679955) (lf 679955)) (node (lf 132507057856689) (lf 855771899526365196) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483134469) (lf 16980549853) (lf 1098959680723943444) (lf 2483134469)) (node (lf 1008911880453079184) (lf 864780749256523806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1024053) (lf 900822184887795740) (lf 1024053) (lf 1024053)) (node (lf 2056395) (lf 950352989259120652) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3359007) (lf 792723698129174564) (lf 2885804043)) (node (lf 128104447402149) (lf 1080969474624847936) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 7379562407478526738462) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1044957720103157796) (lf 7047258149) (lf 7047258149))) (node (node (lf 10805715087) (lf 3424599) (lf 10805715087) (lf 10805715087)) (node (lf 7583703081) (lf 9297978747454954586128) (lf 7583703081) (lf 7583703081)) (node (lf 14832738501) (lf 7379562419573154644020) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873101) (lf 6493920521460625080328) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 7379562404179991855128) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 7822320312737077985344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 8560036924712169029644) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1105927) (lf 17114833121) (lf 91270202982438) (lf 1105927)) (node (lf 125906229469349) (lf 900827139132686376) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405495) (lf 918844280247222300) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 122606285078542) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000833945388945089052676) (lf 3424553) (lf 8707908128071660404772) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 1144026468625399884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503843527) (lf 9372080983420424912926) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 1004407181917274154) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 7822338300747308433424) (lf 132504104607889) (lf 132504104607889)) (node (lf 12322920488879339945998) (lf 9298113875234985246772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438324303) (lf 6494001586253917896712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969714099905612644488) (lf 878288798956634136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 9371900836136794882072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 8855392024062220468288) (lf 2023641) (lf 2023641)) (node (lf 16443416757) (lf 8781442889593360089100) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 882802294725836848) (lf 40133852274697)) (node (lf 15503532199) (lf 1135014320561684532) (lf 15503532199) (lf 15503532199)) (node (lf 140200551833759) (lf 1008922871206674460) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 950352989795991572) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961593089371192508422) (lf 3350935) (lf 8560145027595900534826) (lf 9961593089371192508422)) (node (lf 303117) (lf 9297843639466133225488) (lf 303117) (lf 303117)) (node (lf 15638012101) (lf 9297996775047603634216) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 1044957720908464176) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371454885892) (lf 3195253) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929043885775664726162) (lf 900803493189877784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173961) (lf 9298023804341949300790) (lf 15101173961) (lf 15101173961)) (node (lf 62129856946225) (lf 720654015100207116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 837756402512576650) (lf 107213658325020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341803) (lf 837761893560287260) (lf 4228341803) (lf 4228341803)) (node (lf 6510288921) (lf 9298167936022699835476) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 882793497424855054) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204363) (lf 17114816755) (lf 6567779561946705330196) (lf 1204363)) (node (lf 88521357598865) (lf 131952334995484) (lf 88521357598865) (lf 88521357598865)) (node (lf 3959857181) (lf 1144013269854748700) (lf 3959857181) (lf 3959857181)) (node (lf 104576584825608356753915930) (lf 1004407179635572744) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001391241) (lf 3522833) (lf 1062977066146562152) (lf 92919001391241)) (node (lf 57727649128485) (lf 1135014320964337722) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9297969747952281223198) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 127558315409512) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3490125) (lf 1062947375842525234) (lf 26939175837705)) (node (lf 16040419471) (lf 7822176171160722800656) (lf 16040419471) (lf 16040419471)) (node (lf 59928551661581) (lf 6863008549512073887796) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1062977069569114216) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691175955) (lf 107213658325027) (lf 3691175955) (lf 3691175955)) (node (lf 99517816152213) (lf 7822230218754297856024) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 9298077849736501100602) (lf 1728659) (lf 1728659)) (node (lf 1974505) (lf 1071944681640542220) (lf 1974505) (lf 1974505)))) (node (node (node (lf 4630814725) (lf 69827243728959) (lf 765702107344224292) (lf 4630814725)) (node (lf 319523) (lf 954870333990141982) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 1008908577555300380) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 950357387305697292) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3490079) (lf 8707655926492527198244) (lf 13624254603)) (node (lf 128104447385737) (lf 1144019869408149568) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 8855301933377975222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 950352991003951142) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940489) (lf 3391835) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 7822257235954015617040) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832738445) (lf 8265006135112823734324) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 792721504474628104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48929945329673) (lf 864780748316999696) (lf 48929945329673) (lf 48929945329673)) (node (lf 65425170178103) (lf 8265006119719660945432) (lf 65425170178103) (lf 65425170178103)) (node (lf 729111) (lf 9371846814931498893376) (lf 729111) (lf 729111)) (node (lf 112434676543674628493180980) (lf 7010528436916257636364) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 9597689991) (lf 2089153) (lf 1098969579281874982) (lf 9597689991)) (node (lf 1026919682362613922) (lf 1135014319756378152) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691372703) (lf 1080973869248479260) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 1004396184921784334) (lf 16980353229) (lf 16980353229))) (node (node (lf 918813498284261508) (lf 3162419) (lf 8707655927592038826022) (lf 918813498284261508)) (node (lf 7315267627) (lf 1135023665269669972) (lf 7315267627) (lf 7315267627)) (node (lf 1646665) (lf 8264952085320225423400) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1062972119015325738) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 8265096187314162008080) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16040714439) (lf 9298239976024551850036) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 6494019600652427411464) (lf 16175194343) (lf 16175194343))) (node (node (lf 972865490711117960) (lf 878304192119652376) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35737953558569) (lf 9372080980121890029592) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 9298167925027583557696) (lf 1728663) (lf 1728663)) (node (lf 134705544077493) (lf 1062926485121597452) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 1098975076840013872) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 878307492667850806) (lf 15503646887) (lf 15503646887)) (node (lf 4362592313) (lf 1080987063388209180) (lf 4362592313) (lf 4362592313)) (node (lf 1843421) (lf 1044951121959649300) (lf 1843421) (lf 1843421))) (node (node (lf 87420906365063) (lf 3522881) (lf 9003074050948594499626) (lf 87420906365063)) (node (lf 11068532859376584917004) (lf 819734300642738192) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 15638143177) (lf 7600923341861002149928) (lf 15638143177) (lf 15638143177)) (node (lf 15638257833) (lf 1098994319367241776) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639475) (lf 1008889885857382424) (lf 3825639475) (lf 3825639475)) (node (lf 16174915729) (lf 9298086854736732602422) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792662171696) (lf 720657313635139596) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10551960965571011592206) (lf 107214597963804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 927833887449874460) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777877) (lf 9298240000213807661152) (lf 1777877) (lf 1777877)) (node (lf 2023669) (lf 1098966279539032078) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 155655) (lf 135256306680024) (lf 765699907515662356) (lf 155655)) (node (lf 88521357615247) (lf 109962102112284) (lf 88521357615247) (lf 88521357615247)) (node (lf 855786745484361882) (lf 1144006672784883740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 950340894362599432) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432583) (lf 3178761) (lf 104464342564920) (lf 84122371432583)) (node (lf 31338833174565) (lf 1135014320695902262) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691323553) (lf 1144052852273938460) (lf 106115691323553) (lf 106115691323553)) (node (lf 876647) (lf 122606687879206) (lf 876647) (lf 876647))) (node (node (lf 13892722831) (lf 3260741) (lf 1044931877552980016) (lf 13892722831)) (node (lf 12819243175) (lf 954842291477118992) (lf 12819243175) (lf 12819243175)) (node (lf 7181295691) (lf 9371810772940340330536) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 127557509644344) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 810731505810817156) (lf 3391869) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187605) (lf 7084261376612771282968) (lf 3557187605) (lf 3557187605)) (node (lf 1008919579920498832) (lf 9372080996614564446262) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16175194349) (lf 8707529812508821061644) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 7158066364012550996100) (lf 9372081034555501134010) (lf 6567833605142233874452) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 138551552344092) (lf 123708011454623) (lf 123708011454623)) (node (lf 532533) (lf 927841584031383580) (lf 532533) (lf 532533)) (node (lf 1810587) (lf 1004380791624548364) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 8560036937906308562980) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 918841539252813888) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 8855256897381701435422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 3539279) (lf 8707908142365311565886) (lf 79724190736521)) (node (lf 1071953479747289230) (lf 7084360451406527102992) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12249124504285601103884) (lf 9371765743541136310324) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15772246187) (lf 720652915320127496) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 139651063988259) (lf 10671562903) (lf 10671562903)) (node (lf 134152566751396) (lf 7527091320773662916632) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762089264516544363790356) (lf 9298113878533520130106) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 738667308461096972) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000375941) (lf 115457101795695841518534718) (lf 882795697656070180) (lf 10000375941)) (node (lf 1400995) (lf 1134993975838007326) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 918839882200645660) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 950367282910494732) (lf 6241820749) (lf 6241820749))) (node (node (lf 7453250302387237781643) (lf 3309861) (lf 855774093315080228) (lf 7453250302387237781643)) (node (lf 1044931881915957384) (lf 1080973874818842696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1630279) (lf 9298086841542593069086) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062965521677123622) (lf 15638241477) (lf 15638241477))) (node (node (lf 10805715081) (lf 3473761) (lf 10805715081) (lf 10805715081)) (node (lf 12953460905) (lf 7600923328666862616592) (lf 12953460905) (lf 12953460905)) (node (lf 130306960629901) (lf 9298059832039456702516) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 1071944681372106760) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330573028832560988168) (lf 954870333050617872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 9298059816646293913624) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 9298077853035035983936) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 9002776796880513089548) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13356032135) (lf 16980517057) (lf 882798996190953514) (lf 13356032135)) (node (lf 10846928731713944436742) (lf 864790095440904244) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 105015911309471) (lf 1080976068271767580) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 1004407180038225934) (lf 778271) (lf 778271))) (node (node (lf 1171471) (lf 3506487) (lf 7010555475006696325162) (lf 1171471)) (node (lf 7315218445) (lf 1144037463741677664) (lf 7315218445) (lf 7315218445)) (node (lf 12101532535098123534344) (lf 7527091329569755938856) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911015) (lf 1004400585250062384) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 133602945179827) (lf 9372080975723843518480) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174932173) (lf 9297996782744185028662) (lf 16174932173) (lf 16174932173)) (node (lf 140203773452495) (lf 8560081958509419560968) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080595979) (lf 954870333587488792) (lf 2080595979) (lf 2080595979)) (node (lf 31339638497305) (lf 900806791724777500) (lf 31339638497305) (lf 31339638497305)) (node (lf 1630359) (lf 9298113886230101524552) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 8781713105571002810380) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204357) (lf 8523833459) (lf 855771900063236116) (lf 1204357)) (node (lf 87421577519247) (lf 113262784528412) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126002723126591642) (lf 900818886352863260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 950350789967396872) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 3326217) (lf 134151156957240) (lf 110512261111943)) (node (lf 26940786663433) (lf 900827140340645946) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624206496) (lf 7084306415907579953182) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892581) (lf 122607358967856) (lf 1892581) (lf 1892581))) (node (node (lf 13892706439) (lf 3408201) (lf 8560145030894435418160) (lf 13892706439)) (node (lf 16040583345) (lf 1143993478645252112) (lf 16040583345) (lf 16040583345)) (node (lf 15772262603) (lf 8855392010868080934952) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 130856849883192) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087049461892) (lf 3383707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639445) (lf 7084306412609045069848) (lf 3825639445) (lf 3825639445)) (node (lf 1080987069563076752) (lf 7822284280641524072506) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1974511) (lf 765699906978791436) (lf 1974511) (lf 1974511)))) (node (node (node (lf 2483101701) (lf 16980599029) (lf 801722101290909716) (lf 2483101701)) (node (lf 864779649745617040) (lf 819744752982736926) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1024065) (lf 1135007169977434140) (lf 1024065) (lf 1024065)) (node (lf 1728715) (lf 950349690724188172) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399556) (lf 3424537) (lf 7010528450110397169700) (lf 7379454317793767399556)) (node (lf 89464347826477860678582280) (lf 954870336271843392) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 7822257243650597011486) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1004399484933111844) (lf 7315726437) (lf 7315726437))) (node (node (lf 88520417992841) (lf 3473749) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450033) (lf 7084369458605781860368) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 8264979113515059462196) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389533805) (lf 8707493781512778776584) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282159251) (lf 878288798419763216) (lf 12282159251) (lf 12282159251)) (node (lf 134152566636692) (lf 7527109335172172431384) (lf 134152566636692) (lf 134152566636692)) (node (lf 9003002018649834406084) (lf 9298239979323086733370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 8707601870102859120652) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 1098968479770247204) (lf 13221666949)) (node (lf 29139809902597) (lf 878304193193394216) (lf 29139809902597) (lf 29139809902597)) (node (lf 69823216672799) (lf 1080969471201902620) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 1098994316951322636) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 3260711) (lf 8560145024297365651492) (lf 42333143965709)) (node (lf 12550758539) (lf 1008918479804039244) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 8855446048566051340318) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 950357389318963242) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 9298023783451228373008) (lf 16174817457) (lf 16174817457)) (node (lf 61028197523471) (lf 9298086853637220974644) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856929871) (lf 7010501413119470108680) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 88520954912905) (lf 1135014318145765392) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 9298086838244058185752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 9298086860234290741312) (lf 1777875) (lf 1777875)) (node (lf 16980549813) (lf 7231916387398939181068) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13745036271621) (lf 1843393) (lf 801737501433020464) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 954870335466537012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551866527) (lf 1008919572671741980) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 116009215361044) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794827) (lf 3309881) (lf 9002803834970951778346) (lf 43432789794827)) (node (lf 401421) (lf 684626310076760080) (lf 401421) (lf 401421)) (node (lf 15638012103) (lf 7084387486198430908456) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1004407182319927344) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213631667) (lf 819738698689249304) (lf 133603213631667) (lf 133603213631667)) (node (lf 13893181585) (lf 7822284278442500816950) (lf 13893181585) (lf 13893181585)) (node (lf 9372026984762366017742) (lf 1062924286098341896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550660251) (lf 1144021517937393688) (lf 12550660251) (lf 12550660251)) (node (lf 11511056563710483300376) (lf 1134993975837704220) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 9372081008709192351820) (lf 5973385289) (lf 5973385289)) (node (lf 2023655) (lf 747685508603494414) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204359) (lf 16980599027) (lf 1098966279941685268) (lf 1204359)) (node (lf 8191210140627843104910) (lf 116561319460892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362559517) (lf 1008905279020367900) (lf 4362559517) (lf 4362559517)) (node (lf 1007691) (lf 116007603994632) (lf 1007691) (lf 1007691))) (node (node (lf 92919001325701) (lf 3326223) (lf 1098982773421408318) (lf 92919001325701)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 7084360459103108497438) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 122608298491966) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 3375437) (lf 8707908134668730171440) (lf 9346855575561)) (node (lf 16040419495) (lf 9297870661063897497616) (lf 16040419495) (lf 16040419495)) (node (lf 15772246155) (lf 9298239969427482083368) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1071979319612260414) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910023) (lf 3506559) (lf 1677910023) (lf 1677910023)) (node (lf 7852171301) (lf 6862999526919656341528) (lf 7852171301) (lf 7852171301)) (node (lf 1745107) (lf 9371810782835944980538) (lf 1745107) (lf 1745107)) (node (lf 1974509) (lf 882793497290637324) (lf 1974509) (lf 1974509)))) (node (node (node (lf 4630618117) (lf 16980484317) (lf 8781532965983954173972) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 878307491057238046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8389042205) (lf 918836583665713180) (lf 8389042205) (lf 8389042205)) (node (lf 1663131) (lf 1004396184787566604) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3408159) (lf 7010555471708161441828) (lf 9597722763)) (node (lf 128104984289447) (lf 1080971125838446656) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377247941) (lf 7527136360068471586846) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1062965521542905892) (lf 7852630117) (lf 7852630117))) (node (node (lf 11879456911) (lf 3473751) (lf 11879456911) (lf 11879456911)) (node (lf 4362477585) (lf 9371765723749927010320) (lf 4362477585) (lf 4362477585)) (node (lf 15906480325) (lf 7527136372163099492404) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 738678308946083848) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 837759150552727568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508531) (lf 7527136356769936703512) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 8265042170506912530496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300565) (lf 8707610877302113878028) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1006706695) (lf 17114833089) (lf 1044926383753330726) (lf 1006706695)) (node (lf 125905424130181) (lf 918841537642201128) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 927851479636181020) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 1004392886386851854) (lf 16980386013) (lf 16980386013))) (node (node (lf 112709673787531) (lf 3162411) (lf 9003074047650059616292) (lf 112709673787531)) (node (lf 3288686629) (lf 1135020368882270286) (lf 3288686629) (lf 3288686629)) (node (lf 13893165191) (lf 6715425583125804515368) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 950367284923760682) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564830864) (lf 9298077826646756917264) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12322920488879339913230) (lf 9371900851529957670964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826438291535) (lf 747672308692598792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 972865490711134356) (lf 878294296514854936) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953558581) (lf 9371954879332323426328) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777815) (lf 9298113881832055013440) (lf 1777815) (lf 1777815)) (node (lf 139104664461525) (lf 9002803818478277361676) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 40134926016521) (lf 3195139) (lf 1044931881311469616) (lf 40134926016521)) (node (lf 100616656707719) (lf 1144021519816441908) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325151) (lf 1080980466318344220) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 950356288330924052) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961593097067773902854) (lf 3375425) (lf 8707718980185845383210) (lf 9961593097067773902854)) (node (lf 892965) (lf 711647907975233552) (lf 892965) (lf 892965)) (node (lf 13490495625) (lf 9371783751342576058408) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 1062965522348212272) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840616371656237060) (lf 3277173) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8929061900174174208146) (lf 918817891967795224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16174915785) (lf 9371810780636921724982) (lf 16174915785) (lf 16174915785)) (node (lf 62129856913457) (lf 6272532573176966791180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329101) (lf 98966985670684) (lf 1946329101) (lf 1946329101)) (node (lf 3959840811) (lf 864783491727163420) (lf 3959840811) (lf 3959840811)) (node (lf 5973286937) (lf 9371954912317672259668) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 1044923084010487822) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335435) (lf 17114816747) (lf 738671706507608084) (lf 1335435)) (node (lf 106113677910169) (lf 131954482479132) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389091381) (lf 837769590141796380) (lf 8389091381) (lf 8389091381)) (node (lf 1827037) (lf 1044951121154342920) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3391763) (lf 1071984265401319528) (lf 110511187435657)) (node (lf 31338833158153) (lf 1144021520219095098) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 6863008537417445982238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 129756533358700) (lf 1892515) (lf 1892515))) (node (node (lf 1224988445433233416) (lf 3359055) (lf 1098976173398360114) (lf 1224988445433233416)) (node (lf 12819161231) (lf 8264898028930557345808) (lf 12819161231) (lf 12819161231)) (node (lf 12249124504285601153092) (lf 7084369478396991160372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846282987) (lf 1071984269629177960) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563207) (lf 107214597963811) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573477) (lf 9297969744653746339864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 7822347331036307374138) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 1098966279404814348) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 792723705108496420) (lf 9463472261)) (node (lf 352291) (lf 1008913529518686238) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 1080966172666970140) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 116007872430092) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3522847) (lf 8781442902787499622436) (lf 10403045515)) (node (lf 792726454291169416) (lf 1144021520621748288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7822338331541218279556) (lf 9298023791147809767454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1004399485067329574) (lf 7852564517) (lf 7852564517))) (node (node (lf 97317584773261) (lf 3318163) (lf 97317584773261) (lf 97317584773261)) (node (lf 62126769446953) (lf 9297996761853464100880) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906480269) (lf 8855301945472603127860) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 87970057486344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48932092846101) (lf 864770297789153296) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638307680279) (lf 8855301930079440338968) (lf 34638307680279) (lf 34638307680279)) (node (lf 680007) (lf 7600977398250670227520) (lf 680007) (lf 680007)) (node (lf 13724936101521842143284) (lf 7231889365801174908940) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10134560903) (lf 17114603713) (lf 792727003643379754) (lf 10134560903)) (node (lf 1026913085091496068) (lf 1144021519011135528) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575583) (lf 1135017065582231580) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 950356287928270862) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 918813498284261508) (lf 3195187) (lf 1044926379994841126) (lf 918813498284261508)) (node (lf 352293) (lf 1135023667417153620) (lf 352293) (lf 352293)) (node (lf 40136939708425) (lf 9297969753449839362088) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1071972721200316458) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 8855391997673941401616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893165199) (lf 9372080995515052818484) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 7010528434717234380808) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 756691601501437980) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 9371954901322555981888) (lf 1827015) (lf 1827015)) (node (lf 9298262528114529304756) (lf 1098955282677432332) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 97867272749106) (lf 79791760605864921497911300)) (node (lf 15503515783) (lf 900827140072210486) (lf 15503515783) (lf 15503515783)) (node (lf 4362592305) (lf 1135030259721961500) (lf 4362592305) (lf 4362592305)) (node (lf 15101304993) (lf 1062965520469164052) (lf 15101304993) (lf 15101304993))) (node (node (lf 9731956871) (lf 3547567) (lf 801737494453698608) (lf 9731956871)) (node (lf 11879669927) (lf 837748699420655632) (lf 11879669927) (lf 11879669927)) (node (lf 15638012041) (lf 7822284270745919422504) (lf 15638012041) (lf 15638012041)) (node (lf 128108608430249) (lf 1099000916437008432) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 1080947480969052184) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101141137) (lf 9371873831031705026614) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662138928) (lf 6272559594774731063308) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10551960982613777399830) (lf 102265520603164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 954855485616750620) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 9372026976508780085344) (lf 14564368537) (lf 14564368537)) (node (lf 2023657) (lf 6494019603950962294798) (lf 2023657) (lf 2023657)))))))
set_option maxRecDepth 524288 in
private def p39341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c1d75153a1b60aac8a9529382f249ca948c65d10714a3e2cb85b2a51b11a40f7915725094a2e22684098cca1022944c407062e0f2a943c18502fa009a942c66f036607bc10d52838bce17941e752818cb620e293fc0cf03f149f6286863aa4bb06ac1e583cf0baa49cc13d81d902fe009a1e6c6610c86202c92e43cb879617a41e64409881207fa93dc1ab24f317fc0eb52778c4a189c20551dd8cde47728e8c1ff23a212128ffc6270c3e47fa93ac09f22d149ce0488087004d49c62c8849f0b4949be4c788e2a4db1324499c98f12661732935c7f30fee1ab2934d1f70909499e30d91e2a4cb0e1482148fd91fe23f2931c995124b25ac492526180ea071a92fc169038948ce333844f2465497642091f30ced45568aa9222a4b719bc23791448b67060c2d95255a2e6495292cc3630751495e2cd863aa4ab1194205840d06de477a929c6e30e2149468998026a49f202c8f1524d8b92070a925c07503854926364825ca48f19bc9235233901648cc89d46758be619d2923c4592289491632d85b2a48719143395211820608e24a4c74b065122d647b88fb131e252c45a8949242207fa920c6270c7220e28dfc597237d48fe3398195129a07fc45fc8ff117d48f61b1923b8fe211941e748e592fe239291cc6450bea19cc0e29237928a22be4bf88aea46b1fbc3f586aca3af263c8eb523383ba478a918c46b06b2102a917c8f711f6263c4a588b5129207fc3078676a39f473c4c6522d8cde11ac8a2522b8cde473623591cca403480445a481d903e20743565229808e061c00e80e2a44f166c40e87b0a44b1b0c38851818b2e4602911c66d104211bc42752218b2e19642d9521f8b2e16ca256c4ad0b5d48760d091daa4371b0c3a05219a10e120c83952178a06152290ac5970b5d484e4a58948a2a3055c1b840afa2a20712056c0ad001602ba908c5bd0ced483e3e187d1241b1d943b486aca4171f143e986aca4130c5c203520786c6101a902c3630815480e30481d6a3fb19948fe5201931e25028ebc66523ad47fe0d98214a3fb19dc4a0898f23af22d44c691d6a3f718248e951f983da03e410951f79292252c47d51e78c7e479a8fac80b227a478c8f9c94123e3263c4c651ef835647aa8f6c7f1036647ae1b183cea3d319943f384451081479e0b591d8a3cb250489e51e38cca1f9c2278840a3c309f48efc2d10d59477623381b322890f5613e83d4930f26244c351db8cce10fc0f481fe9257033c03a8f26921f24ac4c4890ea3ab18248ea492d92fe24b28ecc5910bda16a48b3913c915b24ac4c488aca3af07fc2e58840a3ab087c0d381d6a3a706ac0eb47cb8f821f2c35648bd929622f2459c9891165474645a91cf931e23da8e6c1a72289145e0f985170c75472e32c84ad0b61232e03f86eb9196260444346e98dd61ba42f54067848a1bac03351c98d421a940ad8376a38f011c07151c58d861d0a095c12b01b50396061863a81c3038400680e4a38706240dc83ee918b18243f6880684d308ec47488ed1302258446588c504d2099c342800104a147061248157074245f28dfc6530b6546f63f891bb8c0a1c3c40351b98c7644cc29880e2921324fc48451b7a32623028dac0e3236714cc2a3863aa363055c0238186a35f1b6437b51838176460a2a1c5430c7546b626e86f6a357124c2d184a892f717ec2f5406780ce0a02441c88312f546a638b8740a34f07cc0f88026a34b115c2034875919621d447483ec90e721cc00451a383e2102a8d0c23d076a0d7243bc8770011236e3678740868b236c1a244c5892e151426248dd8bf616ca2a0c5410a5e18ea458c98111b922160e3888511611ef63de8175110225e28cfc4970989467602683a8a337019c2f551998dba1c428cbc49309561ef48cac90712ef25844bb48d791ae260448051939302232a8c8c24300a21b541305189a312232a8c7c73f231b1c6438d863a91b7232c4c088daa317090c36987ab04c6003c1ba518990ea256437948e190561efa1adc14f06b521f643e88e0a30f125c02886d50981461624b80510daa130a8c1c71d05a946062fe85b4915308f41344881910222a28bfc98111ad237e38e87428e43260c46f400784820a541da8721000e0d7a448c891120b25f4482517d8f560dda4a9c24300a21b5412f487b8e4e031416a474990f6254c34647458e8a1a443a4517b931e22d28bcc0590db209aa8bbc0c50c7545d614882851ea113e605d80da89db13e427685ea9c87390c72285ea8e3f1c7c3b75173904a208c3565171a29a086c8b7c1ed004d1c8636c826c8e3f1c8438f863aa2db144c31d871f0ac145ae30381d8a2d3181c0ed5167928645964c4892aa2c707b406351618c8a07e433a915f916626244a145218a0a14828aec5150ac1456e33685eb109218ea2e2c5cb0b8a21028acc81b1071455e33687f91042213c8aac31d0819454e7aa8f63052a3d9a8a8c8b5131e22aa8a7c60903b5102642081dd917a252c4cb41d383ba175c0e94407881218e4203514d835a07ac10d514b8e6e1cf43565149885a105461e51478cce078489f514583de08528a1c5e50baa45060518500a27f110c89d513d8cc217b431f8676a27706840ff51398cc217d433d51378c8244d633086738bea19ca899c0b9017a18ea898c6a50d220134131512f82ae0dd2896c04701b9) (ReplayFast.packedGroup 6 0x4d362e484e4a69700fc06f9349802a029a9a3c19907b6071a9a1c7b3268524d626485528de71bcc49a895aa68b1b2c3a05343893a16929a0c50f0c7525d60da8974a67f265c45e8202a67b06540f081fca677202c4165167a2ce169299cc6450cee078499bc94122f607f2497d1f30ced246e24f85a70a3e246c49753358b4e45944a18676921f191c24f890f0b4d4cce0d68026a663202c420532f8c6e1582996c72d0ef94cae1a4814ca6531f84993c6ef100d4c962648554a647204c2248408a643132498fc5050aa54c7630c8552a63719dc8b385a8a63306b40ae5317a30e0eba917c64f02d2497c24f922ea62b21fc49b53138d8e1302988c7730aa14c3e138832aa61b09c41e9530b8176038a984c72d0ef54c1e13882c6a60b21cc45153038e460b5297fd2ff038d4c0602886d504c54bfe45789450cf54bf68bd89410cf54bee2828550a5f30e7415a83d0a5d70d8c1e552e7a42a487c0c284c0a5c7201c24e86ef09c548e60819226a45f22b42d3521784e20f2a8ecc6050e1e465e28091798bca201a8bac52b0c7545c63a98550a2db1fc44034163805a058c03f8877111145861f092e6a2af1ecc416498f808201142d8498980c617aa25bc4b72429260e14c908893030a84838497f82be16d24bec04d0b6925d60d7802692e31cb428f8551123e245a4b7c663242d25ae33192ea92c717fc97145af8b2e16ba4b0c6612471257e330922e916b198445a49578d7a465a4aac66f22e125463309160929f18fc8ec494b8cd645b247fc46522ad211e147917486b709041ad4667852e45e2100c6670401099e11e82668cf7198433d435f84820d7a1aec24106b90d86120836084d708f4135426f847a09ba166c23f0599129e24984a68953124c25444ab892612aa2a9c6630aa516a62c885a88b4b16442d246798cc219e2420c665108107f633381fc8407199c10148438cca210a41fc665107d156633288468aaf198c2ac45558cc6155a2a8c6630aa109463318554847708ec128415191fe054244fc94b113d244e4a58912801325f40044935930624d243bc98310ed24ee4c189749207260c48148a593062292461c9831185246e4b5891a913725ac44d47a792fe1e9a450c97f114123564bf88d4922b262448a4879931221e248cc989123123664c488d891eb263c49d461d931e1872285c8f50a1524fe47a8962927b23d44af490b91ea242a446c93f111923b64b088ec914f25844534939930224e2439c98110e51e9e4b887a6927725bc3d3468d92aa1a3249cc94f0d1924de4ab868c926b2544346461d9276187248ac93d0c39173649b85cc914324d42e6489f92721732285c9150a150546450815090f3227c0a8400990f20022945c81303d24a2a97bc6d904db08f413646758cc219d297ac1a103ff199c0ff44ad8bf6196425652f3834e0852422c665108944fe333913e8faf196c3eb5151849245428bec24922f9462e1cf918aa2bb19ac8ae42638486098a130c24304c112f624b84bc8987125c26147b18b361ec20aec59d02b90976121825c84bf090c12f425b8486096a140c245050116de2cb85b68b63165c2d845b58b2e16d228cc49b0a3112fe24b84be8983125c26044db8932136a16ac24705a915863358560909f19b4427437784920dda1bcc24906f10dd6124837486e309241b8437384920dca897c249225d4a160d5914e843319bc10c42138cde084a8a2c66f228908563378214842f19bc10b522788ce4a123f9c7f3244d460e123918290f7091c43d514d8cde4532978c6f121394bbe0d98471043719bc10d52ed89a217aa975c1fd0c32154a974c5050a3d4b9e0cc929b8bea19ce33081c7246e19ca442c5f5227a22144a647d78b2e1f5c94d52e58cd6133c2f552e383ae076c0bd9272a3f319bc8fc52e18b463bf294ec66107c24a724b3c1e1246524463bf8967122124764a5891c926324c44c551ef8fe247ba91ec1ab24794b7e0d581d8921f243c27152438cc2490a07cc0f901fa009a96ec1a724b519de3308676a5b708848ee52d986c60e9293dc18324f54b5e333819503fd49261219248a5ab473c24252d39032205c35652d192fe2442967d23703814b362fb81c6a5971d2c192498d931e19944c68840a593204c332844b0fce2102963c6451026078c22691fda3fa4b162de85bb0811485e3bd85510e56485a2d9c5ff0b654b0e09082a5023d4b0606c80268b4f16442d352bf8a0a14922d7c5af095a12cc3a152bd80ee04928e8c66723a14aee4b2877ea5731324273527f8c9e49fa4b3c97f12cd4ade0af92458bfa491295ac3dd067e1212959c243074d4ac60268188a54b0e9c95283a890ff002449f887ea55f19140f0923f8cce48fa92ec36308ca4a840f881f324b916ce3ed85b2a55b06540e252ab83e6144431d52a986c60e9a89dc667089e44ea953c59102be16a2952c04d04bd24c64a58930913b23fc44e491f931e247a951c6dd0edd4a8640d9204839300fc06d41c1839216f40e051cd8cd208848e6529fa3e22592922c597248912b62cb84aca397165c8e5496992d625a294ec19924714a6e25985ae91bb165c32d87db11b94a6623381b3253149163e69244a53307bc33791452422086a471c8e3131e4a5e47b8484a4bf17c492f45b38b2e196c2d95293834e19bc10e821303b6075c07c9292a52b)) (q (ReplayFast.packedGroup 6 0xa2486f54f392d2251aa64c65b0cba467a00fc011003e036a7aacf55053a0a441548f489eab5324151828b1ea95326a648f4aa9e353c47e882e91f5953c617a82ef21753d0e7a1905705124122a77c3af29db055c1bc54eba9d60b8c17a90b2a9d73f0c16f8faea9d3086c11854e7801a00740c454e58016005c0c454e38042004c07154e1a9c243dc1718fe0a9c30b9417d8fbca9bf14fc2c554dd83ea18eaa6dd4db05d20bc486854dba16e0bdc88854d98d9e097aa6bc89d129953560678124a9a31b4c12e4b3ba9a2034c0668b3aa9a73e3c16f8f8aa9a32bfc0688c36a99f012412d54cd81764c0aa65d13326c9532614b90a2a98f0ae412d54c5a266525406d54c38d9e0972a60c047031d52fe12894bd8c1619daa5dc15f239552e623180f8a96f190433b4d1d9a3a109469254b5809a16daa59c04d00a216c2a0ad4150ced52c621d92aea95f1cbc3988d4aa95b10e45b65443a886250aa55c6430ced52a630b8550a94f086431b85e70ac14f6e28287530a4a4f6c41f4b8592ce2e12a50d2152942487aa52c1ef0461528e90f921502ae52860278186a93f1894313840ca93b1094697549ba4421d12a04c44f281244eaa4cc2750dd9472e2fd91caa92f1c6c28c5495808e012c2d85493811203fc0a640f9a8ee03e2a48c273064503e607c916fa8ee086410b81b122dd523e07d80ff004d52360498089004d522e024943ea91320b406893cca8cb088ca32548783420784227940ba81607faa42c8131319520e22c81ef081552060f78216a8ff175c2f38500a8fb502c97a547b832a50c2a2bd47b070e515aa3dd00b072a4102900d201226951e63f383cca8ef07ac0d682148f731ee44a7531b8c7e4c6aa3ac7e707814c660f59318a8e7116410b5435832a50d2a38c88d12b951be0cc8960a8db1414128546b9036102a999c75310894c460d89332a2e31414264917092371414988891aa8d3040c10b5467886e37eaa32c45f28c7040c10c5461886e3332a2fc45f043149b6331926ca8bb078496b545b8222085aa2cc6a10e85515e1c29002a8ab0b5418e881f109d514ea2982e905be0bd47dc5453a8a63e9417190aaa8a70b641778fa2a8a3054c0db544f9fae0b8c877544d809a512e3698262815f065405792d6a89301d494d54478c1a19da27ec92f108913be27e84ef0bd51b7e37086df0bd5511631f85a8a887246429254418fce26364c68676a87f1b3c131543d83320712a1dcd83199a113c6fd5439893e169a7f8c60f0c1a10227bacf751e6204747f854378c8a078417781f8a86b059c4b0541982ce50624c6c98d1281064603981c083170644007818aa867033c4a8543182d22582a17c00d014d47861b192b10796101c3e487d923c150b61a39306a857012406d54298182009aa13c50d284b04442b0542388ba47b2a0fc455283d508638e88daa83f1fc49fe8363100e0f2c1d483a7009a1b2415a825ea83b4dbc2aa541b915e070aa0cc3db0389505e89e9415a6aa2502a09c49b0c755046909913ca81f01dc091540d929a2274091540ba40244f2a04c1dd1089501e2708780a80b1bbc3bf54038bd2086aa00c2cf04f6009a9ffc44903d225048bd92f4a7fb175c2ea845523d54fee47388e5117a499e4c99266a7f307bc95052b186c64a841d483a702aa4ac29fbc1e9089a204c8fe53f58092098a9f9c34704e20b029f8c09b004d1c1e12a82c08dff1bfc38386aca7df1c5c35653ed9042102a9cac0ed272a09429f5c2d108194fa607681fca7cf2514457894124de06640e281c702be01ac1d482c706b209941e1538383d24e0a9f2c07322c11d9e48588c88ec71d9c3b186aca7c71b34260513b83c244ea9f0c753101647c49c8884301ce10ec10c53df83c207fa9eec4db0bd54c8e0d09322a7b724744cb53d98342493c3f388a113254e7e9cf81fca7af14442a4515fa2be19da9ead2130ced4f4e05b80daa7a3208442753cf8356076a9e6c6170a494f2e9098678a793022c0d493a8a78f141430e53c58fd61ec29e1c04b097d4f062f481d6a77f132497d53bd8c7e17b424f9334a777086c086c109021a009a9dcc27300d14ede04e81d2a76b02740ed53b386de1ec29d8c5d30bce07629d7c7e726614eb638286aca75714342b053a98c1207629d3c6d5233d4e962f481daa74724944a353a1834e076a9cfc5c90aa54e7624e8500a73711240f492f4a7331fac1b953978ea6155412885c9272b18640fe5393899e162a9c8d1f1123e202c3a9883f0b8e15529a1d34322d54e3e38b8742a71b0184160538b916607e29c4c5e50ac14e1e492899510894e163a5883ea707113496b538180961302498c9311059227e33281990fce227c4cb883ea6ff1544931883ea6fb10ec420537ba5a21392926c4e909ce168c92653438c0a179c2f485012686201a9bcc64902d61ee42d453778f9a48529bac6350a914dce13c87fb0dd912ce2fd87d1096648529b8c7f908ea213a991c1e926454dbe49288baa6db4b4c31d536b8a7e037a953c7b3254d4da6405883ea6cf1bbc280490da3e2243294ac04125294d9602380da915b22b40e0536388e24c329b0d35d26bf452c41c535d8fea0d9c3d8535b8c2e20fa9acc61b10814d5e167840ca6ab45ec8f89267a4ce44ea9a9c4050c754d4621d934f83de086a99fc01d030d478e227933f23c5) (q (ReplayFast.packedGroup 6 0x364a713c2df05ca0b8c72b8e6b2b0a389aaa9c43b0bc2178c1a3930d2a8955061718e2caa630aec12f4ec5873a102a758c2ff0dd9392ea988e3105ee392a097c12f2aa63ac4aa083012a4d3ac6762812f2a8211ec15d8eb0ab170124ac5559d8f460d5aacdc249048e103aaccceaf05be3b3276ec2df05ee3b72acbc7290d59199e74782e91d0908f611e8666ab1f177c2f193b8ab07560c205558d80c20292abec13d01b5555e2178c04aa87091c16a86a3004d549e74582df1d092c7eaa18b1e9d8b3b14aa0812f88f604bc0a08b189e1317842e887852b353b1623d8f091d8a1e7c58f4ec5825e3c24a9b847b2aae0c042f185d12af204fc09d81db1d893c2623d8eb19d623b04abe4ec5aa4e0b7c7454ec18bc2174475ac833100d3ac623d87a3163d3a9e3ca94d91d623a9c75a82871d893a9e14a82a11d4d3ac67608f0905163ac2ac5c6d304bd5606ac08f1523063b5416f8eb32b0b0124a6c558185ca0bdc76a8eb301760b54024869104bd555eaab95528f170bc416c878aaaf717b4a0a5557825e11ec334866f2aaa04fc11a5555aaaa555aa9bc6c91cc3012412f4e41827208d23c5cf1523063b52097c78b2b02398472095812af61e2c23d812f2aaa0b5e1778eee825f18b431582d7025e54dca904e419c825606abd878b08f62c640998e271cca11f417a8e67028a395aabdc78b1caa38b4749957b1d263a3c24082db1d2e0c647455537873a5604a9b4e619cca120c730557faafe38b2ac0c319081d0b863d2836085af0b5c1708e571d5e0b6c18c8eaa85c30bac1708e6106323b3216bce271c7638c416b83191c6d38867108e3b05d238c2710c2f505de3aba0a2c62d0c562c640a29521073a388277fc1e925ad3bee334866f2b1a08d2775c66d0cd23b9e38588709d7f1b24acb478bab02562cac7847b06f6178433685e30cde5614acc82430d9e3bacacf95a10f161e44acb8efb2a86548477f839d1dce4a943d28283056a4be475f84792b3a54aaad0c6cf163219a433795a10086563412f55a18bc21744a9083a3100d567e2418eeaab3b0fc446687212341548633485e30cde1744a904eebab163bac720559baa86201aaccd5812b163904acc8eeb85de3baaaccd58b1c82120c17a8eaeab0b390423d95852a61390672084831c75565e15e9592ab0b2c7c58c86690bc619bc2e8879d028e5614acac5e10ba2201aac9c04304bd5646315862d0636103a710ce212b070c04207553185ea560a710c5e10cda178c33795309c33388470c8eb0ab1f562caaa958b2aad563604e8232ab1711ecac4c14b1631386670c82a31e11561e34c8742ab0b0e8ca90558385f63ae2ac0ce2d2a823a4cabdd57b08fa3a5aabdc2e32af555fe17a8e84aafb19b4334879910e155ee1808e8aaaa7554c74b55798f2a0d5aabbc6e7050155d6282880b2a153836aba8e0d1d5e0a7c70a4e0d854a0a6470655759dd63ac414d8e18825f04bc58c478b8f061e2c58f55738dc60a02ab8c06100ba0c9aab7c0ed1ca95516336866f2a8a55bca9a9533aa663302ab7d5450cda19bc6508d772adb11346b0556b80c20a02ab4ce871d0a0a2470555678bc2178c1e95565891a3a5aab1c753091a3a8a902c62d0c564812710ce2105560a7c75a4e219c420a847065561808202a2aafc05700fd55761cf8806aab727d49398af8a6471f9c991555989ba16128dbd1b72a55555e77784831e05555623f847d1dd5554e23e8e92aaa31d4c0a58ea2aa9f09d4160554d8be636d2aa5c833074d552632193f6aa8f1e943dd55458cde551464fc447088a110464f55458cda19bcaa28d69087e32aaaa2c66d0cde10f42218cb2aa8719b4334883310e1550674784831d2554fe747847f1d2d3bee77d84831e1d54f640591fcaa7718fc9fb5539889a341aa9bc5e10cda178c3378479063e0f42a9ac44f089632b2a94c0592a5154ce2248d96aa6311e418383d0aa5f19a43378145046954b602c826c963f18ac33686690c3e2c7c438552b80b654a2664c66b0cda19bca958cc90896328aa95c66b0cda11342248d7e9ac719ac3368da3089e358a67bc44719ed1e0e36e866b0cda1c5c3c1876eaa531b6c13555278cd219bc1198e84aa4b016c36c826aaa47078432281f8aa43076411955018cf219ec30585b90aa52c963ea9500963f1f3c41c4b198cd219bc11a4b1196222c9458f8b19163a47d4591551f9a0a109467750cf927a234a77acef51e123bac14e8eb09ee3453424582129deb3dc477a82a11d5d3dc614c82a71d693d3e7a782a1053e3dc27a7d0cf05563d3a448c29d05463d8a06ac037094e224406a551d9216223a817d51d205e0e54861551d870e0e1480f546988be51a2a8dc16707ce2582a34c22328d154660889226aa2f0d34114848eaa2b1eac1ba53778bfa196c9bb536d8cba4db227dc4fb0d8e011426155018c12060c91095010b69465e3029196aa27055405f8026aa2317cca55550f8be619eaa86c1b308ba088c10c550b8ea6542441f85bb0b8e19dc9d18550aa1326544cb8925242615442dc8676a70f1d4c8b887e7270d541e2f9898caa0b1c1440355038f4a4682a80c7f10356201c0ec94ff808a1b1c27d84c0a9fb1c74a7dc6cf0e85427e850907b0ef2427aa7cc04901c553de0b4929ca9eb53d486490a705263d42a7ad4f5050e0a7c7ac54f59eda) (ReplayFast.packedGroup 6 0x36c2be80e29ccf092c17b94ea9cbb0ffc31d4e4b8c0e125c24c870d2281382e3fc8e0a9c8b206c31d4e43892e126c32e873b0a9138c67aa8f6721760a2486d4e2d85764a92713c2bb2a6d38962fe85b09c3b18242cc84990fe2382e0d585ea9aff05ac0b38a169ac72a9c24f8aae923702ec16a490f8992193c2fb849f02d2169c4878929123e246a498c649126216a2674c6530b61329e138846507a516b62d684c299471bf49d64c8b86762d06397877c966f490c8f992c89667028c38782c8965b183430d923e8f17051471085df0eb602ec3c58b2d0e8a20cc3ae4b2d8bbe14fc710478b90da0b5a3aed1c7075d1d6eacc82d905d23aaa333c4572305177e2ef82e905ee3be22efceaf05e23ae216bc14505ae19a433785df046a199a2efc14505ae38840a08666898b012c36684c4890f1d743ad86ac85af121c59982d71df6548216bc48704aa05141ce83a30f162cdc12182d70c5618b42059591092e17843d88b410e3a1ab438e84970486177c2f083130dda1bfc29b91868f1718b431585e10bc6103c3c58b2d079e55146458ed4965b178433685e30cde11e413883d08f1718ac316840f028a178433685e30cde1e2c59683d108f12cde1d1839d090e09541218145166e0b5e16b82d50e3a2d0216bc5e10c561ec433685e30cde008405d8b410e3a1ab413a83d108f2551416b8e44966f0e8c2438b41059e2cda5a0c62b0c3e20e47759594966f0e74315862d081656442f083a30f622ccc2438255048604bc2ef871d06260c642328b3714fa1ab437e86ec966f17441d1861f242a094c121812f0cda19a43378efb0466563c0bc8027157e2acc51b8a05290e2aba599c1451d1e0bc4750878305b23a2c05d853f29f11e2e316862b08161e2a596c1450c5a18ac336866f081e1e2c13884788f1717842f183cf2a8a1e2c7774b1f85e23a82243c145090e097c024804d008654843c1ce8f05de38b2243c6d30d9256520a2cb33069a121c58f8783060205145964b338f0612243c18301163e2c64596ce8b05c62d02243c78306022cb42439526965b2c7c59683572b12050cabf4b2d8f060c0459687991db92cb63c183011d560b9475c879b0f060c0475582e31c622c7c0a18356963f1e0c180834706922c7c58c9526963f0d2c1a382bb0bc2174458f88068f072cb4781812f194e2cb4337878306960d446518d7f06060bfc7338ec3166e323c0768b1a8f07329c5998b2d0cd6178433485d10f063c5c58f88071ac61d4c6748d7f825e329c596866b194635fc67e4d638ba2329c596812f163e17844038d631946340c6bfc2ff166e3b0a6b1c66b0cd233a61a48cc98e1e16323c1c3051daa0b9478a87831e11329e5969564994718b43158ed5081a5604645c2e31c892cce599848d165a3a5c2448b3296833a2c17282df2b4d2cde14a828705263c447598ebf1c392cce596812f16662cdc1808e672b42052c74b4b3796662cdc5a0814b2a823a2a5a0c12f0cda19ac6e8866f19822d4458c956e966f2ccc09781432b42397471383490696568417294df1cd52cce0978b2d0c5a18ac2ef85e10cda178c2e8830d06063b5420682df05ca0b8c6cb8eb31e2a390c21195811bca0aec7604b2d825e18b4315866d08762cb45998b3706062d0259bc12f0cda2cb43358b331ba219bc6609553166e2d4458c8d7e966f2cdc0a58e54966f04bcaa98b2d16662cdc33695a10692341c0a58e870292382c1498e92968310346cb842118a52cde18482ff1cba56840a58e8a96672cb4aa9843b025e18b43158b3306160c2417f840d1cba3b84aa887a32b3d2cce596843b025e19ac316862b0cde2ccc65c8b372a8a3284205840d06d20c1418182cf16822e1c645834906a2323c65e83e10ea63c3a645c66f0cd208dcad14b41825e19bc51b8a350bbe178c5a0817f073a009c034808b24e6323c1ab80db1d4e392a5a0c5e30ba20764a9781d6966f10ecab34b33965a10ec09785e10bc60f4c227843b0c5a18acaa2840d060a0c0c59987a31ae52cce227866b1ada1d4c7518e6d01da052c5974b2daaa610ec1a68b33166e33a4ab38c8b089a113c6b18b411659322e21d8ce92ace0d3c1a3866b0cde332418295a91916328c65387531d9238947874b379666554c59b8ce985fe33262468e8a966f0d3421d866d2ace33a46648b37168312346bf4b379682112459b4d7faade0c0c7454cc98cd619b46648da299d310ecab3866d0cde35fa599c43b0c5a18ac336866f240a103417f8b3319d235fead48caa99d333a4599862d0c5610ec20682ff060648141a6866d091a55bcad48b3699d32ccc316862b0876103417f92050cd619b4ad48d7e966718b4315843b081a0bfc1818305240a0d3c1a3834d0cd6558c227848d1d462ccc6748e931d0e0a4c14382951c163a1475f8e9c966755bc3a98b329c4b0a4c14382951c4a3aec75f8f1eaac719ac33795632b52328aab1c66f2b52558c65355a9891a568e74983b91d0d554ead1848d0c5a18ac21d82cb081a554c16f82e505c6569e7428e2d2b0a3a82a6fc66b0cd2537aad2c06b0249568e316862b08760b2c20685e10bc655141e9812f0c5a18ac21d82cb081a554c18583091c4e0fd4aa855a18cd619b43378cc11ba203b45a8559f8cd619bc2268cb90ea632f2aa8c66b0cda19bc6cb8cad1b1a03b459c83512aa2)))) (q (q (ReplayFast.packedGroup 6 0x548ab48c8152c195a3e13d93b8a4a317740d49250ad1b10746c953a58baa4e929abd1a726ad5a2e3a98c4887ab11941ea45a982d216a2b44c4211b215a1e2198d3cad0b44cc071568382d24ef2491d1710ea61414264892326fe5a0630988a0acff487c2db85fb230d59f61a4960aa65701ac995519f8d9a467ab3dc3352bc159e60ab9677809a063aafdc2712bf516b602785ac84ef09dc034567591f6484ca8755a1893e3092057c0af255a183cad0493f927e234a67bc43f19ed59ce264950f2ce3250448f92faa7ab4f5447d566f809a096ab36c46508fd55460bc9550acd706842218202acd30c44b064cab888e32aa20bd669082e104c60756699a5610a461a5667a9e61dfa0b6c16d26291f1e3e393b2accb109c60b5663851e54a2b30c42d1435597e1248247080d4a063ed9280acbb05ac607565b886e34eab2cc6cd0d964852b2bc4371a6959560238188aca7249c45f81fcaca33034b088bf6ac9f1a643a0564da91e0532b25c6a50e815926049814ca47f190c91f564780ba009a991cc41264630bab22c19503422ea2b21cc7918be127c634560f9b36583c6ce555183e25542b20c09702fe074a9e1c53927854d5e9ab8026ac7f106461e563d904258bab1dc419187d2c86198833706722c82944c7f908d20d8c94493d0ac0b147cb02882c80a712d44c794952966014ab1cd20d2c1958de0779314ac6b10b460d563383b6075c1e9827b2ac14dee9bd8944ac631ab439a87298a1e0b44394562f8ebe5832b16c339168115762ae85eaac571db4b065629886210646055627885210acb12c41318814e76263939cac47306c20b8d30ac43104c2148c40aadb113cab65177a2ee18ea1a5c46504e20d2c195561f8ff211a49e8561d814645aab0dc7d90f921ab2b0cc3392acd45de4109177081a14663938518a37f17e48df56179132048ab0ac6831ff5584e44c8120ac2309c4ac7560f893e369ab06c7f908e6213ab05c271057d582606896078e621492b02c49d0f663a8a406c80b101a365ab01c5052a410d86466872106c1580607f8273069250648c18326abff1f643e4920cabfb136437655fb88ca0caaafcc27106920c8aafbc395219957d63c78560abe70ae4ac555f183560f4aaf7c3d307961fd41bb55ed972201dc57955eba3e22112af4c0731e79579e27b84f505924e9e02893a6897b12fc25e9187008a1b1c16455e5809a0982af1c6cb11bd57863988780abbf094c1d755dd809a50faa77d4ef074d576e0ab8376abb31a5c3528742a71b4e3404782c8abaf13dc4c784c0abab1cc419d80d11fa5516634994588a4f1c7416a45238a46182c293531389ea4c4aae9c157081557461a3848e831b01340c655cf8baa175c1e755cd81da154aae5c05d01495726ae28ebf2139571e84595c5a02606ec7a255c384f60f4a1e4c3c9078e17aa2e8c5d10c75570634986a10e7d56fea848844a803091c52e9400a4cf1b4c13048b99172499aadec4d70ac125ee33584cf12f556ee0878026a71b4e3416455b989a21bb29c6d38d014d56de0398124ab6b1ccc0688524a7274e4c28055b383fa56c60738560a2cf127c8b38676ab5f1db442786352b5b1584267858ea2ef19b44109177081952264c389190c9a1ccca4455ab84860e92ad4c8390b5f17ec2d755a7965a2102ad1c255075d568691b9134ab3f138409255998baa175c6534cab888610fc6b44c9f993e32ac65955958d06421aac8c68320f14f3630693ccab1f1194975491d923a25b2ac4d0bd05be43b2ac0c2d50d22098aabfc4990b3217aaab3c7310ef955961858307109d558e26b8584aaa70c0417f83d2aaa30da4aa055459fae168c7c05541834a0572a9ad0b905ee4452a97c5cf0bba075a9e0c5d527814ee60d4806889a7134c9dc5527849209141e84e6589a601a2655c43f1955398e7328e630bd554862c886471229540e5098a17004d53e64fe89fb004d1a360c193b6810b21f434640838106000404254df83564ed2a63c4730ff206ac98654a9875e0e943d583789463042c8ae4a2f945e28c40134a45948a29240135493835202340ea548788d65202618c441087a30c2a2ac1b308e20862a26c7530ef950e63239438995710f42208caaa8330d24a4953f98c8a50529d6c0c128a94de60cc9418a3c706848f14f71888a54d2448c2a111213b761c1950291eb06b47b841518b2a054243cc59510f11e9e2c988f48a17164c3d34495892a142a368c66d1db916b636885aca66b202c8f45247817653e290cc043298d481623393f8a3fb17c49bc50d78bda18fc99a4f09834e3c22674c5f919d13d561d1944c8faf17ec3eb4f1f86d61fca78bc7532952210a78ac80b088e47f2788c675128e3c3e4b487809e13087c923497b8b2e25ea77dc4c90aa125c6282864d12e13be60f7866f1036197431d4eef83de084a770c21d034e076c8fc92729dbb166424c86090fda17aa76ac8132a1511fe90c847d08fe41c2764c5610b093b0e1a6848e9d8317a44034ebb9d760e441cb90ca9d573aac569873115d13aee892838d21ad3ae604e87109d671f9ca834eab8e661cbc5684ea788b60caa751c5f90ca648524e1c0d313853a86409880b153938c615c825e908f3d547188847214e0a6c7ac4e97892e126430385009d1751fc8b44e87889a39b642081ff8b9607fa735c0130042) (q (ReplayFast.packedGroup 6 0x5e560d4808d22d15e4e8e792c8a58b4b147438940a807500c4275791885a2c1abc7c5dd0b9e076239cc7390d594dee2f984c926f557b60d99211842a484410d559788ae0b528cac5990b3618bc3189596a02f46548068391202d46561c78399211d2d4e35e9194963b57b458e807900e62d4aaf6d5ed178946562d191ab232a1efabc6c14301c146de34c8710a0cb0fcc1fb906480cb019c14080650bd508ee8db823aaf1715842c4578981b65e1e05c8212af0b005400680a8af07005400680a49f4753ac17d82e51f455e0601f84f882e7053c0b9577f8f4a0d7a1cdc6bf073600e411d577d801a097abbdc6b5047554761da951caef30a1c11d57778d064252a1ec3df28795dd60d08202a4c317dc930545b88be516abb9c44f270d5dc60f58212aedf044411c9454ac2703b4b4f9612915b22b4a1c55d7abae074a0b8c14f02e15db6bb2976ba726163abb4c4d10a01037e010801301bd5d9e1d0912eaecb1814300858eaec7144c2b057618ea65d1abafc63f0c821914631533783c24cdc33c575d8486091415f575b8ede0ca2bacc6452a4622cc4a18678a887141439694430cf15d5e0689755ae723ebea6b8120930326047d7551da32622c4a96868906bd020e35984e10106547425357538c125d460ed81d700ba0104a89574f8b3a165c0c7574da7820f3aa2fc1a7043e517aba5c1a728c957961d195e4a51f015c015811700fd3e96359823d094e240c46649839f4a260a8bbc46f03de20843369176a23f07bc4109154a19b17fc94740538bf6014a862c72505a90e161c290c5071a447a1c2c37d070a4332ba4c7f1194d5d1e48f91f10aa95d1671287deae87018415980aaae8342d4864829121493ebe81f9043054e41227d2c2e905ee0bd47e9498393060bc417d8fa4930742f41778fae9303260414e89829303260483b573fa09e400c2d19046a7bb1ba49ee573d8fce0f12b9dc1a7043e45a29cfc91f22f64e7ab9cc6410cf15c5e4b2896d123e484c33c867b0c1616e42a853c78cc619049e3565382aa061a931c5970b361f7a2acc7f9109d15562aa82510b8e4d6a2abd69f12825c5cb294201840608042e485cb0c32186c2ab92630ab15cde3508376a52700ac357851d206b1384253501fa06a0e5c80f4ee1a52607ac77057358452537ab99c7531ff55cc62239708ab67064c2f395b2ae5f043cade572d83561fc4a935639903a58e29a1c1cd03964d0ab95c7030df62072962c1e910264b1433d5709a3e245ecb844da39b46113421f8dd09b4736342238da2ae53365c3a98d92ad3f247c8bd969ea81f0cf4a0754bf917652fcb93c9250b721552b29c6790cf6182cb2955cd8c8619e297ec4471dff4c744a095cc896f1f442fe84b699574bf477f44d3811e134a64fccab193d51162f69444aa8307c4aa056b58bda5ad29d9c7f5276550e62f79438a927181ca4948f583d623d2926c5f72499556e4f9955aa98b165ca624f158c863c529ecc66527b148be2f8922eae4b1f34256572380d65c863878500ae3f0e7c3d587deae3b2004a16571b8de2048c27380e7270b131c2e393850ac15c6632185f5128a22bc4a18987105a5ba41cc92ac9d0f07a48f8917b10263a1ab83c4470ea65c0ab68c1a12da1573607697070cf6183c30585b904024dbcae656538b7a594ab8bc60f0cf1594e076965304a15c563f69704ae275b9c20557118fda5c3e3b69704a72b03b4b83867908762504427917b123e1d2c9ca570da6aa5beab85c701100d3fc633d86790b7a16ec7f851d7888e475ab84c2010406186c2e257078cf24c744a0455381da17cc33a84c91282154c48f896aae0b11b49e85703a2f647c442188450c3607fab80c6d30fbd5bfe22388f711f6257c8f89213288e1712b7ec6f11e215bee4a08678831b055c0c656f999460b2258ecb1d00ea3422b7bc6c92deb013413156f384ea0b1ab78d23703855bbe36587deaddb0db41e756eb9046209465191730fde201ab74c39110595b9e2ce859b06e95b961ee8484adc71b2415a9252adc321142e38f16adbf138478853078e164c1ab6ec2cf018d5b4e45588af22f62514b6956db80d64762b6cc40d0c760c0c18285d90ac156f628695bcadaf0cd45a056cb80e65b2ab6ad213117a5b4e89a860f25ad10262fa8195089e1f9ca0a8b2d0c1e1022b68c7e708115b3e2fe9220a7974f2c4cb516180f24582b66cef10c755b2e1f081c6ad931c0c40349378f6a1edc49b531d923e45ec07682030402172498e56c7832a080ab62c79722b15b0e3998524ad83144406347d9a6c21f2435687d926c1504e2cc9412ad7f073c16355ebabd62502b5ec5490a1a1632b5dc41b1b2955061b69540ad7309ecac755ab849256aab5bcb4f0b662d228a0c60722815ad631f85a4ad6716742cd8378ad6309cc9dc56af80d6076293ec66b24f912e625c85b0ad5b01d497f56ab81da4e5ab54d1cb238212b2b53c48d059156ee08595baad4b179403456a384fa0caab50c90312b55a7e0769394abc30cecaf0569d8676559a9cad3950b921552b4dc33b0f011d263a488f2ad3301dc2735697a75a0c92a5ec0750245154e45d917b124a2504a5e8552a4af1ab48b99256a73f03b49cf569583fa4e54307891f128244d2a5fc8bb22f624944a094bea6f74dec33a564d86925932b49c4732aca0f4a8afc64522be) (ReplayFast.packedGroup 6 0x16492942dd85b640f44a982dd20a20ac417042dd8d6e0b6c81e8953050605cc26e805905ba401c01681bb0102223c49e82f120be0aec8d7906891c3053ca8e42dd8d6e0b6c81e89530506014436a826302e613741ce906105e20ed482f82bb20d21b6486792f682e70b6c81e82dd1e760b84470828305760ac4834905120c61abc36c895920ce1b5402884c304c6167c1bd817320da342c1ce906110560ed43df952d2a8f464c4b94d0b80a21b54131817309865b3c8c3417386f6014436a84c30b3e16b41cf900720c200b40dd814f02e65474451495985c20b6c81e88e1057641a415890510db20b7479d805920c60a0c01884e112b20dec685906d1eaa0e7c949d00720c206ec0a79253810254744434d0b86f61384357882b16b21bdc803895b073a24ecaa3906092b31cac16d903d05ba0b844708283057641a435782b120a21b6479d84e10062016483180b320da0e4441586f71a8e25644ae88652326223469a92f707be0202470c2db207a1cac47090692a6e602a470c2dd1e760b6c81e895320ce0b8439584e111c23d54836980b20c620ac15581431a162194430835691c30b7479d82db207a254c83384e100621cac80382e7301521ce32c94b485cf254c83386b90092562c12d906d06f6168c8d5890712ee238216ec2dd05c30bc482f42dd85b640f4021872b0572602c09d978501b50b6e395981a856f0adc929423f829e0b82095c0b7025502cea688f550da6512c9fa82830052014402182dd05b660645b082b105ce41ac8099099301e4274ae39059047e02cc24986d900b20204443919310e654b40a783b12316420a173c2e7200e419c834906320a2138494981bb00b2607e485888f01010b761418f7d05ba3e6c7cb8f2716c20ac435c8f991f1a3e4c27086d900b206ec0408889111e240c49e84a70e621bd2c05d80b1f1e0b947cd581da07a0b94825581b85ee0b7c83551c58f2a4712135c6d904d560667a282e71e7538c60218e30b02f1b64a96581585c60bd481e58138d421f7aa38c6f728e20202c08d81118c5433e86786f6b02303444e2580fa13a138484c580d85c641a2c05c2fb05c641aac04c4dd014d1ef62d1803b029e1e941c587bc92af168c01d87a50716255a16dc2db05e60b9c82f42dba0d60b6c83c42dd9f223e6c16e8f8eb00f02748a756e5867a5b92c02c10d12a93b9e3ea8ee6b007254c2da58018fe24c32653c1ab194d5c0e22397028aab22fc4cc88bb124a03b43a98554afff111cb819296affb172cbfdc5bb038d52d602894b4aff3040ca2a57f7847208d40d3934eafeb4c442f557f386a602740a655b58a0a56d2345c4930d7a129c480890712ee1eec34587a510f321e443956ffadfe44f2bf8c63f0c863552b3ad67509095fbe40b935ca6b74d6c77d57ed8c8a033419b97c2afd705a42d357e9888e4ababf3c2232e895256af59242832f015c0cb81c2931f040c07c9495131e0532bf2c223091d5f8e0f7863aa6a7100c9a945a98c9616a2beac1852fa9014e0c28052afc317f490a57df8faa5b3abeec32f091d5f6e3879392afb3192c0b481f8afaf1fb48dd57d582fa0432be9c64f019e1482be0c1932f814a1e943921e9e2b078478a57d183de069c10e8214af9f033409057cd834e087477757cb834e5f06235934e9dc318247704d73af8230b66168d72a57b0ccc95e4d85812e0762616cc2d10ca3612866c7d521995f2620397c9081930b621c8c2caf9307c4a8a57c78876545abe2c6df0e215f0e7d78678af8310b461657bf80ea0492ba2c103290d579630292e4a407069490151918da65794203949f073e1eac8c89744af7b1b4caf257bb849209141e550358d6640d28c4c1ef104211bc206426ba31209aabdcc4770222213c31a86390ac2179c10d4ee79dce201abdbd6e7225e1ebc31d57b5814645a2bd9c1a502f2480abd8c6d1157d22b61f4816900f222b2967d2cf0ced271e1b1845525d6271c20340e590f61c7407282d4af5f0b24163825304e64d5abd6c11703855eae2c584ad0b195ea6124824708215e9e2cd8376ac6706acb1957a5866e272a590cb212f475e8c681833b16355e8e19983351699444e7c881171e79443e88791130ee64442bd0cd631545382e3368e0aac9f06a44c444db8d1e593a031c4f100c6136a928c1a524a15e7623391ecaf33180c11594dead8717f426156a1820a5432afbc1ed042551ce0078378a78b116422e8378a03f407c1cc95f6a1870e5c8614b6387120e125b0c2bb24912d7e10e92dc96bb1ab48b987c506d64f125acc02d0d6213842d184a92d421bda5aac22728e52d263a9880b265a259459ec91f23e24bec598c5c7107d2ca63f883ce962b17d41e64af383560f3a4e3c2ff091d271659e97911692271c4e2979d16522bcc583c45506c64bac203827d05a2482ca0f4af3960e5e645ae8b312f422bcc2fa979116922cf442e8b630fce19144368865081219dc5af8b61162a25044a1880b08b247c448c883f0e961d4c5ac8111269e179c2b085030a1a2d5406996c2af432cf4bc88b4910ba2d8c7848b15160e0784919886516c15e7e8fd92850082063abcec433160d5e6e22a95d0af335e444378b48967b2cf42108b06aea75d4c10c515583de20843f69154af2f4d0435651eb8fe247aab7fd747128122d647b96ff116a47c49acc5bb26b1))) (q (ReplayFast.packedGroup 6 0x2acc8f2d8771dab4f2c9644a6d9566112477f420187421824c438415141e008400d8201138229f470e985f146e044c11a956e84030e84c43820108b629b2616c0a30e1e3a5a536c43b141e004c0128021003629b4542420190da283cc4383a1040230b454289b500260094010801b290a28bc10f81a72f6a1632616c1ab3001080643683a10c12621c1f88a0f0b3212646168ae313922a14705985f23ca2b9c51f843b040130b61d08609082a0fc45078013004a008400d8ed523ca30b452689b506825214517885d043e069c9d08219151201ac07387532e8e585aa42ceff089a217454451e580261a9c0128695035638743f883cf06ee097c3c54ed58876283c00980250042006c22d8a6d936a3bfc22f8a2e8743621c20a83f123ca3b545369485074221b422d8d72874308a443686090d4e009434e86951ae606ac3f891fb079e49d41bb83a10e22201aa42c6092e6a21b46164a6d882a621c8f282291d863b5420a988723ca29b4436846115d529b6c45843b3122621cc3b8ed5290a626c5368581084a61cac4dd88730ee624421d87e71026541a536c49715861074c1a8a6cb12f125c00980250042006c51e93771489521650f8581290a17cc504588bb12210ecc43988b1026625aa42c7e72909625e3f385ed312761dc4c65891b10e10548f28ed530f721b45715877b0ee286c328864b15b13b56c4889411daa625c89e987a9dab3b54c43989315cd625ec4896fa9dab62444a09887141e10548f282290c1261fc89e987b0cea3b54c4b8505313606acc2f927514724b1c504589b94fe15e4540587b8c8661eac4bd2c9227a1d4c33a95090a0a625c50698998af22822c4bd2c7084a625404f85792e7621946625895892e2b0c9bb8ac8b0ff286c432987eb1271054c43885d23c96246c438a0f082a4794c48988ab0ef190cc3b5891a3e25f1cc38588f945621942128aecb117621c20a91e510ca2174576842514554796559849731162aec9bb8aaf0c7e47948bd91f13122623c51b58918c12617c0d38a7d25925ec28f2cab323ca2abac47d39b27ee29f40d597b0b11b2aecc45c425140962262128a44b10f10544378a0510c6109455d490f94562b84575890f15956216c338aaeb10728342bd89acb103216c4358aeab0ff10945724e6b9cd6390ac03c21d300d61f62209870b0f71914c345879a78e2504ae658778c8a18fcc345875834e1b42c39c49715b64ddc574585b8992616c0e384e50d660fa4379587190261d4c421586f892e2b849bb8aec95b3125c56c586d884a27c2c35c75320292b66572937715b161a624b8013004a008400d950326ee289ac33c497002600946748ea330cb1f540c3581d8fe26072c31c81b282560e62fe87f12afd2b5e415851e955717f4c1c4a0f95ae2aac2168a0eb06b1f54c1a54138cde07bca0958358bfe60d2c0ec6690c0255fac0dd81b3039618611197f895af61844328ad6b0c310e4507585f8fe219bc0d9957eb0bb18c431585eab0b717cc95c4faf9f5e19dac2cc65b2429615e0a080e0b0ab003c0fa5853a31a486a4b8c4c9093e25c2b8fc6d32e3d6146026825eb09f060c8e5584db01a3e6208cc1191e4d49e60c19278b09752ac2dd9330b08f059c80652a5a5664a92373c5ed13190196111866f02065d14a349465069a611c31981ed0bae17a403286990dce612616a8328b08f088c081974528d20d34191832b03da4c0ac22c353091d601e0d39806b087197493e58418ea65bfaa08d411132d60fe1129744a52f0d0c2229825252d60f6bb3822eb0770a1c88357ef8f925fbac1cc7d50b6960de3fa836f079d60d60c185b4b0671154a8b5831938e1154c17c1ab2f3e0db4594582dae064792b49c7f92d2548261b1920925d560ae0c197deb053069c10e922ca7f706849fd973cb04f11149aa83df252d60968f8891f2dc31d4cb705823888e0802c10c1a70206084a100c7530aaa03b4100581983de496c23785e9223e085ac07c111290d5dfe0b49438aecf06cc3f89362a83b13243a980ed283a4fa2ad8c3e502d64ab2925c5f7249554c6a59944aa7bb091412182c0a337466c9ee552d8f565d9aa8ed057054240eaa76c5132b61477e8ef832888230b4420853b5a9da0de41d7800f2a6138b671683a6a4cb499483f512d816e44b281ac03120694c4e11493b4a59b006c01281b72afd4a4e86f829d21b1494e0fe8941237316f433b51af80f24b328d5c29b2075433e0399616a0c717d49bc50518bea3cee0cc96ca9a17008401281f52825256691b943c8f131c5c3c487428d6f14e498942e7809646e216ec1430a72038216dc00f06ed05ce14b9054816704ec070400792662262001c2e520c61cac16d903d02e6137416e90670d7202cc35b906d30160124a9b83911056097c12d90690d1e0b9c803839d20c21e943dd897312f2464c4588909000e41444ac84a7000600c4bbf8f3b076255aa4acc72b30160bc482f851b2f190b9e01d82e68d6f1b4c12f8049301502ce16e906702e6137416d903d0e560a0c178905f05720ac479d90510062016435b80b31eaa0e7c1bd92928d6f0b6c81e82f120be0b7415c91d902e50b8601d91aa85bb0b6c81e86d505ba3cec71882e085bb418c16d903d00a21b54131837b12a60a0c0b984dd05ba41b47aa839f200e418401681bb05e2053c82f82b120a2) (q (ReplayFast.packedGroup 6 0x26e485f8a992a7e2a3caad8941123e45ec302849714c64ddc32e8a951a162a7c3a996ab304a5bfc519843b01ce069cc2f821914f2087c2228a8c9a1719c4c3b883b0cda1fb4c3a8815272a342a531ca01153a298c6bf8a94aaf71d4c3f3883e9aff556c54e8c2d149e0d044a38969129a22746bf843103ee2a34092812100d603b4b9d8a329aff2a744a7843110562a346bf877c94c7125cc48818314c5556e24b913d152a4ddcae68a9caa7f19c49cbc4dd0b1942fe1008a0110da42fc546535b82d23cca85fce6b217d496642c8861153e2a7478a93351466617c53c4a63886e298a30fc2010c3e2804100861f24b2219421c8a9c9aff1d4c6bf52598c3e0804500842d151942fe2188a9c9c331d4c9ad4d7f90ba2a7a53bc4451e2d187e3388a0f24b255ecc3b986f14ee15e46bf8a2b141219d44a0861f140a5c1c2be8a1e8c3f387430f81ab0c12045424b8013004a008434a845504524f3cb9a91eb2f3e556c130834d242a200477a4d7faaf629dcc3792591c3a06ac2bc86090fe219c424b8013004a1a542328ca723d60f4c13095171afe051c0ec818f26ee42fc7068e1906a20ada85fca5f14a63c5452e4d7f80261a541308e1d0c3e182424b80252f3e4ddc90a887110020d444c0953f14a529dec37867130da4964c3b957b141e1a8c34e98651afe08cc85f86791282250c8bd891f22ca21b43b7989f272e27bc57085f5032a50c42d487b30722507c53b5397869a004c34a939701ce57ec12f81410d461a5443287411305627e4f58adb0bea0654a1885a907221ecca0f8a72a17f61b492c86711afe08ccc3798772af619e44a0894722f6247c4b4834d217e21b450f5893a3fa27e285fca2b141e004c351869d0d2a1dc43a993970ede039cafd89f504be0cd485f877f0542442a6bfc01324b20094c3281890ce261bcc3b957b141e1a8c34e857d0cf21dbc4a0894322ca624c51589d3143e1d4cb839015140a35fc4e389f8b127624c53789eb15b617d40ca97e9286205a42d48ab7072240544e3972094df1d4cb83901514de279c4ef816f138e2762537c16902ce2abc4e38a6eb12727bc57092af032a10ecc498ec3157d626e5258a0f0d461a743b7986b1481626637892b8b0df61b44f8986f146e10e4c4e586f885a27c2af5c7e7146e2904c4b84450ea657ac89e557ba4b219c400980250042006cc3b989b30de28aca7c844f0fce55ec405898d0be66262abdc67130ee55ecc34586fb1364964507843930de15f4c4f586f83c22a24576986f28fa110c4328abeb13f19c4c3b84972e1a35cc543989f0ea64ddc53e982d1505627e4328a86b13719c4c3b925930da283c00980250042006c5258a2f0fce626c51b989d313e21b4520589f8ea64da44cb92130cea15e451c589d90ca2922c4dc67130ee11142bc8a39099219d44a0891f23e215f478b8a40a4b361b442e885124b227c45248431146d6236338987710ba28dc5208679128e25a4b0f987f8e9658b292cc85910a21fb442e866d141e5c14c3f8e1d30ca626c92c8a1708622aba92cd8653136004c01281890bda44f44a19165311a28144ef84370b5229ac3d99258b11b1d2c218988cb1372aec51389ed15be4abc0ca9892b0cb125c00980250bfa196490a98653121624e23e9430b11b623451358918cb23892c3fc7ed2e0a1d2c42e885910a2283cb8b987f140a289cb168a1eb0ff19c4c3b885d10a219e44a0917b3122451cc3f5891950e623e2188a7cb0db61b4ba2588d943e622eb8b962cb1131ecc40386ef0e5e1deac43ca2b08622bb2c36c2230936166477c986d140a61fe21c8abab0db126c2cc8ef92d3f10b4b4ac42f144d2aae0b38aab14ed2d560f78b54a97f065407694bf2d29494e32281e101da52fcb4f9252b0931a0c80a580182be05a48e58ade9a17342c525575b88b6545ab90ca730ea629daa31c21d034e11dca31556f843a518a685c8151a154f2e10e97f8874301d49e586051545080620a8201074262329e5c497093201ac03a97211545080642e820087432144100c201074210844328a269dab0454bad8a86840355bc9e5864327ee61b4ab786432796004c012802100363b54100842529f10806100988707420454badd85f0c0a585e436858c874310541d051678bda459aab7c415310e61fc559548590ca2b92a05c7d50959430e83290808403080486193cb884228aa555c49702be05a45558ae0a187217486151e595b6160456150c38402105455f8415140a10944288aba8403105410083a188422812100c201074220ecc4386a30d3a21b43b790c3136a26bcc2f86050b19430e34e801b218647941119861069a040c19598450501479600980250042006c4f888653111430e00980250042006c22f845b145d080610090c308961f9c2fa8813310e624a861c3a11076621c1f886a300421a744e48a3f08be040c1a682d510da5d6a1d0c201270622fc4cc9887141e61dc226886d27ee61c4571420190760804351869d13520e847d1c86d0edd0e86100834d07e21a8c01083a113b63e8c4ea845f020661227d1c44b0402621c4f481e9034248cc24b89ed26ee502c4f343a1840261844ea988713d24b1c4e942018742621c100987f10ba4794c474e679cce3e8a536c28106450e161c290c307220e121d0c415141e621c10083a1138229b451b81a72f62) (ReplayFast.packedGroup 6 0x272a0cdc49b0b323be403789a90bea273c24b94ab128625148b288af033626d40cc943d07be057cc4889c524be26b20cdc66f036660e4bc8979d23fa26ca037c9cf0cde125cc3a8f091c3a27444e089b50fce111421583cd136617b4c1a89c48013283c4dc861f0ce20804248801300421a5400d806f038a044c1dd850b077e03b4c3b823508f6154c4d38a2b03c2494c4368eff0cf24cdc22b8941032606840cd819f273e2a2422985091c3a47acba488f32e42297c1308009049e395a2a9c61f077619c40e289b9077e08d400d8021022621b43389877141e03b430484990aae1d4c50f8eff266e19e42278193129a35cc44e87f12e92398c52d80cd25850efe338861f038a0eec2858a0f14960efc52087532e2e61dc4f88679129a22742c68c2d145a0d043bf86ef1d2e01ac06681248a17217411a43bf8ce221b411a43bb87760efa252c86d146d11463f38e188777283c1dd80ed038a006c30f89b908a21a8c34e8577185a290451682810682142c525876f0ea65c5c82d877f052a42321dfca0f077603b40e289b90c3e19c42c683bf10b2292a1dfc0250026006c0108451145e21b451b8445077d114630480130d2a1fc470e81ab250a5d2423296331d2613fc51691eb1d3a09841508e848777006c30f8021038a044c50789b91caa38741dd84a508a22a2472a8e1d1dfe155c223875314fa21b46b944a58ce21fb44109877272911461dd801b0c3e00840e281131caa387450786710d3a11442c68c2d05023fbc77f83b91fe511464368eff089e110c55f43bb8036187c01081c50226395470e8013004a28bc2a986d1149611442528ff307760efa2a9c01b0c3e00840e281131caa38740128013145e064c252850b90ba28dc4f8885108622922252c01b0c3e00840898e51141e198c52587e708a215dc51c84c90be617344998925128224d4305867488a3292c50786a30d3a29043b79732877f15dc4308a39149217cca3c41c59372187c507922b0c1261d424d85991df23c24c2f867130ee19e44a0891f23e207145768abb150e11148f498250c2e2ba42bb8ac908d624d407397f6838b61d478481a7038a28ac21897b0838b61d4784867130ee19e44a091f10cde18240d3957f0fc2617c24b880b108220fc21d87532fee29340738577038a0efc8f48a05155e62440c1843714d50efe00980250042006c1df41c580260094010801b038a0efec4794f8838b17b42c8880b0ce261dc33c894123e220fc3ab87551082247c4a286090cc612448f489a31546132449a89330a120efc0ce81a3038a435c9bd815f2d5d071625184a510fe4c5449b850a80df283c4dc861f0ce2126c2cc806f30ca274c4f3913d128247c40e28ef913da114411c885d13de202c21b89d92f3a276cabd855288a3126c2cc89b91df227b489e894712d225048f88a0f23ba276ca4380e7245a17a422889ef101647a49c889df0aa721b44f5445190ba216491189df30fe27aa0e2ca0f30ca279c89e894122f6004c012818913a626e430f86710042006c08989d5046203b498e81e11fd610ec9f4816f032606844ec91eb13b501be037861f1372154c33881c523ba585c11c41c5941e19c4c32861f038a1dc42c641c5802600940c4801b014e19c401081c51ae629fca7c8a8300ea05a4799886d047107162fa867130ee19dc4a288af1282198c00980250042006c0cc81c52a06282450f85910992216449987e7145507160cc85f5038a05a45618adb24c20f7c4368aae838b0664925943d158e21b4551406f893616644dc85531df217d45078671092e1264302857730be61dcc328677128225148f888af00de287c6b98a5903325b2c0e1972314b501be2fa8a0f0ce226e42a985770c0a617c0e298770cee2514457894322ca25048f886a30d3a187c11c885d0ede116423d8013004a61940c484dd0936166477c81fb0a36080424b8ae1304a1d4cba380e701d603a49a7819308a2289cc008adf1daa40dc0e185a920c655ec037861b0d1511463a985f50922004c01280210036202c9b4957b2a161f943f194f9133e2a0c22885070b521edc3a44ae18bea125c5708a2b151205a42d48199253a1ecc0e196db14bd29366b98aeb23d22ada0e2c5530c0a617c2bb849b0b3226e477c85f5141e19c424b8013004a1264010801b30ee619433b8189128225148f888af038a296450f8a2729f2066482889f50e1e140403581c707be281442e8a4d145529662bb86050bea125c24c816930022b6c541819920a22964387850100d6071c1ef8aaf10ba2aac526c7530fce4da20e2c60530be125c24c846b245a403c0c981c3038a01ac03985010e1e1a7400d8a4d0502298e1dc90048aa726e430f8671141e004c01280210036044cc3b9865046206242a986050aee298c4f88a3d02d2626c73888510fda2924c4692cc94c717d433898770cee25048bd849700260094010801b01da52fc0ca931d27d23fd47f5874b08760784a818a1f0b461d4c7fe8a2b0ffa4f422a9c5f50cee25048bd8013004a062433882310036029c531819527d2154c0f08a0894c728e44f88a3d00ea4d6a4dcc61f0402283c4dc90bf2a7e2a3caad8945115e298c4ee85f51a1628cc076819526722802685c5f50c0a125c24c985f14f206648288a4f0e1e140403581c302be624454a81691401298e50782010c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x141432086791286246428f8987128245ec4d0866d092244fc53c8e1d2c1a2774404819530f220b40fe85930b2a1af40789636838b002406f807101de02ac3f68a0f092e126442e88512e0a1d2c0e2872d06961824b39971731162a8c3bd809f26cd0d2e3968641092e126433c96732e2e25044a2877d0ef6247c45786ef25f617242dc988b13be2a8c302850100d602840e382a714a507163f697050e9621740e28aba81df02ac42e8ab7085a287a055c06f04021a8c34e876f01562a6457580ef156e21945748439143d03be32084470cf222d44a0973126aa039c6b980ef13d60cc452d8261869257ea077c4650fe23874653812f1e06296c1f18a7281571a8c34e876f141e02ac130834b2e2e5864b39849709322a8c302873101dd0d2e34a86a30e85098650786410cf2250c48c87530a0a1cc413040ab8d461a743b7806f01561cc450786410cf2250c48c850504c314940698a2a81df5c5c850877b028e4d9a055ca0f0c8208040cd875310ca19e4b8b8941069a5d1c9aa80e7150e2a74009802508ae0ca419595fb28023aac19a877c80df283c51d8a4101560094009801b004201bc5178201146628ec50780ef04c25c5452542619482066caf540ef80de1a8c34e8a41141e28ec3a5876f0cda1fb442885cd092e1264b39971714721dec30286ef259a027c280406f9482283c51d8201146603bc51b806f0e960716b8b961880df587c525819b0ea6625c037913c81df290450780ab90ba292c0cd989c80e301c42528861085e2922038ca0f0402002406f8581038a0eec331886d0aa6216403880ab15462a9c55f8a7d099217cc0d0844f0fce52dc4a0917b1266185497a40ab8012037c2c080ab15aa2b2c54486410be619dc4a0917b228e28aa055c00901be16040558ac114fe1904b8640ab888e543c4a091f126aa02ac2e5933110c22a1a055d50f128245ec00980250042006c9ef94f880e321642c0877104c217d40ca80ab00e20d2c33d894101de5cc21a5cad5159652dc264894122f6247c4b580ef81ce0d2a038c19500e22b545658a5f0c8201e41f4929a80e306542fa84910eae1d542238b2d0cf6257cb6a96d31282250c4a289972e62475c48c92d12b4e03c4077854f0a9a183c0f287e30662295c52a899d0d16616c03893150942138a198c3e906621212055c1950bea06e4009869500362a8c55384c90c8252dc4a0894522f6247c968835112d6039c1a58a530156097c03c92b925361d7e15382a11e9509862c080130d2a1d7c5518aa713be17cc70e81ab296e5d244a2835108ca294c96891eb04c2383477a806b0dde4ae23afc8590b02004c34a801b0ebe27844f7950f088e2504b84835108ca039cafd89d70156097c19896750f3a3d3a3afce1d06a21194aaa45538b022a445478a8d0c8217cca5b8941128a47c496888af06a2216454f87570eaa505453c855313ba182492c8a008aa7111c2f989a10ee212440ca95a70fc6616c0358079260e293a1ddc58110b2154c436875f15822b2c5518641077619e23afd67310fe142c55345538b02154a0e2c581141e1d2c0e28553947659cc51c41c58b020714560874b10fe23cc285d50f07775c0c4a041c5941e21b43a596730b0207142cf83bb312a2a8c78a875f15950eeeb398a08838b1d2c2c08771038a0eec48f8941296e44f42f991e487771d2c2c08771277e47943af982d159507165518aaf277e4e8c89e40df8012283c010801b038a0eec089850b0aa6037c524885915da21b497e8aba81bf037c43f86432b9a250c48c95b490ff216456a40df8c8621fc06f95cd12862464ada8eff088e23ce4368aa681bf1a8c34a8a3b01be1d1c39980d11ef521fe0768a4910da10bc51b47e58c821414a848b3d107e25042dd86768e93253444e811e8de7227430fc0cd023d173651d872d14910efe3388870877700240e28a0f077e187c1dd886d10ca2bb45698ae90ea65c5cb4e43bb801217341df8a0f038a19c424b849907762a9c55d864126ee2abc50285ed019e19dc4a1894d12322274be98d63154618142c587090a0201ac08f86d181ce11ac2c3d7f7290d0eee00486710b16218400481c50c3e17341df8a0f0ce2124457689a515a6141432086791282250c4a691f1123223f4438877107762a1c3f3844523d22114b72880f10221d5c52e846b0e161a2c84885871c9608e2345c6f30d661abc28f461f8ce221642c545cd877e080454e855390c2142e338858a877f19c42c5886d141e07143218679128624641df95b5154d0efe50781c50c86216433c89410776250c48c91f12b6a0efa229c6050a010efe56a933515010eee338985f0c0a161a127c431140107160e289cb10da270421689ac838b19c43b8858a83371904aba406f928e25a4b0c4009941e125c30f800900de26bc0cd89cf26ee271431f85ed038a270412789cb0cee2504b83885113a1093e009802101b6390a0e2c61f033621944e7419b8c3e066c4e0819f886226b20cdc6430c3e01bc4d789b90ce2283c351869d10ba27440cd89b50cf225040cf886d0ede272c4d78013004a619411889ad031229ba0cfc455035647ac21a89b28337493c4cb88bd227626b2037c9b90c3e283c24d85991df2273c03789a90bea066c4e094ab1282250c8f89165033e26cc8fe98651389067e42e89d110165e744da957b10da) (q (ReplayFast.packedGroup 6 0xeee22b9516869703344e140dd8026006c053802101ba277c5538a05138224ac5514203929220fa100d215074616c20cfc39d073e16da0b1c1870b6d03c60b4931a81bf069cab740718cb6618a037c5e924210026004886f00de01c44f8842d146d01c6038816301e2037c55f4163907601c4004806f141e1a8c010869d003603c44358ab70ede1d4c0b18113138203b4b0a41638cd2058c70e857f0af629f45519773154d058e3a9988513be28142cf8013004a05a40c4984881e710dc55d40f190de0022038c0f1001219a40388e1d00de283c35180210d2a006cc40877101be03cc08989d110c603b4576816315aa1cfc39686831ff1058e4e889ef0026006c2ba8acb014e01d43418f3081e703cc2bd8ad481e727bc2bf98670ee2243a078c009033e283c223800900e260740c986691c3a0804078844727be28044e992d703be5a54334849b0b32195c72240f1917622fc49289992dc101c6004807110c62a1c21889fc81bf216c00440718012216c216800900e2218c51340719456110c0d09335132e22f403888290012283c351869d0d2a080c0769883135a146c435822b0e7e287c3b7875301e501c699a899911fa265c45e8993115e110c0d08009141e124400980250042006c4e9899b30ce0f7c96b950304064fec242861503ce17c407680f127b250f40e384c9051e058a004c009143610e40048071290a2aca038c0092cc101be004820109361664037807101be2a5c50d843115ca3be4430858a849f000c83c40df8d0601c4037886301be216cc4340df90c60804127883b01be218c300985f141e1a8c34e922b033e1dc43b7834b150e07144f6434b8686004c00d8b49069615d405387530686125c84d8f470776276c4f0844509c2609495d43bb80ea071453f434b93c62a040e2c3df252d067e431819f10d62ba20cfc86b0941037e431819f139d01c6038886f01bd03ce39690a081bf080454686832456277c4358ab7141e004c35180250d3a2814c338aaf031205a442d8abf0ede61aa038c009156600240388a1b10ba2b9c03789c9141e004c35180210d3a036c066886d15c61dbc19d8753091a3f52038c00910ba2b9c0378a0f01be01c43a9987a81bf2174351869d1f4501c64e480130042286c06d80cd1f3901be004820100de01c454b97e7156501c610082252e8a21bc546406f840201bc03888632e8a093a038c06f0402002406f406f941e0804004806f00e2089410e89e9143603cc54287e7088a0f7c0cc81c508622b620e2d25f245e22ac56291f10b024ccc57140f3844a00241009239152d01c624d859900e2089454b8acf14363be42188ae480e301c406fd745152d01c6431857b15a610c4506406f80de002442d966080df00241008ae7307e2a7a004c00901be01bc0388641038a0d2c1dd80f30b02216456585f3305248e44f78a89145644d45558958878b22bca1e40f380e20eec1a58a0f0c8214140fd81150ce20f143f68851244620843a594131d5659ccb8b865f0cf2167c4a08943123e2464a3692fb0a3e149426680b1006e03cc44a890509521acc3bd9873094310c450f43c587760d2cc14923913de2a2451583df03322aac4b043bb869607bc1e283bb0c82283c428885d15762adc50280d328850f160f78859077751a455f434b84022a7c1a5885d15190d2e428824f849e2a720e2ca0f0012037c03780710c8208041a583bb038a1d4c54c8581151e19d44a091f1078a5fe453c8445275e218454e43c58c8207143a98a990b022a3c33a894302060d443a5847b0a0a04543388663043a277450084a1078a29e4c2f84712bda21842fe81df1d42548454a44a1887611141958a7904e2617c52785fd115a2a520e2c6410a0a54240e28845088a29e4c2f86052ce62a3a1ddca0f04022a341dd87e510ca3a821ddc75310da2a621a5c00901be01bc0388a0f0c821414250834b0fce56fc3f384a11076190408a8753094a0f140f7974508d60eea252c4a1094a17cc26486410cc619dc4c68941128a184c48f93211142039cbe044a5b05227ac2c089e0878b1f9c33185f503320f7c33b898d253625044a2894d0c2649bc45788fd12660f14a1e848509921334b31802d051e232a1a5d2390695128691c81ef2e8a0d2c21d883b088a0eee3208671092e08741118679140a277c4a189450bea48448b288af26f2175c2f48a6b07762abc9bb8ee70faa294c2da815f25390eee2fa81690b524ef494e87b3154646ec529434b83de51a453e842d13f9071632085bb0b8e59c433b40ab81ce5f32038c2011522283c0388ad50fda2164428922310ba0714568407184022a440f78a0f00e22b442c08ac1015651a455340ab8be61324331950f128a19c4c14923913c62a040cc98770fce1114b40944080e308045488a0f0ea65f9c55398292472278c5408a0d0fce1114a4a406f81be00241008a0f00261a8c34e869500e201bc0558ad115220d2c3b78ad50ea60eec553834d094225049aa97471502039cafd874329c6097c4c144a18cf2191450643bb8ea6125cb83982d12822b34ae6937715a50d2e5078ad104022a443f6885d10a25c140e2caa715a603be3a5988a8157002406f807100de080450780ab01de07141a5885115390d2e39686410a0a19e4a2189431232147c01b885d151a622c3a5874f0ea20d2c0f08a008697) (ReplayFast.packedGroup 6 0x3af476c83b52a4a233439086bb06b5000646182830f1a39d4767814f1da211ec1bb837b00723af41da83eb11d223ac8c988b1114a0d7c0b88689000209b201cc8c30f1a1adc0178ea90bba173c15982b51c2207643608ed900722dd23c6c43906ee0ea43188633081e1e34460835d1d9620cc2d648c3805e3aa41bb83a90da6398435b48c19d9e3b442ed85dd1da60f3c1d983f31acd21fe0b48bb28d770fcc2458ed28d6f0d7476582ef1c690dde0178ea90b2e1674b3b859d0b3618c43198377081e0dd420684550d7638d41ae8ecb1da2120c73a838f03ee30321bfc5970b3a17742e7818f03b10dde2cd859d06ee0dfc35d8ed11c6a3b3c0178ea90bb617741be83d10d6e384402182b304b50dfe1bf86bb1c691e362458e888d83165c2ec85cf0a021afe29c93a68d770d74765802f1d52522c2d6c2f11db50dfe2cd859d06ee3b3c0178ea90b5a3844021825b05663af476883b506fa0dfc73a81f7181116b62cd859d06ee3b3c2d686b780d600bc75485dd0b9e3b4435b8e7503b207dc0dd8b6c8d6f165c2ce96768b5b0df4768435d8b5a38440178ea90c6618c42ee85cf06ba3d543698e750d6e097cac594d1001638d41cf81f71d9e103c76881d903762dac5b88293055610541f98ebd1db22dcc769845b2ae51ade2d68e11005e3aa41ae8f551cea00b414182b105763af47688ed900b21b6435b8ed709c221fc443919304da0ec41da918b1d9d1ade02c802f1d523d5473a802d0b2e461498084dd06f60e7c43f8a2f1d9d0d760178ea90bb6173c771835d0d0a1ad615d88068d0b00bc754804d0bb6173c12f86c9100d0d7676885ad1c2239d4016802f1d52165c2ee85cf037607641ae828305620aec75e8ed900b21b643588b591dae461426e947086bb16b470881bb005e3aa412186310c5e165c2ec85db12a63b5c2d18b9105260aac75e8ed90d920c24371830b2aca0d7476f856117aa2f443a98bcc8b5b00bc75485db0b9e38c475f84bf8da6201a1aec7950f1a4652183c6c30f261c4201ec6dd007900e62cb8038847713844d3402f9da200bc11d403d8b36166436193ee805f00bc2468e88805f00bc75e83071da611f43198631081a1774184821b1cb61764317830b0ac23b7c2ed95650b36167401e837904e20d7425f8c8f1972330415087531db21e7c65e44bf9b46113474480ed02962d421aecd8d195a5ca40768351167100f6769847d0bb6177476783cf07e60ecc6b0403989ba13849e18ed6806b176c2e78806805f0e3401c82870b2e00bc463888d007a1b0435d86bf0d6a3b5c76d8ee31db2131427d8e351c2200d402c84bf00fe01ec26e81bb0b5a39d201ec039007a0c3411d403d807a08ee1748eca807b0a1c017835d1dae00f472d823b1dbe0c3c01c437f80825d3a1aec37f06b912fe08b811d1cb60c34765437f919224f4143804b0b2e1adc29c8ed9097e1b648d6402f805e165c1bf40398b2e00e41bfc6c10d763b5c76d84c506bb0bd471a403986ba233446185db0bba09941e9837f005f5de4014802f0072384473a8a4f1d110d762ed85dd04ca0f4c1bf8ed307720a1c2cb835d1162230452b92f704da3b643429779007a00bc76b84fb1c21295e143859700020164bbc977b1c221b0476c84fb1dad0dfe1bd837f2dce3b3a1aeced30772176c2ee826507a60a1c31986310b3616741c6840d06f23b3c45483f30d120d7252ac03f0b32167405b9646949f165c2ce81cf031129365268eb705ca3aa2526c2f705be3b6a520c5970b3a5952519ce0f037639ca2e8c5cf0ba128be4708886945b28b451782f105b23f0a517c2ef145b28b417d82e51f7128b67e982e321d9283e8c397bd242927f63d1858e93df17bc93849ebae6225024f1c485239e210a1c2cb6307092786b5e858e93bb407c1c7838d0722408a200c4011cb9276e43889d7900220e24eac1570311272eaa28fce939307bc9f649c386765f3a4dcc4e1095122d622388b4936b00ec5a949b388de447a4d4c2232971269e0188fa4810700c404149a58c8a4cda4d1c43f258926862fb96ac81e317b4078499f8c9a56d23dec6bd0f79267632093e49337022cb58499984525fca4c6c5f12fd525ae3209166847f0e2c11f42e18d7a0b824acc0432e851f1e41187c6929315c40044519818a146225bc659096d1f6632e87d8926f19749b0492b8cb656a2491c6651245243e005938c815f17d405744bdabce12f2482c5f525591f1e3fa87c687ab1fec1ea48f3888e55b2465c27d07a522f601f93d291772e840b48c1c915b208c9d94895807e02ecabe487f83760202424d0c9052e429225cc65909711f8e3f1884922a60a9c1528f5890931f8c7ab90d90552437a3f1c7e310920a3c1488f6c90931f8c7b18297220d1f8e146829505263d9a3a8c7e30ea25d04146829521751f8e3f1929305320a8486d47e3a14a428c15390a68ea30a14145983a8e9f19bc31d85dd04291a7634898128d17091c0068021018245ba30ac25d04b61a4400682d48b9b3e147c483831f0516e65bb841d175d16c684f85b10eea1ddc84e45b1a0f21dcc83b45a98b6a197a2cac607013207522c9c1b32bdd154e92d85e92445153e22c8105290115363b697b889c711dc3b681112f722124a0144a58eda069c23b81112f72086c2f2932e8943182410f93a08923063c01381a912c5))) (q (ReplayFast.packedGroup 6 0x146628c8400967b461c100489fa6fe184444f49858ea6202c326872d0a0a2cf448b89852c09390e22698709c7717dc03c9898941f52cc50792672cfd38de12382492349383e7088e0e9c6b19bc1ba83712dce1ebcbf14e11ac52588a35bcc0d173234dc69e8d352d0634ea344c6b70d122dca707cd291a8210946064b8d9c1e0f941eb8b8c9c1f33941ed8b8e9c1b40a4886838b21fd368e2fa92ce9aff55dc1914d6384524eda1a2c291068a5492685c5d30baa1bb2671cf811e5a06ec7e54cc19036103a65ccfcf05c643a2656ccad05be0ba482f4cada07e0b6481e4c8d991a32b416c82f1216532b685e82e52155323617482f72b1130b66168fcb05e23f72616c2fb05de44221b4c369234527be710863a8c8f191c4f74bd597aa439417490ac97ab0b7c16c90b497a315cc0044bcd8ec200242434baf8022008c0c495aa9723198cb0142798ff64a941d4825304f206240d783d096c7513c17782d91f8d2d665ac8e3b05c63b325acc2d905de38da5a9c28100c24e925a4c0bb2a852bae001908a95d304348b74065aff20194081964895c3093419a90b4959b17fc5664adb893e148a56cd1932a512b56001906a95a710246704ad1807e22f4bc44acf88be269a566c65b260254c4c2c4ac9aa624852561c27115852b160ad81f495870afc56181392f012b0e15f8323027222f2560c00f02b646d2555c7f107a52a7e37486df0ea12a6600e800f01b50bb61768fcc952f073c020818695231b4c9fa4a8f856a4922544c04304b50bb67f082ed1f511fde3b487f72e092a0e541951d20a92a0e5419089050e4122541c28b052a410a540d40d227129fe02388a494f31dcc7cc4a73a02640543b9901094df1dcc8484a5f94de0df452f838d07224104bde908494df41fc932838707124034bde908e94bf41fc1c7900a94bb25943be439594ba410c1ca900c94bb0e341c79002872f29741cb839120852976847838d209d296e861906507ea418252cc2290122074a52bc36304f60f2a527c36b0f6128be32c97e085370a6c14f82a521750a6e883829b219127260ca92432672457c4a281172835269e10f81a72ea64bca4b9c973191a10945ef4973934e10e44b98bf503d221749198c06934f2fcc2128ce292e724ec5fa841917ed24ee212843119dd23c632c93d691df13042da4893819a4af243bc877112523ae05091d8919f094c4aa48c7918e4ea23a4c749227923260ec88c783a6069c11a48c392865ce20fec899113645ec4a391b903f923069b4929f0ef522960c589d5074d220e89991c68d7306cc23893ba894f11bc4e440378d7200dc25346eb80f61baca9448818d1e561a43ec7c10f611f7640591e28f770f94c23478d8d920aec38847138fba487a363c9dd2bb60e1235bc16f02ce2eea27dc00d267d0dde1bb843909f50dde27d837710421b1c42e86b68d8f13ec41086c18846302a35dc41f17c51ade20f8c328d1305ac625468584e22fc227dc4fb102a0ddc42e8c508b5b1b1c362921489f70ddc27d88151042107442e8d9489f7205460d88151042108469844c5801e02a21bbc81510420ddcb11882106ee58a20ead27303a90dde21583768927069c110821486ef208440a962086bf06cc081821a86bb1674bd341ff83fe4cc21adc46b277509b61c8838f129d083610681350469090673f8f230b463c620a7c2470b36166438e86cf0d59021638b80398d9620cc3a0402f92761eea000c0850072108c0178ea906ee00041d18ee30d6e165c1ad84c51dae1af4249839d1d9e1e94120837b0486166c2cc85db0b9e201c65187bb056a00f438989731d7a3b7c36d8938810b00bc754837700020e8c3424039807200bc754837700020e8c771839d1d9e1e9476886310c66103c1bd835d1d96090c2ed85dd0c42021475f82b525f2384475e83b52342359c43e8839119e00f4b318ede810b0a0c1ae8ecb005e3aa41bb80011da2120c1d18ee3073a3b3c3d286b700920dec2cb859d1db21ac43dd888311e2470a01cc02f1d520ddc00083a30bb6173c403802f1d520ddc00083a31dc61adc2cb882b1db6131476b86bd09261b3cac28829073a3b3c3d282411da20dec12182b5007a1e4475e8edf0e82468436d8713010900061ae8ecb0d6e0bc476d8001105214fc3cb874480030d7476585ad0d6e00bc754958500020ddc1ae8ecb0bb61774768848300720e7c767814f05663af41e883b5106635d20a7ce75007200041ae8ecb1da2120c2ee85cf1c2207640dd8833178100e61ae8ecb1da2120c35b8597098a3b5c0178ea92b0a000473a85dd0b9e3b8c0a785a30d7a2eec1af81d8800339d40178ea90d6e0ddc2cb85dd0b9e00041cf8ee30072053c1368ed70b461af41ad958506be07644328bd286bf0a0c35b837706f600bc754824314aa3afc1598e5b1db23af4a9295470f7d0d6e1ae85ad1d9509b635b835d1d96165c26285ac829f3b442cb85db0b9e06ec708814f1dae13ec403414f9dc60d7476585ad0d6e06ec7088e89027206e41bb837b0a7e4d2c26e89b480733b8c768847b0d6e00bc75485db0b9e20ac76d9585007206ec70882bd100d00e635b802f1d5220ac76d8597098a3b5c2d1843900765614141837706f605dc44088ef07dd000673a8ecf118600041418ed10d6e0ddc1bd802f1d52090c0dd8e111d12295415982bd1cb6) (q (ReplayFast.packedGroup 6 0x9e60b08c6304f20d8470c842910ba36a2214c42908b62a545498431134e32ba218cda50c8a10a4bad89c50cf2253444e894525a225048f8891f22f65aac6cf850d1b4a116c0d587f10ac60f4c6cc82710be633c41a086f100ee219409184e71b4e039c4059384885338646b28a951526191442e8da90cf225049aa8acf195d0d8613c836110c210c21b0c86d1b1d03ee06b851103e603ecb6e427982c209e41b0867108521ce4915982908d65fdc4e280e72fda19146ea8679129a22744e14c9986765f0a39cc42d1975187e39a8738885321842168671155a2abc65d8dd703de069c915982908d65fdc4e280e72b9a253444e84291a7655441ad817f275201ac30f4baf8e062d721b0c27902c20d842168bae897f1b2425f4baf88ca06ac8f584331a750d8613c842d18c635bc6e083610c8a1f9ca0a94090be636d443085631baa1d4c6e44429885210dc6eb427982c209e463142af8ac2002213cc27908aa06ac78491eb16520db4bcf82af19322194a3042af835611548f5885d055e355c4329466855f21b411489c5035611543f883d304ca47ac3228ca710ca2ebc33c8941128a25348bd891f23e24b4444e96ab055e202c21b8cdb1a9a0d0428685631a8a2ec62f980772e350abe3228679128a23546aa8df11a22158c1a08de700ee1bc4157838d05592ebe6fc84371aa52796286876d27125c1213cc85d10ca3a844328f0904f21eee21c8ccc84f321b443282790872360a13cc6450fce50544b394090be637e43a98de70ac637c20bacccd086e32620b0cc6302c205d461d87bb189609e44e4c42f18f109e63dd8a13142e39d440d865d06c61f3c8ac8937074e1cf413c47bb96f617d442e8c7b10ca31e43dd922701ce52ac4a0951918da4e444368c768f7719c44328c79176210d460a417582ea27943dd8d8f18c605844e484318862369a4e4c671139232bc5d78d2d15262a543e781b30fe211c4af683d30c7209f449b4baf8852363a4e4cd8f2fd239c23ddc9e502c219c494c816102ea27943dd87f10ce208cc5d789c91caa395c438882108d24bacab2847e9caf490c4a389691bae37646ea961f0e965844b6b8cfe9cab58f46ec84311bf527264e48dc18872375a5d7c9e502c205d43dd8baf085210c46aa4bafacb6375a4e4d7e9086233323ddc67118c64a6432e87bb06c65fbc3e78baf22b24ac41d3873d087609e49578a3d22951eee338823310a2062c4e48dd90f76355a4e4c9c92fd21eec64c49c9a486251445785f51a7632ec6e0816707ce065499c915f1392070c67f80e701924cac4e24dc19a7650d465d49e590ca27944f3c4391b4d2796432817502c2279ca118dc110ba27926e0d1dd244e088ca8c89c501ce5d9c6e085f52956250443684371aa64e446a64dc18bea19146aa8d1102ce0f9c72a49e782c2318c4f3867117631154bdd83630796101c4e382d104fa08c4a0f85690012482a4f3c8650866398a4f2ce571bf505d6742816102ea268621c8bd282eb2ec422a89e713ca478472d416198c605844d08dc11d2e05d46d38c3b0862363a767c7ed109d05d60ba8c291ade10c46c141758bea19c40ba81ef1d9a31e462594ab1282251c8f88969266a31ec23792110bd22164911987f18ed3b3621c8a109d3b035c9604a158bd2175c3858806942310b46eb4175833217d41bd8e9d1422285463c8c4b17d652ac1ef84432da6250495681c7247e45ec01681e503ce59ac0ba805726093a76921894122f610e466691471bad3a5e74b8da7087230ea74bce971b0610e46144e979b8217d474b8c7929563aa45f58e9d08b225048f887e7101620fc3a5886d18ee55ec636850d1d97044475ec5610bce4d3a754c4091d3b217463d4e979b823a5c74e885d1d4310e46fd4e9d9d3a21b421c834703de51a44e284592cbe490c4a6889d128247c456f8df9019a0cec4e1812501ce01ac03a914d1bce1c3c2b197af1be22024abd4e9da486251445781ef28d2271482884391a213a5e6e08e73887239ca749c723194539ce66692af10ba50ea6e0cbd308722dea2a7c2230a9d26860b08c631b8239cc60a8c79187626842158c4a934330a40cc83db0bea52ac4a091f110ba31ec3f38409101620fc5f581ef28d227144d08c590ac621b4636875318ed39ce6e081611ce6360c21b8d209ce7490c4a288af20c6398e21c8d549b8305845bd8bd3086e2e720b0cc6310ca39cc7448161189630a46e0885118f537064308c77067211141ef85f51b8105867448161085a35ba0b0c1611c3310b46c74161885a0dec430816106c321446ec41618332490c4a688fd128a22bc4a091f124de17d43f384091c320f7ca1e844523d252540e3973d02c20f04242880f051e0d84a944e198fce206c8f8891f0cba19c46ea8cbb03de11ac90885dd1df249f42818dc91cc638640738db50af2161a744cb7b1d0b10b45dd4e7390ca39cc73acc15084e312a739c8651ce639d46b784291a4139d69218945115e418c2168d3a9ce72dec5dd8429173939c64288da89cc71d4c1284e5d896251fa72dc4331739395e21b8d569cab01cc9674ded929a22744494dc1967a121430693d498c7370463188651bd939469c8875312ca322a631c43918c537066e0842d18c5392eb76979e967b47a41ef92d48a434c7c9ce8520941f2cf45074d0d8e623432722c28b1ead) (ReplayFast.packedGroup 6 0x74c9e08ed49e77002433598389e6717f43e8970a9e632f348ef4f1f8302076278ac18109713c0e239960d2f76354a77acf1f1dcf354cb824ee384924aca59ec445167915363f6854c9dbf47dcb724edb8bfa1f549434ed98bd246ea76bc07307d2071a1e7cdf1001217f43f881a708ce0f3c1b683d30b2e19bc2f5922703de37c435c8ec3233602649d84ed383de11ac7694ed5a9fe201a769d7a927753b462cb84b70cb245ccbcb4ec382f606040864ea98fde48d48b993409bf73aa4a3644b5896a16d22d6c7d525ce16b48b6407180e237ea74bc65b0f9a52826fdc7d503de165c337881b1bf6196c74b4eb9843a60826fdc81b03de566c337865b03de165c9229377009e1f342fe8dfb22b24f8c8c69659246a1ab437d88069d534e8c33c497da60225f24bfc49d12fd3a86122824706453a5e9bb854122b13a1625687109ceb0024a474df79bee0e9a739c1ab247539c611a96329ccb10ec8f54ca5888a111c6524e63979a126ca1280089cb718cc10d4af38fe22bca72bc7e728111b96372871e9cab069c725c471079e0f4c1b2827b300938660d4808703b537ee40d87eb06d621f26fcc2d11945329e3f88ca694bb1d4cc128a5c9bef4a9c1d24df5a46a201a6f8c1112f9522ee0b788ba921b243495c4de788e257b26d4c4651b4f06ac3f891eb1c9536960f7846b2421367e11092dc8f931f2478f4d8582fe36126ccc1ef08de2084182840c9b0711dc6c0947700122ba26c0c4770a9a04442f482189acb488c23785e9269d355e0d88e648a7b14b429e863a9aa71db4004920c9aa3057c0fb95a5275135363f689b29a4325cc68947b982de1ee2688c7ed0fa61f14906884f065609d440e4caf8de21dfa50bc2532df1284e6fe84251b55247607e8068873311bc2c34175ad3a2474b044161873205d450b8a1302c22b3c5f5416190ca21b40b049e784521eee22a848e82c305d463c8c7713ce217463d8caf138a0584614844f0f7505860b08c6302ea217463d880b07321824396864d03561fc4c18822d18ea19e4ba48943128e2ffc4c38969068220b43c08cdb8f664c9a657c17518f2279c42e8c7b101631dc1cc816118c61934114886f18ea066c63698311852113c3f395070ade31624f3c1750feb353463c47bb88ae27140ba8c7902c2318c63b872d0e8a03840688fe082eb21b40ba45bd8fea0f3a0bac8650b7a0e644f38f0902c2318cb9c894122f61eec0ba885d195e359421b8d2126aa355a657c9e7073206ac0b08c630b7a32bc4e29739019e3c243dd81752eb2057c4a6889d0c125d240ec806b024a336c21b8df90682344266dcd530682336a3ddc9e707323c243dd85bd1aa221740b08c632e7225048bd84391acb37ec89d8d829aa3279c1cc8ccb835611548f54caf93ce0eec1cc45bd90ca16f44378df48b7b279c1cc885d0b7a21bc7848caf199516f61cc89e7035611548f5982f045a16f2583c1a903b510468b984110d59230e45988c294b305fc52c49a79c3a269a4cec7330e6237e21ccc86f10ca21b44ce8c7916f631d42fa816118c619046a88c770e5a52dc4a18945130e22bc58381ef08b20e64614885d18f6202c0cd882d18da1ecca348111138a4d3c79d85e90b1e46ec5ff43999aa22c1c0f7866f133a31d40b08c6316f617d463b94b71286261c63c872d0cbe19048ee94230446062c60a885d0fe231ec405882d2dd21ecc1cc8e7913ba40ccbb284bf231d2c1e4ce8c7516f62fac5838ea918512c1e4ce8beb18ea05846318b7b0bea31dca5b8c790e5a284c50b8d5110ba31ec4059719160e30520c8c3e703212ec6067975495bb56b42c549a1934220fa4cec865133926860698731279926764d08bb11aa22b746b284391b0621b46fc81ef02c2318ca3489c5019e267468883470e8a0384398833b1fa535964d08bb115ba39ca56fc6350c6e102a56ecd5108722b7c56e8b07086635526a8c9e71aa2219463c4d5193ce35362118c3a93cf219421089e69a8b034cb034cf182225152666c167249505864378160995f36044b38df68b7b16f46a841618a36058463a8865176310e46fa4a9588b62ca2549c45b1d8516f621b8df482c305841b08415189621942118c788b773a1c4a0867b0b7a16ec94544318c8a19e2214c09f1d710d86210816084f30d34bf241618ce2318c0b08279187610a46148431189611940d597490fe247ac5ff83d3079e30541f1836d2f3e0d8463b833f152608d4bfb951906120c84636961f22161d4c63d4a9386c231dc0d5846523d61fc41e7836d2f3e0f4c13d8c4b182a5d245ff83e30c12284c50b80fb24e6540c0ec804d02962b821b0c1ab08ca47ac60a8361189510c60b0827918c630ec7848beb086227142148c2903565d24436885d17fe31dc4328c7b068231e440595cd128225144a6917b123e47c4968889d2d5631b4286856317623162218c429306630a2214c42917d63c240f781a708d6312c10d80e7022231b42188c770e72455463d47398fce1114c1293330ea625044ca97270cf510c642c8c7b10c231e499a91f32b9910a62188c4b08861ce44e28eff18da10a49aa971118f51ce62188c4b0afa31dc39c8c7b08da1fb49e8856910a21d2c636988b18f11ce69aa89412a1e15e462c443190ba31ec22783bb138a3bfc9aa8c6d08532504a87856318b10d86215886118f1)))) (q (q (ReplayFast.packedGroup 6 0x111c45a52f7a58e4bda94dca150f661f5494d492f925e4b22979cbef02d22e2243fc87f188140a6721863a9ec7069c81492f29567286c2168ab2985735c42168c2a875701e47b14045834e1f540c1983527520eac02293baa60b60a45458a8d1dc10be617982f8a5f306ac0bc83652e9939b6476888a916b23dc45a917b23e2183c3068e6c9bcb37942168c86a5ef4fe46b352e7a7ee2fba5adc11116b53b6e3f895271e763b6a971c11116094b766c28ed2a5ab60a45a852cf8e5a30da962c43919614b0e81591150b46446a960c7ed2e0a4aec3a5876d0fa648bc403971728094af62f6954ca5771fb477387c51de94ae62d19074a56718148b6928b88e65eec381972b2515493603c86f12499263e31385d7131d4a9e89e94f316810eae124824307554a7e11c8ae8a53703c46e052938faa17f48b6528b9e064a1e3e2935ca4e709d4adc52718ba2201a933c6ef1e2125fe2fe92e3145d13a6274897f038549962399264a0af0a9c1469056896b17ec25a52658ff209c4b4b930ea4c305a47c3525f822e397a92dc1ab02fe02640ec52599a0a0f846ba524fa49e2db41eb8b6e82e300b40b85253aece2fc2928c7b30c8d493e1ef83e5181142860dc8073214148fe405881318811a262cf842d02d21a2291dc7f103560f42917cc73085a373a65fcde1085a320a64fccbf085a2fba479cc9f11e548b63788b6aa41b06cc9b15091a122313a0f4cde51b8e36546f08dd71b9e07a465f41758a0a1d4c0ba42f985f242da8fbc76b293147ce8e68d9299d317c40b481c299770f8caca4cb583424fa2552c6532199282e552842d14152fae65d842d17d52f9e59c842d15fd2d0e589842d15ed2cc665a842d17cd2c0e5a1842d16051c4e301865303061c4c67441e983d22cc26b6cd3907b635b2488c6f1122238ea490c33b019a40244908f908aab155489d4f71991e54e46774ca1897e4fd2479c8f32a6635da479c8f319412e1e5e18bab089a2e1a574d47715d107760ee938299433dc46504af9885a0cfc1a18af8a3cb5d9c60151e395f647f44e251e181ce5d828efc7531915475e37795e09e7f3cf483a84e120ed05ce79f81732111473e0018f44a39314fcbc651c38d9e1d1a46ec17d11b946e61048232937300c44dc4ab188a6161250ccab1143146d6ad5920a956310b455851ad835a5dc28d2c015285d468605b936a803f007c8a580e0a32b1b2415a825f0016013496f9572a31f002c00a80daa2cf17a4b525153817650aa4c4cb0b085a2d3202fc05f1311451e5a780771b75447e02c90bca22717f43029184a21b18949ba46898d122e62885c1a7043504ce099980a9a07340c2168c029bb7376c2168c7c8a8708e410b45318a62150a883c235303543b62c695bd0b1d1a9e3649198855f1a9c24d8d53055d0dcea778372a1bf04fcc0d499d933a318a507c5f9141d436e33797f4a1b34c4410d50c9808656324b9c9731809430e02480510a9142febd28ab6a17b00ac03f42af89320aba859c4dd098142ae1239173218905c60dd8170927f53cca5b47878f0e4e3a3acd663127e1d62853c6cf1c6142960a4858ea1471b349c050a195f22dac03a8bf8a13f17c4ad8509b9b86374c24f8db6a1235a2c6294c31a12230c46218445183d42466198c5308963082847cc6b093e3182842d1c90c7541fe83f8c670e66320a83fc72f0e6231a2135c6af04d541ae06680d316ad41967be8f970b463e7a831ccb1259232a2801c6930d421d02721c725104d1a2e34585268ca3000c850464f885a193c3288dc6972314143a986649663204c5c889911c85248654c9654922b01d42fb92d1115e400a332c665122a24844c88b310aa133a667485f90ca6575a830d15910724314646505b830e594cae9504f807e4d2406d50419512096c02681d2919712fc12e47fb8ff6232a5e4d04117b21ccc5e450418e5e1cc45e5503da07a1cbc3988dc6a07b37843998dc4968b10b406680d3168940de4c194532cb2237a814d7510431408ea5194a1035e2ca280fd2451a753d3e78a8f4ea02b113cb6850118ea651b2470c8e103b540368068b1b00f22d0a806c07500e633e2805d7291b1940160af81692d9e0582801d34d2495227e2fb87e70ea6132444f4ffd88be516c08894a6934f1174bdd866f134d1f260d681eb24211ca63e487f70cba452c8ac95ff0e52586a7fac17906ca4c621adc1ef06b53fbe2128d869fd705fcaef4fe181c21964a624fc7a442461a5d2cba5093e2e9a7e1c44526653ee626998048eb31b6c3ac4fa58fa65412394c8250e513846b138e109cc704a49e949b98d6626e208dc3810235293e18c93ac931b126473140378a3a00da45ec823149d21f63f5887c824f049c45e435f88e20d7a042c7850109192e325898c989705846254f158bfe3c527d1d75d2f5d3e269da83729f0b19acb6c4f75acbe4d5a798d75d2df123862f1925082370a4c47041199eea444c08d8118979b2f34b518f30890f45cc24396309f070ddcb174f7ba6223b4a4c7c1031d42263a7acc185097107760ee8e429eaf05ecaa041c187ca07022afc55f0bd507560d3821d23f20752731c6950d4e398a52bc49909360aba477d6cf11dd104623297bb115a1194ac78a5704fa469c2084f4fa34e3b42482c3e5120910461b1958f08ca09142084ed58c121f540c1982b306a) (q (ReplayFast.packedGroup 6 0x247c32286610ea65d84228957b09fa186c3098933099a07e494783b30056032c43c8886972f10b40af8169203d2d962168d3f26f235ca529c42d1a864de46bb45c984f248e44bf842d14a610742e4976719dd172691c842d083a059c9218941123e19141f3951b1b46172403c8d890ade15e46c6900b25f6362a529c28b2472276621684211a51268620e84371b2925fe13c842d051610cc5cc4961886e2f0246ccd5f084a34ca373cd1d083a10dc6b344bb8fce27645cb84d30896204c3738160896b2e6c20e8bac896310b4a8f43c3885a36242128dba85fb4ef46c5428b85fa07bc145842d096219c4bce898d08d636945c987c90bae064c0d8886111b217d4921929b128a22bc4d087d5078625fc4b081c702be16d490f89530c4a3dd425a804b097640343a3835186a2260a1e1cda50bae11acb2f898d07852686216897f286237024bfc42d0872496246cc28b09622184216843917810f0e7ac857d253d0bf6145886107850a2e258867105160bf42358da52cbe175c2f488d9094e0dac7d28ee691b30bf41458671096236942f485e70bae11acb2f87c903de2e4cb08842d11b2126c009800914fa277c55f8ab7021a15843f392430b0e15a43a5894112862a9c8f889191341236624a87cf10e10bf617e84b110a20b2a1e1c4b105950bf6258828b05962eac92185f50f9e5d9c216866f0cc225044a189451232459496888af08422a345458d611b2e06643f382fd1b1e165c32d92450bfa06140be810d0a5e4a0407283c28a5f1f3c40b881929de328c12a8df487874ddc24e842d0e560f0c6c580d30a450f0e2fe865b2cb24ddc2cb8a8b151a5c9429787370a8a36248b1923512fe131c86d42fd885a05a432584df03861274b6d8d88859710b421c8b64851736646f484b1103607bc235840d0596102c1ac86711b4a17a42ee81930bae566c902885100e21f3c14581ef08d62e4c21682fd078635cca7b8dd485fb490c4a288af128645944a085f50cc210b46728a531a0e33fc3f384df05fa33e21e1d243128e25a44a288af0bea07bc2358b93085a0cd41e1929d20a20f840b481c706c227146ec80790e6251346da856f1b910f0e9218945115e4b442168a7d1ade03c49268d6b05fb2ebc403428b885a2efc5c78ba317862eec19a87e7227a25044a1894724de23644b48bb9176e1cc4069967b05fa0a8414583c29773206c32e915924fa1caca268bb89bd3366421684b11bd22eac2108d6119de06641f09431256e363a6f4cd99096219c46f38bab084210b45458a8d03da077c31384712fde06cc32287cf0fe2392c3fd92410016452c76d92431b16363c4a180d302d24e2a5d5c4b1085a10845d54d99896210b421c8d051bc20cd455c8671084236546d285d70ce24b044384b6588423652563cd992e0916f61b385bc931f361c1f08d1a8b8744dca6b94d4896321b425844d38446117ca32898f28d112c642e886516ca12c49218945115e134c7658d7320a20664995894322ca17d475490052142070c925806b158e170c0b0864b093a476421c8de8958f125c8ec8ac6a143057c0b481610bfa170c24b85b4a00b10e468b4ecbaf3a3aa621084391b5d2d96269886504f210e45b244d390ca134a6fdc33b13861df4073872b2482086a688c11521412faeb0f9264879f5cb41e74bcf885a59925e6c42d249d2f2e75f9194941f194c5074bc7825a468213bc1b504ed2d6e0b08bea96af0acc8644acd8b662b32591c54521452636355898c90fb205c43e44918922061a560cea11799285e2ed8ea8919f3a846884897aa4e392a032c45f00c91d3600e8ac08c3b19046fd45ad8bfa16b22e5c537274d134e22f84d303de2e4cb2f9423142e12c4921894712d2253444e932b0676270c0739481269e175c2f481b1100e1234377877f0e96295c19584952ae5170e2fe845f03de2e4cb2f84950bd248d49a797d52b45125645e8ca3100d065e21c84211b6103de921894d113a2514457894123e217d43228661068201cc54094d5024a02c40fb81c3032e170c2e5861d107e1d343a980f7092a225a269ca170962490c4a6889d08be19149958b230872108454e833b019a270c54d8d67024a039c9f2806b00ea33d46cd834723761c3c2f482c909a6233a591d243129a2274bb3843908420cec06695b719e9285e13c8a1708722d9a086c1110012043250bc4b108be09e450b81ef1726597ca119243128210e459a8b5b269e175c2f489cf2656201c45e86ef19462d5c5914b93904a4faa5abd243128e25a494e967b200a2d5a5adc0e72ec22d6a50bc43908422cfa258c865096210e45ec44b190ca12c24f6d4530a4e260a258c27909624cc247ac74b1d9512c699784b108722f72258c431129a22744a18919128247c422f965f03de508c3229333091a10e44f68ba9067603344e1812501ce01ac47a934f0bce06c45e78617101258247ba840d08162f2c168836b142e2e4c4498bc7096251fc5d7c6fb175d2f3e3f3957b107e2f3c3a585610a061434b048bcaa667117ca4080e713854cc6210843917654cbe21c8af484f3117c13c532781ce4c9a995c7b30faa03c40b053278c8a03347d7531f8bda17d45bd525b8c0e496a7dcc1a72c3a05e40bf810d1f714c760019092a63716cc6ea52b7a56e4a72983c3492921137e2c881690c9624cc26f81c2916b) (ReplayFast.packedGroup 6 0x44f44a6889d128622cc4a091f109fa01b43048421024610b4545883b008a2a340d388611b2604442b184d31b1635843f3849102be49fc0ef861b26fa086a248c06d034e1084091842d03b2587403584b519dd02a617e8421024610b4545883b008a154c2108123085a362489e894312322a34545806d10c21f3c6c985c90152362c067849f0e62148a054c421024610b4546806d151621846c987cf1b1244f44a38969129a227408a8609034e19bc32e80a902be435c4498cef0a5e20e4395833b019a567cb4d40a98cba1f3c30480a90752124429787ad0fde4d7a2e4c609034e11c4bb387f122da1fec725871102fe16e625f83ae89fb1084091842d1b1a13f42a9c4331a5113f632282fd0cf2251c4b4894d113a25042108123085a2a2c41d804500da069c43087cf1b265ca4c12843b1bf50bf62108123085a2a2c41d806d1672068c10e81a723f22a2c54689628347068c091842d05fa10cc59342fd85fa60a403642fd80da068c21081230c8a10b45f38d8f1a524f2c0b78d6109fa15bc2b482fd1b1113f63f385ed1b1a13f46c485791b1652dc4a080df0b0247c421d900b108913f69de86751b1625042be891f23e211446c941a3808a20a4210812300da1914216930516725adc430979d169a2cbc3f381a30bda19c4c20875301ce13f421d85868a1310b46e48361264236d2022c0450246141e216843908663502251c437169d068e6f88b46808b01140b6806d034e141c091806d034e1914216819d2aa25f2c4c6835b01ce05fc9d4806b01324af433b86f31299067609182ca808b10b4036812308424c140d386450ce219844e08b4f16a226fc4dd8b39101655440f7979d165e1f9c2a993af107e10ec2c380e7022204340228b47005205fc4e28757275216442f6913d00d602640218941128a2c0c1d283af123e24d49bd926d06b21ecc28484a3033a1e9c0d14553834e50444e28507830660d425d84f7275113b621b8de082db048c1df416582ca05b2271c66f1c3a134e92d8ff5034e11c472a810d300a1794046968e8977060c3ea983530564c5a25ac34129a912469d48609075e201c15e80a88863165c3e6937709da201a054c60927520ebc1d480430152005c1bc859b0fd6593a1aac6750de2599a190c6451bda19d20a8c45f15d1048e22f806d0942054410f81a70432039c0358431129a2274bee81228517002c00b849082a3219403691d509420104784821f0516054422f945f28ee043419089b082a30a2c03691d509420104784821f2f660544086945e864310744db428bae9601b20a8c9b7084a273207bc7ef25d901b6219806d10b20542036c28b01ee19c40368239085a12d468f815106aa11bc1cc8553064212ec5338a6b1b02483cbd544bb885a2e640cc818b1a761a24a188a63201d0d5607b8354896b19c403680f7047247741aa41ad90a2383a0a8c28b01ee10b4338806d04722e6492189411a86054425a81ad1a7e218425d41ada90e039c08897611a71054607b842d05162e64921894100da19c411c91dd02a234fc0c8c8611c1d0546bb7945523c234e207bc85d10ca10cc21c80f702a201b41458b2b10da490c4a288af1abe0644692905119be0d1c22f894d113a3574066833b13860494bdf80e700d6351c9a7870f28fe4c041644191a4862504913951901ce353cbb0886d1ab903de0a8806d051610e40d6886d2486251445785f501ee059c20e93790322359cbb38cf481ef35746af86450bea34c44978d251026078c0fd976701ee337a266c07306822a021dbd1d91a9106b659f841d1655068e3aa931503461334450415190ca10cc14580cb88722e7a036c15100da06b4065842d12fe17d49218945115e4de442885c882a348e4065806d035a10b442889a080db032c0d6842d0516134c0f7806d09c634e2036c28b035a10b406584d310b234fc3f692230e9621446a08b992486251c4b4806d1a6e4c24377872d08de250c48c86450c3a59cc28280e71a6a147ca40934f093a051ca3f406d851606b421685b91a3e032c3f684d324461d2c4288d4103de0ddc337806d0ad234e2036c42d1732490c4a0891f00da34ec2cb86590c76140c77d85791a6901b62168b990332490c4a288af128645944a0891f129a17d45328a690cc21a2407894310c961edc3da929d03861ecc0188cd9237634d426f8efb00da1fa41db86190a0e14240a893148b7348e4269c1ad06ab0a2c4ec41ad90ba032e0d68861019506b61aa81ad085a134c2dc85f52486251445793790b9310dc6ba45b9835a10b44b084d3851606b421684bb8872350225ac42d1732350c68f8b371a510d560d981ad0ce236940658861035a10b44d081ad0516383a0d6c28b0196088c0d683552e8a490c4a288af0bea4de4c3088670dcd0d5614580cb035a61849218945115e250c8b289410bea088c2b9800906aa219c33094652e8a134c46c81930dce05842c087e7166e137c69541ad8516032c111857300120d540d6974509a605842c0857d02de12d49de85b8835b032c1aa8223051619145d098612e8a12ec5ca40cb92fe17d413c828b2486251445785c914a62d94219828b0ce210b468f8b371a5236942eb81ad087235042168d1f14ca29a43388b9728de032c6b685690ade3a5c35b40cb8bea490c4a288af0332070ca37929d0fce250c459894123e2))) (q (ReplayFast.packedGroup 6 0x3fac04b88012d4d05b64368439084207fc0b085ed02da4bdc42e8db082db032c210843903fe06ac0368daf02c217b43228677129a2274066833b1aa2457a065c4df054a01b40b085ed227a0edc0658161227a17b403683b70ce2011408a8231138e10e442e816c89bf05842f6806d054a44f499883b7928a22bc4a188b3128245ec0f08169032a4cf4bd697d8854b07fc02282a508723272152c86d0ce2011403681150462271c338804500da045411881610c8a10e45c492f319a632a449093e5068e32520ffc04508424b120d1c65d26bd01b6432843300da07fc21c8b2a80db21b4036416d97ba4fe45d4406d8866219403683bb02da21740b084df227a2514457894322ca25040ff85ed0c8a198415288bb1742349c4a785a7255e0654a3d83e10f6612740e183bd19c201ac0d183b6854b17b49fc84391a4905b6432806d10ba058426f81ff02da0a9421c8d5e854b1154bdd913d128e25a44a288af25a225048bd85ed09fa253c3d988ad0872357453a8b9f032a51ec99e81c301ce01ac1528cdf2bf237e4a1642a5a49a0a941558d470efe15bc3a98d4e89fb05a406544df90ca07fc022843908663272157c695055d134e11889c685fb05fc94a81d282df043c0b741ff90da07fc036885d02c217b432284d3227a0bf421c84df10ca2d9a26fd3f910ca2cd217ec94322ca0bf422644d3808a10e44328b1683ff07fc036816108720eec32285ed227a250c8b282fd10ba113443284df09a635ca26fd13d128245ecb2293df128a22bc4a191650bda1914330941517ba4cac3259431093a263c1de88eb09be37aa269c5ed2c8a44f44a38969128a22bc4a19165116607845d481692fb2192c0e1943701a60bec3c08d7b09c215e46bc444d88ae4bac903827d062e507c18a82d114ae482a0ffc06d077607fa17ec249048637da0ffc06d03fe21740b085ed008a1914330843910ca33549798b89195219dc3f3932b03324a744a08943128a32548b288af0c96137c24e88eb198507fe022845523de21940ff8439171107fe995941e80db21b442e806c8347065426f419d887234c20b6c22903565e7c8fd8157152902ae022841d084a3272036c16100da02ac0b68865033905b6432804502da32cc0f0975b1ad25f1ca3e416d8bda05b40f0913d27f225048f8917b04522a4c6b397c703fd05b602292c48157219403680ab02da10945b3416d82c208a40b6913d128245ec9cd8a931fdd05b6022842519a902ae0368045258e02ac2128b16815708a4055894123e24b1c0228a93084a418a055c1610bda191433b406d90ca05840b6806d084244f44a1916508722ecc32585690ade583a036c0ab00d905b60b6819d88722cfa0b6c045084a2bd458b8b67089a4aba055c42102c2011489e894712d2250c4598439196236bc43f8db10ea6548ca1b80a985f61df2036c42108723682022c0a9024610b40368859157a2184022406d833a02ac08a81230ce212d40d1806d0152048c216816d0b660bf20d1c19d015604540918671034612d66a6839889231f4c1d741a38152048c2168dd903460bf62198d428347048c054842d0bda2af455f81a3033a02ac08a812300da5f2c2358fb916424c9a0d1c0a9024610b40b6806d033a02ac6f186450bda19dc4a292d1103618246de81a31be237420d1d551157e069c0d192dd1a0d06762108123015210b46cb88510339068e03b9898815701b40548123085a02ac0d1885125a9068e05580a90842048c21688511b2d02ae03680a90842048c33880ab03461fb45af89b30731068e0548123085a2af402240ab885a2ce4a318d96815301b405584d30152206c0f7846b1be25ea424840ab80da02a46f881a300da02ac30380a90246191421682fd1b920d842829739019e5f2c4a08943129a039c48f8919113a58245d8811f1baa0ccc0358cff0e1a148217ec2fd10c2068c89e894d113a250c48c8941123e12d408a806d0156181c05481230c8a10b4be580e7019a13f4bab89c30e925e8c6e6806b0e1e148227ecdbf2ec2371217ec83b024610b40228aad227a250c8b282fc896b146c1b081a3227a250c8b282fd01521974c31881b129a227408a80ab03de01b4091842d2f9611ac07397a9019a04843a4806b065e069c43097a31f721c3c59993a926023d548cb42fd8bda20ec0918645085a011455c8249048610dc6fb8a66834702a441d806d024610b417e81a2815702a40368df109a6218405484d31036002403681a7015612d4248c06d0152124426940ab8156048c21684d30c8a19e44a6889d128622cc4a0891f015201b4be580e7019a270c28487491b9a36e40358935264218642818dc503f23be40af978e89a702a441d804508d6597a055c4d310c202aa269c0a91076048c036842d008a0bf6c1489bc815702a40368df1015201b40d3800905fa206c05584b58022008c76940ab81560bf4054806d092300240d39377248a013c0bd835a85fb048c216883b00da069c322804515522a844de8ab5157219d410e93e1128102ae054883b024601b421681a315522ab44de8ab501566102054c421024610b4545883b008a02a46c7806d0b66154a0b7c4d7133502a627e82fd00da069c2108123085a44f44a0894323e222cc05484911a5205bc08885631b1649fc0ef861b043610ec23888410fce3582248c0a905fa) (q (ReplayFast.packedGroup 6 0x3c545238f5722e63dd2523d6a901d12916321898b139926ee2658a430f6626ec4c5c98b24265732521c45b083e06ac3fd87f107a609c42fe880713b22f2c37784cb10525d6c0ce83410e5e1ccc63349d9896e3a121a0c7451d75067660c8bf10e5e0d040ce8780883f107c3d984cb13b210d45b649d98c8644d44a18987086a273660c8c1d0e5e4cea4ddc643086a20a460c8c1d295e4cea2e4c3e715c1107e22d84cb01d619642fe87f1100e19c420f82312b9a116c4a389692ba21bbc92483970b91107e22d84cb01d6196431386250bfa1fc440397bb069a107c45688290e8a17f45c989bb1946492445d8b6d16fe1cbc75d49bb8026125c82d85b49177190c89a894712d220a43a286ef249217244ee92291305172660c8c112cf62fc220fc643105226c420f85c88997132c386c5fd30be06cc3ea8ee30fe25d9c72581850549132e414820303fe132c2118be28997116c414820303fe1f54592885d0bfa190c33884cb046257444d88749054a22ec38644cb88b6190c101885d164a20a40ff87ad25261bbc1a689b1226a132c4a389bb066a25a4397878089971f542fe87f12376485c262960b075e01ac0af84ca937f190c265838f09bd26ee5ef8bf527ee301a4dbc675296e3152486c5f52955139e378890d30e101e603c84e68d774da43f09888883f107c91f86bb0bea52ac4a08e872e324b3c61f441f883e310a4d8cb7116d24fdc5c149a1970647f460e45ad8faa28ba055c0ab0b59266e0838e74931f307c7598c348ce7058431f81ff188219cc9fb8c8692ff2014be242af8d560aba4b9c6fd2de50df6817838d071e0df480e49639456032c57349618c6218ac36f92d2927330740228d5a921f1bfc164890f27e12486306901491b30e2487f48bb82be01cc26548a181da404243fc70f2f6a2ccc05193a728fd21e66af8d2508123272433cc1b00da3562412c38522a22772407cc09089e2f823f4c08b160d1ede26a915c8f6b0ebc0ab83a68f5b32145f693f7187d1e9ec4989d28eaf478c57747558eaa179c26b89548eab45742b0863721b103de30280f68b931724605474995fe2bdc5868b092a922c3a386cc01180a2fd4603954917bd1bce22f86e79a4207fc4b946b79042469c20646af852a414a344c5d30bce076a339ccd101962fba30ec5f500e64bfa2e4cc1d27ee2f821a0cafb068230622d6c5ad1b5a10746ac45ad886e5272290c5211801154e34983748aa3321c5f78b81081230ba290cc0716d62f7c2048bf28a1334546488ceb1802259c68944fd9ab6326c9aa8d2289d3528c8d194a08307060c2ff87d509760a9476c961c854b0ebc15283a889bf17d40ca8672899717d40ca96f1226913161ce8fc70b690abe0048107055d0a961ce980284071154b2f844c83ff217405541f9a6120676a7995cc815701143228421087232c46d880ab2e1a359a055c439084202ac2198d308157108405584391b3a032c4368b25252636bc5d986ef2486251c4b4819d2bc22cfa0cec0cb087210844368b251766490c4a38969128a22bc9688045196206540558d9d1b5e269407392930dde116c3ea8a9b153a17f41a681f90b5a366c312819d250e33d4afc8e93261d07e694986ef0faa46f4b3d8cf481d347048be80e903b106762fa807909d1065e0ca8ccc82db1fecb1c40ab90ba21b405541658be624ba075c5fd204502ae0cb80eb01564b1c219819c8157011496280eb0155042e0d58a9481d7032cc1587d52fbe12b40af81ff258e191421c8daf1766366c2fa915f25ee0bec1779267252503a600b84c481972194036c43310da217407484391abe032c0748439008a32740b6864502c217b403694151a4a06ac6ae8677128245ec48f96ab1a9e18246d48ca70fe2123466f83410642351c2b192e51a96033cc2b8e3881d3217401bc86d006e0784065816d1996115c21c955100da05842f686450cee25048bd80e91c022bb46c381a126724fa40738df301d6346cae8816f054a0d1c3358e3708ae3dd48d380270c4a18d441282cf018e0ca4064876b22be482c92b815f2b4503ae036843902c217b432286771286251c4b4894d113a45940658341064237ac2b18def286653540af8d5100d6074c8eb934281d310e4065816d199619140b085ed00da505433b894122f6247c6b996ab1afa2a1c8f886091c6e115caa880e919da57441a382a502de3dd40138809104a0b3c08584df065103a621c80cb02da332c32281610bda01b4a0a8d7306820c846bc864502c217b403694150cee25048bd891f1ae65aac6be8115129a2274066915f024a057c035856303a635ec070874501d100de21c804519aa011421c816100da032c669816d199632a401b8cc70bda191433b894123e21f9c52484572aa203ac64a95d1068e0a940b78f75148a2024167810b040503ae022843902c201b40658cd302da332c6548037198e17b43228677128624641a08321198603ac30c85632c123312075c1610bda19140368677129a22744a188b30872032c0228cd3022a1914066812503f201ac0af856303a61d140708cc501d31234aea40378bda191433b894712d2250c8b288b3128247c448f8045148e290c3a998412af6114407580e90c36185c408880f0aa2132c19d877d0efe1abc49c81651202169c01b81f889bf1d2c3b5883f24161f8424a42a584a6) (ReplayFast.packedGroup 6 0x2b9a4f3ca71008a27e24e6c567001126c695d85b98fa616e24d3c465240d26861b392169317206c3e69377107246f49f1427b84f63a9a4bdc363074e119420895cf097d235623287fb24a9124612a8490915b1c3c30288ad246a49ca465c3e90bda18fc33b894d11fa2504937844503325cf4242828f110922ee0d58aaa8e0f1c1438348ada46a46d424a47bb8fda4aecb8287650d26095479847a787ea417a3abc2cf1ef51d2647b88fb123e484ca80470d9bb61cc430e4673885a10ac511461d9b8610b463245c9956a10b450e45c394ce10b44fb45bb94a210b44f944d38866106c2138c32899b323c2168bde875738842ef875b07f2460a156c181248909960a5868313f9093e12782f705ea3e6a127cf8b05f6412a125c2d91efe168c7df420385de0b8c81285a321d1067612782d915a903ae1498f8c812721940ce976701d6024c0ff8bef188216ec0d7c85d190d067642e8671040606bc04980eb0ce606cc22e81ff190e05843f88b2907a60674b50950d10da31cc0739841190506760ff819d10da320a0cec16103fe2e0489e894d113a251446a8c05161a01cc199866f18820674266812501ce032410c821b0c4e18cc31c848d04ca0dec1d5824b12a65c7c1ce8b57055a3cd47b58f650de226d21d5c98301ca514a101c85d01d6024c0ff8c87035e058431f80eb012607fc62089a725cd06be04981ff01d631040d780eb10ba321c2dd870d17dd06be620819d8836306a049c85d0125041e08382e905ee41e2083d03f05e2412a049c8650406584443681af08aa080cbdd80eb033a1fc41d58c87144e320c90b959906de12fc1318093285a1c3c6518c5f05a2543cafc894101ce041cbb08c7287571fc498080cb0bfa12fcb7a82630b6a024cb8e41af90da115410197bb033a03ac1d58a272e9259f40d78093291a266c16795f88757067410184d301960eac2fe835308aa5d24b3e93f3158606bc04988011306061ca4d43ab833a262c101c19d069a21b410187f109a603ac33885c326025344544825d2492465c25f85fd00da219c5c08c051906317c1f383350755170e26980eb033a1eec2e18c1b170230142e48c828b8719142198d5d19be2e7c921894525a2170c6a3861d0d7705044c1461d8af21d122e1c3352dfa38eca5785691a9d134e0ce834d13ce067642e819d284619c42698ccb033909361368c2c833b2194436819d01d6321c3388c83049a329c5c0913912825e6c118922701ce5d84a8c8c72889b0b8c873424d81d606746418c1b161a30141268b8107ce133430e80e7032a489c5f7424d889a12340758455035660dc0ce8c05161a320c19d8a271446306c3fd87f10c120f4c13d88cb0c12093485a8eaf04da0e3c1c88161203643047a785ab01c240da226c1ab08aa4104247844d1b4d0676436886503390c867c882e91f1506760ce845501d6011433882310196123c1978347086601145958b9f193a337c066832100e6170cbac8d472976352a226c5fd0fe2597c79d87fb2aa6527cc0d98152cb249548b9862d1fc2534a0cec865019603ac0d587f1194e011432284331656357464e8cdf019a0c8464c8d4701da25ec6a740eb833a618442e886d08b61d5c3f880eb033a1d242268643105201b43d6872f02c244f44d884231282251c1a68c4323e225a43d38bf5261a175c35d874b0ea64c3c0838c388f4f44f44a38969128a22bc96887b3066a493461a860522da1bbc3c0475781d61134321882900da1eb40b0872f0c8644f421189431886261c99d444d90da1154bdd844d105203ac0368161227a250c4c38435128e25a48b2894123e21154bdd87f1033a1d2432187a71342273460c834d0f6622b43ab82712b32201c65182d125961aea3abc7b316da306489e8945115e4b443f88bf1249a303c30288070af222ea3a4d75b0339132e4cd8328833b2174436819d036611743f8930d105203ac03681610e9229240ce89a70996108c61f44cba27a251c4b4894d113a1cbc211833b16821e046218b7117ea1d4c378807309951d26414819d134e03ac0b0806d284644f44a1894722ca25a43ab89a1086a30648ef95191825067642e886d105219c43218a45046203ac0b0819d227a271c03689b10e92251c4b4894d113a1eb439784230676116cae88c4317ea477c03996fd099730e409284cb1869291642e8a449493108c57f4a4590da2912498c80b1262108c3978c3e948b03ac0b0913d128e25a44a18987033a20a403686430ce2182466587490f5a1cbc19d84230f02310c377880b22ae45b20cec86d0ce20674522823108b65742522c1ab01d60674414806d086a108cba48c0a833b03ac414806d10ba10d460c819d17e21bc460787f10c0a291466d819c8d8310d43604a47930613e46464a439aa62faa4ecc1470a0113161cf84c49377254c1004163a96a058a4c5c45530891f469808ac88997158c59d441fb02a534a1a0c3050606295a091c72f2df903ae43680ea821717d42f98b7481d7132c085812301d610d460c40eb8e5e042c09184cb10ba20a433880eb083e202c21a893881d75d9cc308597036619bc2fe845d0fe20f4c37489a7100e03ac54789d923fe1d141a080e1091a2becaea8c10883f190c3d9898b1059042e42e84390996107c521975b0fa2116c3f881ab07a609ec13887fb1e76042cbdd85fd1376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40626b8101277108b6a61825b009228b200cc019010e08b40e9423785ea42c20e0c1c12c6a35020e0cc1b077607fc0e0422d8012005414541c7858e5bdc15f41c18872108469788691a61047ea7792a528e6097a079c92f187d03762f8863f0cee253447e894123e249bc2c8819907be1f9c22291e92e7a2214242884524da20443ac40af97da2dfc6428409088e35cc057815f248a0ea463b83630c7e1eb2054c5f5032a110c1ef96d3038d029e10f80091e12475442e815f014e3b5443281610bda2b3c5148ee314461ecc49840a780123c24054800909424754020841b014d02a64ff8ace814f27dc0a840258a7e107a010c93f2659006e6468013891a606a004c0a90d461a54079874329c6299406e802101521a8c34a80f30e86538c08f8a2d0012126424d86ab0026029c012899b0ac20c5c00d95430a9e565c335825f04c62664b089845028e0b1c40287ff2599047e06e834d014d03ce05385690011037605380090ad2037455980f3023e10b450680a9085a287c4149869227a251c4b480a70012004c24d80250d5612644cd85610e96586208fc49701e64ddc06e8ab330ee029c004866b154e28145578045227a28dc4a1916510a22afcb868a7d1c3a15bc4ef977f154503ce06e80a910e20abc05340dd9292029a054cbd1014f029c054822d156502a643580a8814f02a40e0822d0742029c4e08341131a26ba053c0a9131a02a42cc822d014e19c40798009046e159c06e40a7838217d41a583a129560d044a6889d0152166411680f3131a002424d84992bea039c33880130036029c24b8237147201d44e6811f1e8228ec3cb851d1e890e861a5822d0742190c05485990382002424d84991596274455f80752a2225044a6917b113a57d407394bd131a292c26f84812d8d0e8642c80a886970d2c054886101522164576434b815200242b383a1085a0d2c2cf9868869702a41a58861139d0d2e1d0842d141a0d2c054873f131a28f239fc1c10ce203cc009801b01521664053822d092e1cfc03a849f1e82263411b473f874210b40548a090b3315b400443a1869602a4116898d146d0d2e0e085f5015208b424b834113822aec9bb8e6b155e2a9ca5b83b714090d062fa84472daa2cb44cb88430e96295c07389eb0cf5070611680f313be10b44e9416b82d607020b4c80b167902a611680f3002600941a0818902d210b44e9834b047202a44e989ad1492004c00d80a506ae57a44fa40a982d210b407989d3004a004c1a089ad045a06241a59877143e2acc33c894712d2253444e8a490012126c24c83a11502049407385610e9602a21d0c169085a03cc4e9802500260d044d681890696002424b806b00ea282430285632fb50d2e50f89ad0026008406d86a30d2a294c3a18a0d13ce299439880d11c623e1c7ee81bb1e5d05a61a080f3002600940c4802101b608b45248009003627044ef8a05155e03340b48f811efa0d5c11c83a10ad6029c79243418d461a5424b93770e8208b452480f30026008406d986730ca08e475590790682602a116c86d0026008406d849b0d461664012869500361cfc11695430696230477c874314c923063518695147d0d2e39f80090222117c00d80250042004c1169543269e175c0f780f3092e1a54131834b03123b14312820086971a54009826300360094010822d2a8621b4432873f0012044422f934f0bd2175c5aa92270932126c2b0874b10ba125c1a5839f100e16d4377816112c6230403689ad143e289c19d92a691832b9457189f30e5e23021a5c86d0d461a5400d80250042004c116954310ca1d0439f800902222d541a0845f01b603cc24b948324ee44347128eab02c2279c065834b24c227a24f3c9ad143e5754506422d90da1a8c34a89f10026008406d869504591cfe009802101b61a5439f89e7045b28b41a3822c93cf21b4351869513e11cfe43686a30d2a279c39f89f190ca1d024f3c02100261a8cacb80f30d2a097cae8886f04611cfe009802101b62992116c25f14c903ce079886f01e62194079822d0e7e289c572806d1daa10cc53a473f887203cc21a842313f22804784885d143503ce4f3873f01e610b42158a2681e71cfc4f380f314091cfe4f38a51001219ac70e849713e2270453e8a0514d62aecc1a8aaf0e7e2acc0228a3723ea2afc3558695084a291239fcabb0012125c35186950aca21ac5538ab70e7e033c3968fe30ad65e824f8d69f13cf218c24b9377001219ac70e8ab313ce27c42168a3714fa2abc4288a6293e3218c4f38ab3105200243358e1d00260094010801b29f227c4c34941710a228aa4f3c863156661dc41480090cd6387400980250042006cc3a804529f229a4515422d801219ac70e8013004a008400d822d30ea088410f987715660114a7c8a051456279c534d8690bda24bc6f88a0093cf004c010801b001219ac70e8025008a53e4c3a8a2b088a125ca3c842b0bda279cc1a9502845b29a442e886514d208b452880130d461a5450d826314e2273451fc74114c9286ec3b80090cd6387424b8013004a008400d983502c2258c50d80cb0bda53e4a0a89f0943728fc5428a1b12ce2b92538c6950d461d1c009826314c929a6341823494cb399c1a0898294c7505c55f4a538aca0022528c0130042036a524d0bf06760ce44e04a45a5762a324f9ca850fce) (ReplayFast.packedGroup 6 0x3dfa524c7cf29a1291687281bb204928fe79682e31eb928f617290e6908728f44219116947b0b6417890fa94770584125c24b05de0bc47f18fe90b463e1a4e5d06505c6419c80385a320d9080e1018b6284974b0c17d89ca8407080c12589ca946f3d543698a369473206c32e88390a92462c56f4a37ab26074a07cc0d901f128d60ad840329520dc2515cc9b1ab6113c6914a29930605040834a2796da2e7c5ca8ba1008a2e1250fc723013925263f8894907a525ee21c8dac801300244bd48d580122352456c00911591d5e004875692c300244b0490f8012243a50dc0091ef51eee00487ba94330024add475580121d520d1c00903450546004815082db00240b64a178012392a506c009251528260048fb88a5f0024297449580121252502c009256528060048f62803f002400f49f9801246d24fbc009215527d600490d88e5300243944411801210424f9c0091581075600481d4890f002424349f180123b0a4f5c0091da5225e004889693d3002450b49e780123b42467c009119d277e004925c93a7002474e461f8012187a4e8c00924691ae600486b8939f00249dd435b80120d6a4e6c009291927060048fa2936f0024b0d49af80124c424d6c0091dc126a60048f74933300245ae498f801226a24c6c0092dd51f6600487d892eb0024aff4937801224da4aac0091e612526004897490ff0024651481d80124db23e5c0092a251d8e00491a681f3002407c46ff801245ba356c0090dfd1a3600487628b4f002496944618012482a1ddc0090f950c7e004926a851b002440e4229801245ca0e0c00912a90696004914a813b002435640278012009a00cc86d10de0024146822906a60eec247846110ca0274344975d0c12453c3f481a5003207040558a590d1a266cb26802710fe02f42c289490ac10706146822906a60eec24788650032070461e842318fd0066004828d013a08a48a781a50c121fa41a9975d00323a7452c964c83830a34114831f077621942d3868d0381169e146822906a60eec247846108b6219421d8d6302be058443f975f0bda26dc4a191650b4e590c84784231016263a4b1c4211b550c7e436828d013a0d4c6b1837b038e08a42478313063e2664146822906a6123c432837b013a4e943048ca100321d14646401980120a341148019013a0d4c6b181c72eba4c4c0d2831f1d3a2662379ca5f072e54b41ca428d90ca545c22b8229152621bc14686f280db01b421c8d12929308a41a6848f06361d14114819c851b0d3414646978d2e592a14fc2fb219642a41498f52850f0bdc14f8f6f050e3d6a14fc29f0512438249fc4bf30a124c649882f71e5e0a7c7ee49319e523e841498fa683b7173c2ee81da91c30a5479c48c19182435416f90fa91830bdc17290b08d6f002435b4845801204ec06c88e08d83050c2a4442988520ba417b91168853435417890ba851b0a0c11484292082296412f86cf0d921b04146484385ca43aa3a7d1090e9e445a146c7e3027a30b442182a7051a3ed417990e29087204414a90dd05f63eca408d11705f63f42407c2e521d11d3e14a90dc8d8310a414182292082296412f848f0d1e116c14086091c3110a6114848f10da1b0464689830176565c348869901760a0c18987510e2210a40e98579238d1b0643688650e8a136c114848f0506116c3048e1905021d4436185790e211aae4078c1c8c2b185411641c183820d4621c86c0830f0dec1c289dd225e061c02783510d56069c0c585e90bae616490a86592b821e4440346ab93ba061c00586ab28a10d464ee837b104a0e140c380471cce100c2f188432f6e0d44329881086a30dec412838513ba061c0238e6708060fe4027800b108a1d3ca288e670bae260c181821703166164460858706a221c2460c48d130521162f4837b104a27740c380471cce0e14897882307f20f9c427484386f6188c4ee8187009e175c90a88118d56062a3acc435084e31420c3c37b13ba0e140ab874f030d0f9e733830513050f665c683d907c60f9c5d1474f8d56277239fccb7085a2fa2355c1cb072d1a8eab587508d2b182440346738bb617848d945c39de24b8473b420fa9021d3c10791448b570d748424599856239822a7c04d008e093a250c4a10a9e44741c591248a9f12841c983812241137e18a814c894340e481883832065126e73683ea85d7434417682eb2221125e6b987310e5e35ea240c5ab0cbd0f162ea85e50a6e14021d0d0eb05de3f0207bd3190219008e00480f70f95004624083a10022126c55c401189020e840088a7b078a008c556849710a22af224bca030bda01149fc8a3480470e842408a67048609243e6838480230e842408a67078a19c4121802300220924b968a03030e011424b449b94ce10dc5014499a27a48dc84f44978466515a240c3a1084e170a1e2c3a10932299c1218249070a125c1e283a10932280c53387cd0901126624b83a10b86218c339449787422862240c4371571106e123824328a50f16354869710c61f7a1d0c3c5074210d42198a22878b106c1d08489048e090c646824304920f1220dc2470492101c1d0841b086627fa20dc41b07410f164198384874338dc530842113ed0d2e1e28992868323e445788f723e245ec96b935925590abe1a08d5d055e219469f434188723062157c42d18310a2e00482472851)) (q (ReplayFast.packedGroup 6 0x19743e7852990724904886812d0282035c4d78212811315f4276937704861b3c39b8833106250fc12f89d104ee14ac04444d9885a30ac1ef8b7c892b5a2462641eb989601146e940898cba19bc044863b03da07ac01342778b9e166c5304089935a1cdc32e866f01fa539404483a904ee136431d85d1092a5aca26cc0fd002e00540f782d506f21a6c26c8209260d13662b4876f2c0109de49b84d904ed13b62be91850af621c42cb85291df214dc88982430cde4c044a9928112c214ba274c42d008a131621c8ddc897b035c0f696c086970b2c1a544af8dda0272248c42d008a37721a5c34b1866108c62843bf884236b21a5c42f0663105462042a58f1e0c9a13ec879173d03ce0798bd908722dfa079c0f310a22f6a084c27d2b1d03ce41d80aa815f182434a916d273102ae0558a7b012635cc0578c8501e6058408480a7282e2fb2084c0af054a320c53e80af015603cc6428a7b054a2dfc0498d7302c2320c08483e1180647d45f681990c7e17b42c887e7143a198422f8279068e57344978941128a30fc8f88933115e07bc5c99369098e1d2c198806b0386057c24888ad18ba413c9368a6518e2094c088875486632874338897308c20cc42c794270b190cc68ec91bb097a12bc4e8410996fe024c6b991f517da066431f85ed0fce287422f827916165734a24892f110a317461f806b00e607bc5c98c03068e1c3c4b9846127cd03ce055886501e60abc0578435190503ce0578c85015629ec0498d7301e62fb40c1840916fd03ce0578c85015629ec0498d73014e2dfc2fa82a51906190c07985fd0faa320c0538b7f0bea19bc50e80931ae611640f794ab128a09e45c988af161641446018495068e17a43f587ef13a24d3c4f395a304aa04248e3874513050a9643280aa815f02ac53d8045087202bc4328cd2815f02ac21982af14f6032c0c180ae81bb17f43ea82a507520ebc38784c4815f02ac53d8439012635cc057840910ca2f62057c0ab0872219470040ab815e037469f8c4f2d1a02bc06e8d3f189e13b40578c4f01562efc5438045066252c465e4331815e037462780ab1036011465e83310cb61f342fe84e886632efc0ca8c4f1a7e375413694308157037405542f981ca0cb206ec0af189e2a1406e8cbd077e2a1c0f082f91ae61024227947d26362efa17cd2c71536364a097c7f1151d03760578c4f008a2a1a057ca850b9210b417c8989150e299c0578c3f01ba2dfc2fa8a01025e24bc33b8d73129a23f42168b7f14d20cc48f2412f8bea04bc216863f0c86190463b8c8318ce49140af89611ae60d2c9644961896e1f542fe859703664a4c4b086df126d28062168a9481bb10b44d68bed27ee18f431f90cd18ed02be5428a9d1ae61f9c17c898914d2299c543842d077e1f3c5008b7f07be17d4057807118ee232c89e80dd1806253462e88fd0e1e121419793e6940310b42d98c770c7e28021dfc3bf150d2a76543867110e2299c54dc7f10f9e2a3e1b183a9074e01340044a69885a11042228447187e35cc91c8bec940310b42f6941530522fb217cc2f9153635cc2168a8f07be2dfc5438a850ce228044389355128229a254dca85150e2a3c3388115153a08d454d961108ca0d5c23f4a9d8fe210b40fd920d18060fa45008b7e953710b461f8a9593462fb2547ca87150a2a546b98a67153a2a6c5474a9d885a10ec2208447187e47b45f64a9b885a23dc47d91f1242629a4c258c82952b2a14543867110e21114534894d11fa2a3e19b8484951b09f42304a8b98ee10b46ea4411874e0ea425f804d08212a1e53a8a7b10c632fc5438439189d2a1e431842f197d2a166f1842d190929f621a82ae94f721bc53a445588aa481a53acc7d14e210e46fe4a7190ca376a509c6330c5a18e405c94cb0392074a471c8e3088a51d23d6c46513521194ae140ab81560be61578433084e313a055c96310de217443280ab14e20abc53a80931ae610cc6428c830c865c32055c1fb0156060c17c8d730126284c63e40ab855e02ac53a8c830c861eb253ac43318f929c6665818305f235ca532c98328a61c749a289dd075e0aba17cc16105f2032c2f6863f282a32122dac5b514750be663e8dff12ce37f2176d18f01b61d8c05d840c85d70bb417c82ea92c729945388a7512c632f466780cb14f6060c1574a7b886629c24b1c0451bb63c244b14a7594e2299453a8a7b23e621a47848ea894f729c45328cbd10d210e46694a7594e2218c4378425197d29c65328c4f17da3c240538c3f18fa21a42118c8294cb10b45008c8517da11ec4289463197e10b442d84b52c752806532842d17da20ec23d8a0110e232fc21691cd2c7529ae0d38d8503ae1fa40bc810d2bee009a500c42d143a218c3048c7d14d225048f8922b187e4b246b984711401299641d842d08f62fb41108871085a2fb45328415187d299630481a71036299421382af13d755446c289ea94d310b489e97392a1e31dc633972518b9299623d821d131210b41108c7d1a062994533c427055d299621685b32f3a31dc6b9913d088a3b7a531c819102e298643f8a5f93a2201a52cc00105b20b7c7564a57a0c202ec6464a53827607224e4c9c91895080610087d094a30bbc1788fe494973e441788f9a948b291451fca3f05de0b647954a4594960bbc1718a449497338c16c8fbb0376) (q (ReplayFast.packedGroup 6 0x29e02280a68eb310cc3ac49bb88ca482248ec9bb0fa106c60d8891c82e30e040b849758f5e25d243cc129225904061238878810f021c0804a8780922f1a542cee3002127ce12487ab013927061b489c093d311944f945e18bc227a23a6c59d0e99245e7718e2c912f06cc44b4647893e245c4948ad70c8d29f62168a6694f7106461a4a778c2647a2534c47b0695299e2178b0c94cb10e45a74a619b6610b462b4a3d80020b641728ef694730c6c10d4911922221ea50fc42f183528761678026943701a40134a01873a57724f3d133285526b64d690ad05ee43c24d6c2df05ca432a4bac4051c8525be4b78ead05e23ada4b7c2e905ee3bda49ec461117924461b18ade8ecf1d9c17048f191e20bc417b8f4a91e33da41748f52864323c4177832091e30c8417a903e850b3ce479e82851e6d234e20c8c0491a3056c1d44715808a2fda05ac715016a0b3237ac763081d08f611e88d3127a234444686d900b21acc270823b0dea575403f48cb9c06381431d48ad9c2a384c31d48859de65b3243cc6dd143d134e26984a708421054606484d8fe21a52425cd71008a30823f9cb4b008a2c023ecc76d0a510a7614e82a7054242da14ed0c7053a44123c7c1cf04710a6614c8f6685530a6c15482a321691da621683611ba51576335855c8dff14ec8ba42a985520a6a18fc31f2e091b0602184bf04c518560bd80268a531fb49e845118bea32aa0aec15d004d131689e8c14897b17b42fa8b9c894f302c2168d28892b36442168c3c87b70f6c88882d921ed0f6e1788a3c82d72f345b98c0d07b6308207dc06508ee040c07d895302d61254032857d10a205420b5c0fb00ca1d943b48477020615f4121866f02d61b3c0a894c31aa60a3412f865d0fb21ca42cd800b01ca35fa0b5c0fb12a601943b28477020605ac12184a7097a035c06c89f50c4e18dc36044bd92a6019423b8103229a518c0228a2d10f60b54360800d11e2197412f81890da6092c3fa44a781f6254c0328477020645343b2856928c605ac02286710e9615f412188212312129c9468da509b21d5c8c585d71472013412584b918ee31b463c988b189503ee121810300ca11dc3b2914d069215f425e81510a221364a31816b008a5d9c07d80f3189e35cc1ef8c2c81f7090c081806508ee1d948a683490afa12f40a8851109b20c5c3b4946302d601143a580fb009a0144c48857909da154c4a3824b12d231e4b168c4a81f70194121810308ee1d948a683490afa12f40a88511098a03ec1a544c5898a0b5226cc0d701b2246c262c1ef13e905ae032857d0486040c23b94630eca15ec8a6852902d612f40a8884b2ece14442628c2d01ae036450d891a898b13642628c4c8aa7090c369880108c20b1c02182628a2328b498389d2897b019440a865d0ed2090c25e88390da625d46a9826315221eac8618a2d094e21ea25ec065102a197423b8103229a090c33781a50b3620cc3f984bd0a563be471a80e52bf112f603288150cba11dc081914d048619bc129872901ca12f4983802682d70194428816b0a52019423b8103229a144430a825d0aa6129a288c57d02a2254c294806508ee040c2bd87650ed2518c121884d08c2144436086272422175c2bc86a7100d144623b82430c6e14444fa804904b228b477a82d48d83019423b81030486430c2a481410dfd05ae29480650af61d943b49239109605ac12187d90c2914a6032857b060a46240ea44958296085c31386370d8107568a4849482d705ac63f963f189905ae2168d91084a37720a8c6cf235103e61a4825e811307bc235946a80cb090c044822308be05441a680f900c902262bd82430112003c026857d03aa15e42b480ab02d610b40228bbd1bbe36dc6e587530a52340419a89108a5310b4129968682d715f42948089015615e402893770ad222140b581eb189a314c6248c45227a1bc44a08bf7123e47c42289767184105ae44286ef0afa14a404480510ad24ddc2bc804d015621e4121800f03aa0ce4456816b12de1f3c3c78941129a247c8f888fd135a232c2eb8ec09197279c5fc8c6118ae31641f488cb30fa12146118e651869279e3788bfd180e13243a9932530fa3c5c073935117e926b69168b7483ab18240ea496f884e24e660786f117e105ae02880490ad215f4055980704a605ac2138c1482d705ac49c8753084e304a49cc427127124be630875318ad05ae89e8945115e250c8b28941123e19743be872b0a92443428188390f665114b5a816b2cba2dd20b5cefb09c22de40b58c12915b15f404480ab110a15e462d86f11802094c5e748858afa14a40448051009215a49bb8579009a02ac43c800f048622144568339189922b602880490ad215f405588ad10f2197419c81eb188a424489e84c9274625ba456c33918912216294865d01564ddc2b487810efe1cac2e4910d10721ecc3e7880303aa22143a98c1316f2479c636488592722e0c8f38c7a90f3259448f91f110f231346408c6f18b661f4264976114ee30f40739227185521e64b6921312ca247c89e8c7b18da31643a986750c163bea3c7c24304a626b43c78b7b227a2df23c7c4ed0edf31bc62d8c010b9224422e8c78129e619ea2e4cc810ea631ba044c57d0a5215e4044459191d65362294c57b10e113b6085867a811313b412180890b22512c32e85288b23) (ReplayFast.packedGroup 6 0x1b3c12f893109b61d1400582810126271c4bdc48d083e1224437989102c2272cb8f8a5b12f630f249cc86509b524c6367985091f760348348f9905be5614824485390a63f0417d90fa90a70b941718fe4846f08dc171885291f341ac0688b0c90a70b7c7d647e18e3a470a3d3c2d91fa11c7e3978d0c8d0b107c072824e8c1701e460645c58aea1d122c9c1611a75142ea568b9e8a07337c262c43917e108de11b8fc0894f1c74acb443d8bda0baa218c10706ef199c247433d99ba335c6448ad317150a7e4988287053d08b61169452860f218403c886d0a0e3032175cbe1183a50546044261982e10e46ac425181ce4bba10ac445090a23dc47d91f1242606b6a2391e882d7111c9aa88f72dc905a61f491ae815f0f7c934407980f205ac2168079015e216c60b40af80f210b40b4842d00f202bc3a5876d3116304a0b4c851183502be23d8a952e2a01e6216807917c2307405782af02d206b460785f32a1e142c4d189410e961d4c60593552e62304c60480e7042a15a460883390e6217441308938842b10b403c847b02d22f8460e80af055e06b4607950f12824d5460487f11346302c28584652e62039c3a98c1322f61d2c3388447046a2bec1a1858f10e241cc28693ab103619747c285d30bce077cba492d72c662db20d6c07902d202bc157842d183a2f840d68afb25fa304c26782151282250cb9897031232039c3a585630ac2304428186412c1108562238ff0835b05a421681ad128213142168169035a2504b9c8c112e4a287a0d6c079015e0abc2168c1d17c25c1c2b78c1282d310b450f842d10c6305a057c42d10c2287a03cc42d00f2302405782af10d6305c0d68c1d0fce11140b48b6d162a218460d41ad815e05ae42c82ae82d305a4c14847b152905a62168a1f085a2bec0b58c17035a304405782af00f2302423d88530e76197460e8169088a302c235808922b2206c2c397c92a2a462c1818a9905d506b619b80af055e10b403c8c092e725d5c2178941129a039c60d91f111fa214c60e84452592121460597cb179905ae057886b055d05a6216807918124b244cb9213015e0abcb9c950f182215dc60740af885a01e4604847b015e2db40b58169182e17d433d894d11fa06b457d82390686121421e84451816606460e41ad88f610b40578b6d02d2305c03c8c090bea19ec4a688fd128e25a40b58103035a304419c9567090a1d2c22284d31aca30720d6c42d015e2db40b48c1700f230242fa867b128247c42b48c13032230741bb847710a21fb460d80ef109d06463f38fc282d310b40c88c130ae22bec1a180af00f22db4604842d10b6218c60e81691835064621680af16da01e4604819115f6071460e8855143d0646431983f1c2103a62379480815f10b403c8c0908f602bc25380e9183a4b244cb92130322304c0d68c170832218c60d41ad885a5ce4a878c110ac6303a0c8c42d01d230743a9847b015e129c03c8c092592265c90988130322305c70887e52a1e44f46088c0f2e4a30520c8c863015e3842074c0af10a23842057c42d00f23024be5846b1be247340738c13182e1ce48aa8c1c80f30644157842d035a3074057807915f60d0c0748b6d244e039ca8c976718262fc4bb090ce81d310b40d68c1d015e489c0738191055e4b6c60b9519079e304cc208c14815f11ec05784a7085a214454740af88f6129c10a8191055e10b403c8471036619bc60e844104a2305c11c87f10c122bcc1ae83d3015e304c8cd98251c1e250421884c4815f085423d819100f209440d987f108e208e4579835d2ece182433783d30dd2579408880e9043602bc3138639060e276a128c42d042a08845b6847b094e3074409844103220abc03c8afb068611c40d9825104364534319833d13c612143a988f711f2304c8f888af0fe25d9caf288411a225ff219ec471085a0fa4342859284a311ec253842d183a11040c882af042a01e457d834308e206cc33782070222304c3a997771c1e0c4432b8eed0ff61c7a10ac42d03220abc23881b308f6477410c84a701ce04446098215183a1104c3887532ec226544a0892504a24c94a36860b181e304433c8575182d08560d98471042a18e423d91dd094e08640c882af085a01e457d834326e259a418e87a720e501e6bfc842d067a307423d9239094e204c2208191055e11c40d98225043a305c5b685f50206086c31985c5128225148f892d130fa210460987e10b8e5794bb38c0f127201e45f845c5aa1e52dc2e241ada51a06b219ed239035b11ec0d64191885a06447c18c1c832310b40c8886b182d064621681b308f619c40c8833d1b4a302a2e2cc110af2303a19ec813088210b454e8c1303220cf457d8b6d0bea19ec4a091f1108217041af81df278e15f4608433d885a2db42fa867108f6045411c867b23ba25044a284a723e222bc22088130b8a3b5c9294191885a11c40d9801127962bec0c881ef244e039c4308c1b2b9a329c3f88609129a2fc446a83d3113a0cf425f8315061204840649452832311ec0c84a9d88f6546454ac415094d2a3e20c8c1a931b47e48d689cc8c370654223848523a223dc47c861b23e222bcbfd8840927b2a144c646a98d5224f213bca8504ed2526bdd894894bf2a1452f40098fe20022477c5fd11dd1d5e12387568d8f0dec363482586f6209201bc37b006d)))) (q (q (ReplayFast.packedGroup 6 0x21d4454d153147921d615c8869800a0d5a42fc0010f970b8c16c8e3883af08e40eb85ca8f6b058474442578b2e095c028804d04a61ed40b087cb006d215e04983748f97219493147b584a6013402486f28f4f01e45cc46f39c563a4473781f7071e182a2e5c5971c560bec17182ef1d3e000474686cf0b9638c41818e091ca6045c37982bb2af11bce7048e990bb2173c74d850109c22c0a0ebc3f503ae454c0018e9e85bf0b7c71746518de642bc17a86508d471a8c1fe475f8b4e03921d0c2e307411bce171865089130bbc65c444d89121132344c6891f611b9e65c82d91f7d1a2e3d38fc08d130b647d9468785b23f143bb8fc08d0b12247e646519f7a0b7c7d445c591f241ac63445af9c720ba4717454f8a9e0bd417790b48a9f3f2c1748fa68a170cf43da8157070a0c1a284c2e91f5513f6101816089eb056c0aa83a8898b1d8c05f87cb11a207d225ec86d10ca1d12246cd13084633ca244c2ef05b23ef217bc86d05ed0ff6155875e85ef006c17b800528a620cc1fdc53f0e890bde00d82f7000a514c1fac53f01c10cf61d789dd060d0bde17b83af10da0cf21cac3fd07f646ca1a7c005091d0cf600294530032011c452886500360014a29834f0e890bde00c800500360e5400d82f706790f1641b85470e890e56a29922903160d3e2a28a2e867b0064437830710ca21743a282612d9e024c06584bd2fe20baa17bc019000a514c133c37b070a46c44ee420f90360bb20ebce9f05ee3a0a0b9c0a3098503ce27090350062607a075c2e31f29014e84982fb1f2900de74c8e6f0b463a92009d365075d00160098005069e12340eb80370d8603cc27a80530e3a0b3446f921b0a7614ac41988311256058405a818b29ce05141d38527080618ec74182f51c5502d6b9f82f520c9014e0798347069e123420f886512621d148e581611002272a01bc1d7000a02d41a3848d01d6107c853803702e623ec15588e0806f00141a7848d03ae03ac20f834710ca236c38c80b50912054419686cf04be003400587450a5614ec49894c3214e254c1a68267078a014c2b1884f02c2044c4e5820f2e3e25ec52d803717e9099e4378347091a107c4328953016a0d341a784890b1a3ff4712816113965c7c8c883cb0dcd03ae43280b5091a0d3c1a38005059a2a0c24482690e3a004c3a293450a760e5c07582670b5e2174302916d0a120cf401b852081d70d3c3a2871d268a0c0c182834d10de163407593aa859b2194a1042698606520434541d7a3920012079c347069e24e491240eb8ba645e2009c0052392075c075830328be001438e8305091a0d1c009872b016a0d341a7832f04d621bc90d91c501e609a441b8857106620c4495852b0c0e13fcab480ab072e05840ed93cf0f021a1431d896512da100c90983a7227a13f2135d04905ea3e62134c303060a12341a3800500261cac1a6834f065e03cc1348c031802174404985ed0de6058476a8bf084d31c741a7826b243609a2135c48d2f2a0d1c009834f091220cc418892b072e032c66e84210f6a0bf44d48cf283af03ac00286ef03ae2194134c48d068e004c05a8a83069e099cbca830328be1c7412384890e8a22ec9a28537095a3a2c04c86f30dce0b3c01387b5098a219a133c8690b89075e0758303060a0d1c1a6834f091a21bc079c58d21da27f49d585d30bce1a24ab081d681d712341a38005083e004e853893103a5001624680eb002600141348267068e28dc17e825f0d9202d41a6826b059a03cc2468394859b0bec7cc4267802612341a6826722a6000a133c0b500260d1c246800504d203ac51b82fd04be1b2413540f3852a099a075c005002602d41a3834d069e123416680f30156217c53a80eb01265e0c6b9942b07c20fb61ca908a859b00141a38013016a0d3424682cc87730b5434886a1023d0b360758ebf2f0650acc058305050e09ae135908a850f0bec53c8f9c81d70a1ca9b82cd01d60e5617d8f92859b422c82c82931e890a1e0b980eb04d7416414a909c81d7000c17d915301d63c9a134c34710ca02d41a7848d24924104544966f299e09a40b9980b055e142c18295c714e60bec0dd8f26800b0d1c009848d000a09a61bd966f29a2405a002c013016a1224246800515d6422c82a830506060bec8468ff31f26016c71390890ee609aa002c34710ca0d341a780050762099c1dc83b5263a4204849830523160bec84a90971f2a20ac7138a6f1a2d099e82c800305f6454c7c64005868e219423d83ed11d2464c8bf800520b2000c17d8f8d0092562c05d894920ba20ac676400584ce22a4002805b0d0e1b6c1348ad5059a0fd498e4269860a0c0c7fd4013816a0d1c244848d08f6004c1828303049e235c05d8287072a09a4822904d1fda40ec1dc88752a5509a623d82f7212609a482c43958de60e542a78948850f123446b80b5050e1234127889500250a1e143865093c7431431d49c78bba17642ce8a1a80d3174c2eb806891af410c17b908a8ca340ec1498f3684d30ee413483ec816b278c28d89c706120c2c17f8347069a12242468a1f12a62a3c5ab8651263a2b548e7980b00063fe484c83f51c4e427405a88d720692a3e8208a370c120bf45e5825f109a1a543478b52943f271c17f801293c712344e382ff30160d3407049c7a3920bfc1a3834f091a107c4a988652986) (q (ReplayFast.packedGroup 6 0x1ed454581f710a206fc2e8876e806b429c137978f006e165c02d8e7d03762eec217803510662f4a02dd0a72f1e00dc2cb82bb06ae1ed40dd814b1cdd00de02d82412b0a0d1c01b421b8d9e00cc31785d90a7e050c543879b0f125e2a01bc21b00b600dc419834a806f016c120948b04360c6c2cb8033230a166c2ce83a906f200dc2ed805b0d9e16642ee83d3214e0c6cbc78633027e0c34977822e84830014120831b00b6429cbc7814b0d0608e20bbc177047d0906002831b0436165c01991850de600dc3e7834a8437016c18d85970066461410d83f30482053c002879b09b61bcc3e7803687e7086c02d90a706361b3c2cb8033230a090c31986310092522c2cc812b138e02ec207839f006d086e121863104360fcc024813f061e0bb21f9c21b060a090210dc05b214e0c6cbc786330bb2176c2ee83f300920904181814f0602086c758871d0f2a0b3490d88630465090618d805b0b2e00cc8c286330c620004207824110665c7a120c2e31c8e090471443f380b61b3c31986310bb2176c2e7943f04be0aec15886ed029e5574207431b80b609be2ed89310b9e3d5435a41898b2e16740ed8188847f18cc317826e82ef0ac415d85d90bb6053c18286ec80b7165c2ce805b02ee08fa137c0c7138d08fe02d859700664614137839f10ea08fc172831b00010f46168809c863702ec17f804904860c0c52989c684df016c318859b0b3a176c2ee835d06ea09bc02487ac84df16742cd805b06ea0d742cb8033230a090c31985dd10ea1b4c46a42418b46393a11fc05b0b2e00cc8c28f0b047e0904b8f839f152239fc1c788651176182a11fc5970b3a05de026839d031d016e18d8f011e16165c01991851e3218bc31083f70a92176c2ee823f00020bfc1e88ec7076a016c45d95a11845016e17f8ec71e163d540bb83b5060a0c0c7908e690db6016c13788cd0e423b7418083f31e250c6e1fb831b05fe08fc000431b8636176c2ee83d10c5e18842cb8033230a0fdc2a486310b86172c3d08f55076a20e417d85970066461472388a91af6127c6bc431b87ee1f2c15c831b0da6564a415cbfb188e0f7461247cb8c5e18842cb8033230a0fdc2a4978f0bb617741e886330c6218bc31085c30b961e841da87cb05f638a40dd88ca8f97165c019918516de2e9c5d280d31c8d1e8617d8e3e8b970bec71e45c385f638ca1fbc3f107ee3d542ed85cf1c4e201a1fbc5c30002389c2cb8033230a172cbc782e51e323c2c73f8f011e3a388c27081bb07ee2eb22e5d5f3075248622e1c04904860bfc05d891b06061a4471889c687e318cc3189582874705846c7431b8b2e00cc8c2887482ef393c17d8f22806705dc01984f70bba0c6c1d1916b0066165c9d385390aea15e429b808f000a08e42e5431ba60200ca170c22f0b9505de01985db2376254a059c6c9122d023e0598e4905e238e2019c5db0b9e0c6c01983a3011e201a059c2ef05f63bda047c31b00660e8c02685db0d9246ec12f40338bb2173c01986d302ee1404047870f1cc1023e2e785d902ee1404059808f05c238e43e582fb000200ec77b42e1806605dc2e785d90a021b4c04782bb0f4200141ab814b1c560bec2338e9e847f0b941718e4882ef00cc0bb90a70da6023c12185d90bb6564c75f82b30f0e1bb40a780010f9629541934177816600cc3698e311dee28f417d81771c7102ce11f80b305de00cc369808f0bb2176c0bb82f11c92053c75f959305661e1c37640b385de023c2ec85cf0a0208fc0bb803b05e2392201dc79329f900ce059803b006605dc00082d91df902ce019808f0bb2173c71380b30a0100ee0198177011e13741f88e771de20b8401d890b111e28f40709585022a0a0c050812d1c26557c72f43f1806605dc11fc2d9000105de047924680670c6c04784dd0bb2173c0bb850107e220ac43480330b861e4c46b40338b2e0bbc73b81f7189600cc11f48699c9e0bbc77e482b811e165c1f88c630b9e17640bb85010d921e844158f1b1c9e14742338f2290570fc418d85cf0bb205dc28087a1011e0dec26e882b10ea1b24233482b9c52391c2e18745105226d22e1c5970c42058431888391c9220ac241ca1118f10fc62e785d902ee1404364808f07e2170c3d088a710d2023c2e785d902ee140436483f10b861e8424148a79c9e120e43a846791be0b8c00043f1865e0fc20bbc31b09ba21d4853846702ee170c1f8c8d105de393a0bbc597189605dc11fc415187505de2cb8c4b214e00cc17784831c7d00ce1f8859718960dec71c8efd1cee3bc417080331202241c45888a7047e05dc77283631dd21b061ef8c2888cf21d4853808f097a119c46886c110ea429c047886111af53f442f48d18b860bbc43448bb9c9207dc73f48a99056393a43ac6310c4220e445488bb048221d417d8e4e9177165c4e448a98c62188441c859708ce21d40b086c090eb090417d88699c52168c72346c18b2e3b3218dc5db0b9e1b0418d44679d0207dc727431b8b9e1764280870f2491075e31986310b361674206840f08ce0dd2047c5750aee15e4317859d0bb2176c31085cf10ea152436788690a02010c85395930f96028c04782b300020a2c0a786ed03ae18cc2ee831b29d2123a434c8a9057621a2454c7cb00021bec0a748758af214fc43a9537057622a243ac53f0aee15e42ec85cf0a02) (ReplayFast.packedGroup 6 0x365220ecc511bba011411a88710ff211cca6386092c650c7e43885631b8e1bdc5e08ddd1186133c2b18dc70eda28c46288ddd008a327c0f0811524fe057c18f8d41083a5c446ca431f98a23774022823529260624bd9831f118d1bde6ee8c51008a327c08a92af248610ec4a0917b267a039c2b188710fda56ba379cddd1bca327c0ca8c5103c21bcc3d1843b089e35d49218941129a45ec44e93e9267a48bc073856d0ec236ec98788931a091bce628945d116e45ec45989410de6490c6ee46f39bca065462881e10dee1bcc6e346f798a2033c93f97d902be059c6eb91bf0faa3502379cc5103c221ac2ba8565197e36eca0e922e8dcf07bc23583690eae103236cc5070eb2182a35ac3fd05510e4e1998d0e870726bc4e7438187060e4c1c09102870740b41c1902687170e2c7ed83811fbd0e2e1c9838b1fb1095e27086d904ae1bda2ebca9114590c7e04c8026810b1b2c8c18085063d173e680842d180116a638c882689b343cc7af84e121e9128e19d8339001110961c888d88823090c1238c8c87cf0accab5421ba07a10b483f418590b606143f697052e1e11b4b2f92bb0fa62164428882106d219b410d8ac7231226cc3ab8399269e002c12c85dd07ce10444c189d30096011c2d4441183de1bfc3a243e78fda26cc9a785dd10b60e648c481ef0d22597c410866d22ee136437f83e68437216c0c287ed2e0a11b4b2f92bb0fa608d411988c5097e1b0c0a083e6830b175c3048da50465002600489c5043610440c28b268437173c589821b16962c043228b512e1a2cba208c21b1602173c11a8009138a128c1bd93770f9a4c041cb400984362d2c2cf8009164e10440bb91e70f66173c11a818b202d10460048b2704362d2c89e894122f6167c5a88b010b9e08d4589841d22762ce46d48b2e8013086c5a585ed0c7e2d440048b2f282a1092004c21b169610440bb80090f6603c4580441184362d2c31f8b5108222ce49fb84258b9e2c4a208cb0104362d2caa889bd008a08d4208817f2d7228744d3441186c6474c23295ce8437218c35a4185964a1f540c24009825e2ce4004821a830b00245a787f10bfa2c042128b3906c61042004cb5110c62d2c37389c5248a2c042e781850c8a2c4c9fb800916711b9e4318b4b02ee2d442cf863f1602173c58993f7255e2ce421d92b08db708843018a6a8b9f173c35aca65160118863d189e88b9f218c3f9448989121b9a2d7cb450b5d172e7b88cf7099917261be83a5060d0d7640d90c483af075c1ae45c3905e209a2dcc63901c916be58080d1188d166611a841e82570124a15812b2f0d16263ac83068a3b091c168831e87e711e41f94483a8d60c04660426f935a3984137446788722fda207c86118090fde5fb843910c234121f9c8f329c10fc643d902886ff08d412743578472093a18dc0bb26ca0cf2186c3a7060d0c2e38a8d0085c30a541558f4884df09bc17d82e51f7509be87882e31fb9095e270895b12ba240c446903501a2447a120cf7905b23dda11fc4352d75086e5a78425160106fe2d782ef05ea3ab20dec7230e2e32320c4ca23085a2ae20bbc17715ea10e4577417795de10b44328af0827718243f885b903564ea41b192d924760accac9407d93a21a5202dc07d07d242f201bc08b004d00d62cb803702c200cc02d8035057204ecbc2942a806b016c02480350c6218840bb978f06fe3d541ce883907e20d2a0bbc05b0092090c0bb82e500020bfc05d8303138d05de02d8a411c4e00d401b85970066461478c8f0b1e3a388c73f84e103762f1202dc035006e165c01991850c5e18842a48c630f46016c0bb8a8b03125e3c3da86832b8e1cb44318482831318840bb85970066461401a862f0a920ae40a480ad04ca54ba0bbc1770066176c0c482b9029202b4bde8694831301342cb8033230a00d43d1862f0c421524121859d0312052c2c48a190c5e00d43108597006646142a487a30b12090c2ec856106160c1411f41778b2e00cc8c280350f4618bc310854902ee16240a4814b037a01340c441bd8b2e00cc8c28035100221d20bbc63100b6165c01980370f461b2415d919910b61e3431782430c6616742ec85dd0ae21584181830d0222286420687fb00860134479978f163a386a02dc5970066461401a87a30c5e18842a485d90b1e161409b856100b61b743c6405b8b9e17642ed80330b2e461401a80370c5e18842a48c630f46163c09b814b214a076c2c285610486166c25f88070d1a21c43e787b50316571c74c851d1c5500d63cc826f043600d402d835702961b3c2bd84671c55016e02d90a72f1e094c1a482e10562429c121859d021a05da02dd0a72f1e1b3c12186330c621774a61826304ae134c1a4822f11aa11acb894035806a429c137978f0e5600dc19780330486165c70b8e7900b63c1c15d803d1c4e1e341ab8f0d1c7e220426d856910a21ed454581f70b9206f42e8405ba14e385c2cb8033230a3c1401b84e11b6a10b462c403584de429c01b85970066461401a805b055606fc0dd8e7b09c226e46848db512020ac41ef9193302e28ca0dfd0a72f1e00dc2cb87b480b7429c31986310c5e188402d942100020b8c10d88ca80b71bbc2ed85cf1d6900d6853826f2f1e1cac01b832f006618cc318862f0b2e188401a8e071c3e0aec713878d06ae232c44084db0ad2))) (q (ReplayFast.packedGroup 6 0xbc416c90fc87430b94877424184820b8c7ff437785de1a1a1a2c3a10d1505f6002848f000a0d142db845d0176129c08383770c72565c3938725008e3a347478247248e50ac00c844d02f90dde22e85b7017600141bb834f094e565c359810686ef2174218845d0b6e02ec923800506ee0d14804886d091e02acacb97df0d221c8c0b08e610b622004387907d230a4ae2218c00508ba18b4083434588ba16dc002837708ba16dc05d8247000a041c2188049248e50ac00c844d163e0d1424795970c721c94393817d82fa59540aa853c82fb19640be840129b90d1658f845d0b6e02ec00281072856491c0248431091e565c34886a10e4a098c1a283a907f22a4c1bc815b0a790d1622e8005020e16dc05d848f2b2e1a447308345062620041634667a13a42647a2823b20b118e625395972262041a218c2f11d3d0d1622e85b7000a10c42db845d000a0ddc75f80bb08f6123cacb86910e4639842d882b305e2427482c83191ff20d1408a91528b6f00140ce84bd0a7e1176002845d06e70dcc17782e320bd117600284a10642219422e45a99c560bbc74644fd818618ec019858c8943128483c82ef1f35128617d8a4a891b0e74b3c44638f221e14afe861e889b263c0324405897a14fc432819e86e73e3c16c8f90833f0dcc0cf43ab889a1a120cfc249097a10140cf839d075600140b0820308bb21b4a10445b980a0114689419f8cb2067a202c40510da400a202c4bd04920eaca1f8873001e5774980800506ea13f4a1f804329861284a1643ab9eaa1eac1cf88332e024c04c484249800a09241d5945313061c74419845a875709243d58005080a1174419848f0756199c17b846308b24f142d4874c88bb00140838405b0ae001429f8c8d0bbe25bc22e8405080614f222ec0050a7e323405d896f0bbe122c12491c1218a14f40ad81f5146a088c113809315860724432800511e2200421486b50919116e436934484cf460c20291b28493099c12484bd145e0dce29b84bc84cf16dc4378249000a219443690030c720dcc22d82f728a6088c1338a992caa0ebc42b826088b72194124886d10ba12f438e85ab12ea486c22d85330ce649c222dc77309790dce124886510da400c002848f06e6116c17b437388b211741b9445b891e0fe422d83728c73092429d84bc887b05844ee83af10ce098421c843c8b6f0924002863928a616dc418885d12e916de12484bd0b6e18e43b9c0051c4206fc37f4639849218b629f84bc8b6f006400286270b560bdca29821f142516ae31c862d0c66189c20180e484f720848624249800a260c1248a570cba28a40704249800a323412483f9080610144c180bb12de177c13d804726ca471c00c853105cf28bc452427b800a25bc2ef89830b56188c17385b710de05844ee83af055e0014a6d848f04f6219c39792c30676217421c86ab04462bea2d5c3af13ba0014a6d848f12de177c4c1863b0c7a19fc13d885d04c216ac00c821f0c1203843559221019516ae13082af144e17d433b894123e216ac60e8c0918361aac40587e72af620fc47a8c128b570114514823084f7024c1304249800a32344c180bb0bbe21ec48d90c50d420dcc363845b091e024c12483af0b5619fc130424981764c0c1248157008e4d945a4899b04f517fe2e685ff0fd1114688784510ef21dd4894445188a2449a3b7c043287d1ace34893f48abf19ac2af42578d66095a257c5d90b3612ba170c80d10263652150d4f505420b823b0cff71ff61dcc7fc475783c232d2390cf6d11223d3238bc5fd100d1c56bb3959c8def00d44f346158ee63f5226fc2ff09bd183e7db8fe31e5e08f6018823c88a31ddc89543cd88ee040c13c83cd030a52021e6c3cd08ee214442c97670eca0d2446794ef0d261d0464694cd13050f361218253131e21441a5435187be066e19c8214814f21740538be310de30f40498c1f08be310a053c86f187a2194620864310da30fc0498c1f13fe029c5b885f50c1e21746218451247e1f9c61b94b703360f344a08c39087647c4088883f0e960d443aa827904a62bfc9f28bf48c1f21744378c3d10da029c5b885f510ca31043218c3f0e5e024c60f89ff1886114491f87e7097a30dca5b819b079a25044a18c39087647c44c38111107e20b43a583510f661d5413c83af008e2b7443d94ea88a321bc61e8093183e310c2288be308bf5c34307892088a3114461a8c4310de30f43b88093183e029c5b89139128247c42b18c3908be55ea228cc4310de30f40498c1f08a200645b885691872227c22fc865247d114657f833b10de30f42f98c430ee2024c60f89ff2a1e25044a2891f23e24d54457845117c630e4053811108be45345b88075033241449a3924b17ea302c0af886529525f7c620825302c24a9c3a587548b9b060430a44a18f22508220ec015002e5cdc16a43b7afa21f243ab438b82aa18ea1c0c58d3086163a179c4a107160bcc1c08e0c87170e2c2e6431f827e2112157c307055d07f61828ece832f065c9178cbf18a237740228c9f0c8a078407681fd1385065e6ee8c51008a327c3228115063e36ec33a85f3128225148bd88af0dee35d420e8bc1032a4abc1db933d032e492c21d8dd701ce35040af88710ff25f7cad746f79bba3144322831f1b7619d44a0917b008a327c0f0913b25ea4e6c6f2843b0fb2) (q (ReplayFast.packedGroup 6 0x2be421587bb00f109167a582f51e59067e0cf817d091649da042cf55010a514c38e88330f2e4d120c7c2350641054e05d80b90eb629648d94085906602141fd41098b362964123871d013902167aa8833010a1d6c52c818f0212054a0c7c8330e321cd4441886b0901055613c82f682a720cc0428f550d961d1c2998a590a8e1d6c3c8804710da054c04e84610f521f0c1c5818e82a709149ee87510b75042634c869f0d361b2c3a385470a663d540428a590eb6011c3fe885904fe04242e191330c76055401341099eaa1e44aa7808517aa1a7c34d87fd04fe200c42c886d10d60b4c4d3810913a6054c16d42d38d3621ac04280471eaa5bbc18382d301ae02dc27d97cb047d0b4e34f80270b9a054c0ab83d507b102160238f550d96091c38e86b3123602ec3a3886b0f220214169869b10da1ff4401827f2a9e009c0a9815707aa162416dc59d0f16554454f8da50a4210b42db42d3848e21b4230858884ff09fc23142b78bb612ba11fc235195907fe0ff83be82e3383c708823e823706ec1da811b114623a40b8842d07d509be36289f713e6102a095c1a900be0762084c86b10da04ac3e987c50faa218442c87b30696042421684390012375c6f28c9f1bba1bcca0b894f178235d40af813a82130d2c137842f001231345f28c531406312c15b91f502123082137cde5193e314463f8c79282e44f461789412e62039c310412b8faa1ecc436886b10c204ac1a5826f09d20adc63485c518a231fc63c8641066e17b43688fae856f10bc6268c47189644f4a44894282130424243412b90da21ac43084e910da21841a5979d10d609bc3ea88590f6604ac6268c511096314c6258643101617b489e94791286253421d8987113a161c41680e705e2048617d812082571e5c435826f085e31fc1a58759060e5e7461788591bca0cdc09587d5100631e489e85ed128208548f883dd07be47a422d8b811012069c4f5412b90d609bc2178c7f069621646f28759060e5e74617844514460cdc0f7812b0aee1e8c62f84a12cea08e41ee86092aa2069c235845b1b0a273a095c1590696012409593d32f9509be53e87f2825721ac0ac9153047206740958a152b3907ae11a8106836b0e14186415b886610d463f415982b21e8c18d8c8c82031be4380870b020254dc19e850b008e21b43ff879f10c2177c646896f0176056c0c791c706962a1445e848682b71be438080bb13ee1c2ca9b833d008e2a14285802702b60c1c1c2841d08061e248e3415b8176011c1d391c7145e14c420181f5112e0ee2080c86d020105663d1898282031c04385815904be4924080919c82b31e7c4c141018e022a1437c870b04be4924026814502020dac1e841459cce28b415d959d145a04ce0a5980a820305643d18159000a1b24080825f001a05640ad878d0d320b5492483a90d0a3e2437086a7056e2014ace9249028a00d41e481330659056e0ac810124920374364825f12a63afc37780052b3a056c0da87f1140a496c0f583012aa606cc0a5906507da014c17d95c508fa2e1a0f5c34b2482218c6f38233301506d6002959d0af20cbc00683b904de0d2c431885107e602ac0ea8045227a20ac4a387311e1d056eace857918c62a2c398814b05fa571c3da41598202492406e86c904be00344a98c2d145a092c1dc90c505aa4c0cb06869902b21c2492d816102b6218c1a5416598c6267406895d507263f4a0adc2430dde276c4388627126e379c6318a8b0f6a08cc39895c882b31b24080825f001a28b416a86990f3a1c42080c6c90e1e0aec516887b0e42461412581010b361a8416a800d0186098c1d483670f5e28ec16b863b0cfa1c2c38782bb145a0b54061887b0d92003413182d70c761bf412186ef02b2318c31e8a8b0cbe1cc4428815b1b1e36d46e98d6f02ca37620adc42d067231d47888c5882b3146c40e87690fe9040615d870f0e424614125810105e60ea469684151a7621942118d5482030aec516824310fe1c9436481011d7e056c42e885b1d9e11cc1bc8159275211dc11984a082b71b2416d8ebf0e161bf438782bb0e4228b4121887f100a1ffc392918504961bbc0f5883902c20aec36482db011e094c3ff8a2d048621fc392887b1dd618ec169815b2a860de40da8a1703e907ae1299185049630b412181eb06f24b7c32a865710ca24dc63180ab0f6a1cc4ae28897046507ae1b281592752195432b88650cba318c05587b50e62571411981eb085a1b0232ac16110e2195433f87b5133a572216dc2db04c51c8636485fd11de03744be460f8c1e3f92151d78303910a8615082a285530aa439042a3a9ea0a8c7228f4c85470a8c42445418a82467a3cdc1a714711e6643d93012186152405d95808f2b453411847898a6228ba11ecf2d1f9e3f4411e8fb28ef308cc03282388daf1c1436b47758d06093a3b9c81b09a51d36653983c8d6b1c74359921b22d91ace365868b8e3a1d02343c2c704ea0b2412a82291381119e2338d048d0b1a4c34d87108ce7143c86146398c7223ca227cc531842113c5f24639986210b4022884b1bbe112c24a46159b9e371c6ee96731b7516de5c78c8f1a0e34042048ce4880310044f145b1866a1d3a29ec2fb0c29129e56f887a891f0bbc797443185e20bec79643a188620e8222ec2d91ec1113621c8423014d0e861d0911a8863) (ReplayFast.packedGroup 6 0x9cc18a831702c2025c0e781cd0ec605720b0c71d02c2163475e823082c31e5448740f780e6009405680f702fa260c4b785df191a02ec22b82d1049221b4253927702c2529431d88230392255207bc34700e7219401280f7000a05f4a52886d015a006c124840724ee102c318862b00e6153c4c186b309b607fcc2983a729e20594351850282cb573c35a40738c5a02b4124800502fa009400d840701764d941d2837d01ee08c4151826111e201145b68bf100e62bea07bc0050c120094784886d10ba02b407b816113061c7422b824910ca067c57981ff0e821acc90d9659074e53c41c98261053a032c5f84161804a3c2407b860910ba02b407080bb03924d9406d978f03b212e42f181ab02c2006ca6d8249074a0df41c9416190ba099c1d281ff10ca098435997f1087903de05682f680db05840368c05180e2fcc5ef91f5180102b600280f7015a1b2412f820f02b721bc400815a815b072c07b821f015a21b44a982cd003621bc06e8025094e49dc2a440ad90da02b407b895310de5db2056c21f039603dc107817d12a6219412180432b261a3c36786d3185a006c437885d10da037401284a724ee0ea4a0f8549039e0f9ca5295cb2f0602b44fa84b3044e2c440b2827514ea35cc64994171a3109d619d871f2baa440488883b319cd089e11383e102ee2f24199874e844f35cc24b85b0843f454c0e5c0f7003621bc10f8e610d1e00141078025009211540e5421f804a0374203420f90de533c0ab41cba7a6463c536415b8092013406e83a8825756140ce40f7803603dc437802481ef04ac12a80f7009205f400282431cc6454c176822904ea0c8a095c0f70092090c43793f50d26454c54c8407041e056c1ba40f790de009406e840700ba1c940ab800504aa090c4e8882310fe08a4315863104a603dc0be82312aa218240e5812b1439072e0e896bf03961ba207bc17d0486089c012815701ba017412a8253080e1c9410f831d062a03dc7aa8229104621fc685893c843f05f4113802501ba101c0ab8253043e529412182cf13e90176012824302ae095406e8407000a102c0f9834f29060da41298763077e017439183b8877f2734045823080bb055c1298243004a03742058763000a101c12a82d104e60cac02e83b98d0e093643f897313a21aa2111c457004903760ab839f073a00940028405145a088c12a824d01ba17f41688a5e85d70bec1779118849b055c1ce839f000a10140128a2d0806088c12982550486058412593a7098646ec29a85e08447254c8c08a3a82b7024c1e44157800a21940ab815b02ae0ee40b08865049a21b41754157877205844329301060e219c32482eb079210e40be822302ae5c7c12542eba6025774a1088db0d3a080a111c1610bda024c157802502fa006c93b8adf0a923044aea8afb0446217417543b9877205f443281570792024c1df43c982b609821dfc3b92602462c8c04157acde5bd40ab86930d922a5ca16912e8773006c01292770bfa1f421c9c6ab019628aa1c5c8db28421c6438d8b5910be18ea172c2e508ba3da2172c2e505e23d721c2c4311ed108f611e82ef05e2183a11ec811047a0bec7b490dd04ae44520d7c9a11485029e17d82ef22210096432802501260e12012c86502fa11340128c7f035e30bc053932325922fbc4cb821f242644e45c04385804a21942268c7e83ff0df40428384804b11340ff401b891605f2000c01b0002009409fc4052a95006e00d80018716514c1b2813f004a0e2c000945310a2218c418878b0b32107c38a831f0c72194410486fe871714fc09f43719b6e0114622433d8466107a18fc1ef08d610320c5c683083d04fe09f865d004a1f3c41c881722b2218c646818b06371f3c38a94ee8317441c09fc31b19190096012813f06ca514a09fc8650ee614fc0128c8d027e004432e883910061f3418f89ad03160cf216fc8510155009616f868330360b7c341802485bf04fc43282df0a7e3234526981b0a724ddc296823515321c5477c94c106e20df216fc865027e514c7338001106614ac20f82350e2a3be4412413f90ca218c09f838b083e0bcc11a400180020b8c16f438b80f20e2a1c6c4d523ed0e2e432813f10a20abc4318d431a7a2c9c29c93771a760e2c69c984101da0bcc64b438b90c60d9c09f88651a7a214415784a32b3a350c593838b0a724ddc69d913d129a22744a191650bda18fc06480110cba158c69a97bf173218241c687b310021694acf88c0871b20e436b8a628717032415780110e561cdc39e88330a8a27445178d3b227a25344a3889d12d21e043be86ef0ea61a5469c8b990ac65efc69a413f827e0d9ea29853f191904fe1b2813f0a7e606a1b2c14b083d0cf61c7838d20420b9480c431ba1be399a186ccef085a2fd214bc5ef09cd03ce14b80f285e7182c03c80451a790ade15b863a84cf16ac1334037aaa200da16dc28f00b21baa169c04307ce0acc347825e84ff00144c186c9056a097c4028801009a16d213cd247020d02a642880a91b3e13a210dc21b01c21d147cd40a990b62144054842d087221640cb40a9815210b44288a64815321740bb823910b226245808b0930322d0c0548afd2c3e1d2c23488212c562c14b8b847f065e0c14001877c815306542fa842d135611ec1ef84430152257c035848510b221441978989161a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e20b3c6f12d31056e1ef82148023111c7f8800510762184055924502be1f3432d85fd0b2e10b44a089451d0e5cc4b819355115e039c3a9801102b6182c48281671036013c5b78c270bfe19ac16791330a2a07cc063404f903649149bb804f0f9a196c3f887c70e2e262c37e81a282cf2dc460f93cf109a0af41cb415b800a25049aa8e87128a4ddc24e924502be1f3421685b302b62dc45f38c1f122a46f461a415b8b6620ec43080ab248a4ddc02787cd0cb617f440d91590e56056c3f8871713161bf449b415b928e25a44a0935523e2111c2168afd16de0d0c3c093292b4d0046123801113f6269c4ff40f7800a03dc0c0800501ee10b40b38c0703aa173c0e6815b035a07642669355128244f45ff818303fd076600281ad01ee10b40b38c07039a056c0ea85cf2f9637c40738bfd0e7210bc2078c02835b001407b842d02ce301c0e6815b0fce11140ea85cf16d614842fa819907be2c5423581ef180a51ac1ac83c111ce239490989930359073600280f703aa11940e681d90466109c03c8363134e0f2c17f847e83b3001494c41cd800a119407b842d03aa16ec0e68c0503b2109c03c83632542277cae796b90ec608d40bf91d283b303dc21681cd041e30120e6c42f01ed060620a830c82cf03dc21687ed02ce2ff44288c0503025c143a5800503aa216468180f73116173a0c0c8510399059e00287ed01ee10b4b87885103b2301207bc0f710a2059a0b2c0050c1220842368165030a0da40bf8e19135103de00281d50616323c2e78bf70c8a341c9fb8cef01ee2e3c0c0923d043d0246739836d035611943fd87f10c12088c11387ad01223c7a113c00504523ccc43842238356206c15687ac8303001468381d50616323c2e7845f19c905ee30481ab23f61fc42328da90ff605ec0c096330f5a1894259822881ef00145fb81d50b9e0c2c07b822310a21fb4682970f1275088e0029243128245ec64792af087606e40f085b70b9610cc66c9207122247ac4dd95b282cf001423340f7800a0fdc0028cfd046233e45fb81d50616323c2e79243128a22bc4a188b30c8a07841118b1b032a340c1138cfb047a03dca9197d902be059c67f97df19b103de002806b03aa340c1858c8f17ee173c921894122f64cf4073894712d2250c8b281b9046603240a6832f01ee33fc32582fb280d03de00282330bfa196448e833d049e14dc9bb80f6847b00142fa864526f633a40e1849d19fe057cc484227800a490c4a189190c8a089c67e4231800a07541858c8f17ee173c9218943123219140f0822316361604681857919f6089e2828d448447065490093e8843f10cc66c41d590c600140ea842d087234120eac86303a9083e90281ff884e2fc20ecc41906190756002955717ed0736002830d0962234c5fb403f807e010c4c141cb800a124462841b5800a0dc2037c00508ee01bc427419f800a08cc190417d800a3902094c005025221e44644171800a05c20b2c7ed136105862fc8a0f0b06052409e903682bb111c45a848482b700145f9842d19c9055e0028c47008a18720aac2e7075d04fe00286d881e700140ea40dd84124e82042c4412f265b9202ecc412a7631e2012c05901e5006e012801b0da609743e78005004a1b4c00d825d10e2001420d805c804b514c4c188330d65006e0028f5500360e7c1298025145a20cc9a28871103e0214065c0050695024e002823506e50216002841b23121bd49e4823306e501ce03682f11fce1ddc7f2406d902214f47e94067800a32fc2178c4e804b001400d86d30836009441a887100bb4aec1a54025800a006c3ea82530da6106c012887128421ff440092bb149e21ec46785490626130c27b82c6804b1f3c00dcf55260262447aa93010036009432e944b00861b4c20d88330ce61f044b9809c804b0014a25800d0da61f7c34e869b0fd60b542a98871062e5c1200dca2d1066400cc4896ee800b006c002886f004a021404980dd15be101c93b886502ae01cc43694210af215248c289530daa1f54889893d00b90016436800480333fa41788fd6800b021409f8953097a21bc012809301ba2b7c203815700e600640be800525d64ff4941831504fe0c5c4ec895902b900160be886f004a00140658093010a04fc4a980dd15be101c93b886500e621740aa8147026a056c0ae85d300ce24743f1806c82bb1584558415b810a254c25e8093062e1f8c11e415590de021404981570d92056c12f413f812601cc437808502ae0d4c01280dd080e090c168813f0d0e0554411805c82ab0214121887e827f01cc0a39844812701cc0a0817c810b21bc039834d044600940658093010a04fc01280cb0126021440d836900e600644c192812caa09241d2408582fa01cc35d81550492172404281b482ab055401280cb01261acc12483a682ab055403940cb80e61164bf24093804a115c42e809302fa01cc12481ff0d75024e049886504c1024e03980190126032c0ae8be08197024c039801901962e545b68ba112ce21945cf40cb804a01cc00c809302aa092493b80cb1812057621c886504f9032e18380730032102460e80cb10ca17f413e80f729b610e435540f7acb21a2a049c09310ca0f22039c86f00e502b634891b680e703dc4328073004a02b471b834708ae05f4124886d080e129c34590030e3a0b3c38289550582) (q (ReplayFast.packedGroup 6 0x12821dcc79704e905360a683b8877f137c18a83b982320022095c12b19590d3e3c886c311bd0af698580e3078a1d143ad8a59106244ca0bbc80f222905a62c0804e82bb0d4c0a1835302963e6203cc4e1009d00460b4804e8013004403c885b001101e653e886300230af4004842d14ce0044038c86100cd004615e8009085a2c245878071077222d42238235069e26ac03c89c5002203dc57c92b502ba2bf41f4817b02ed01e611a83b9069e0af4004842d161e2c242cf863f0bda505457e8da9153605dc24c807880e30d3c15e8009085a2c3c58483bf00f201c44e2846b06da039cc2092e2877f0af42138008869f0efc15e841500110af621582bd10a210e41a7442b885a214453342f793660dd2033c06704fe0b7c21c83cc80cf02ac216885100cd086e5bb842d05ed0016002821a8637001418d4423800a18e20f5c00503d51076002877885e700141794145800a05120c7c005031d10660028598847f001411f4197800a065a170c00505c1105e00288c8876f00141db440f800a46e2205c0050c291026002874c880f00142274405800a128a201c005118d0616002818487f700143d343f7800a16ba004c00500110d5e002835686ff00141bf4189800a06221f9c0050c150fb60028de487d7001428343e7800a1e3a1f0c00509a50f6e002873e87b3001454540fb800a03ea1eac0050c390f460028b18879f001438642cb800a0b2a1e6c005197d0f2e00290908793001491741e9800a07a21e1c005193d0f0600288f2877f00145f343b9800a2d0a1d9c00514150ec60029146873300143274393800a426a1bec00516890dd60028398841b00141064371800a276a1b6c0050b0d0dae002976e86c70014b2842d7800a0b5a11ac00504690d660028a0286a70014ace4233800a08ca117c005045d0d460028d74869f00145a7434d800a31221a5c0051b950d1e0028dd8867b00146b74323800a374a186c0051bb90c2e0028dd6860f00146e342f7800a2eda176c00517810b9e0028bbc859b001462642c3800a3082160c005188d0af60028b00855b00145b942a3800a314214ec00518a509fe0028c4e84fb001468f4275800a21c2139c00517c909b60028c9684cf00146a14261800a375212ec0051b29095e42382c301ed09261b586f4847b28fc270848884730014119810684631814b6142279f3641647a2909904ae4272111c09f009d087e00288f308f20f6a0ffd3ff2e7107ceb08833501ed0756ab394f32e7106d642d80a8835f187c07040a981de214405484230395066e002910b0a8504162138078815303bc054885b10a2072a054c005020a066c0d7810510b60014054842f189906be08281af01de0014c1f8c4d000a20a427441af800a04140cdc85b092904160028045035e066c077846f0a521d2c3218045009e19d44a0891f020a489c0da4105800a039c0829325189106d6002804f08de14a4321804516be2dcc61081b522c203da0dac829079a04fa0d7c0050ce212d40028045033730cc077c42f082a00142168851188260640c2813e809f03bc027842d03fe3172057c0af2271060e38381ae821710fc28840ef8216013c2168c6110b607540cd8c5f036a1fb4b87970501de060a0dac21f0337013c216810b10a23182085c04f021610b420a8c3482170014085804f085a109c305410b800a07cc027842d04462dd40858b31036a07542048a9b1845042e0f98863009e10b41118b750216477461183df03aa07fc2fa819b18b9088e085922b03e616cc43180051662013c2168c59021607542f6863f282a36a461141f383e6013a10fc04f085a29ec62f41cd901248c2085c10b036b013c216842f10c6317a085c04f085a06d461a81ff18ba07540e68c23043e088c5ba810b06a1088e027842d03fe31740ea8df12f96060c0738738843f0014027842d039a308c0ea845f16610736002804f085a06d461a81ff18ba07540e68b310466329c91e80f70c160f8c19f815c839b013c0ff9519039906d620a804e812311dc767404f809e218c11c404f800a2a840488d6b043e013a048c005044e36f40da8b3103aa31140488871258e362454d8222844f0ec4118804e812300143f881d5188a06d459881e10c8a2a8443088591b7636f4a9e92c7087636240278ca70c1248f41138d3501221ee46da417b994e05ea027c005188a06d45988239009e36240ea8005258e21446de404f800a2ed40ea85f5036a2cc46228645047a36f4a0a8d6b047206545508a9b1a6a546ca1a8cf9009e09b46da423d90a208e60028c45087236ea118c0051ad60014622885108e636ec21b8d3523de0f0a113c0051ce1087e002822722f606d46228b312276087c6de4227800a25040ea8c45227a36d425d8223886634d210fc0050fda06d46228b3127363624b878851030636ec3ab8b0302ca595a107c7a32cd907fe43081f3885a10bc62f41d9888a0f7c0cc88e283ab00146db842d18b507360d9842d030631740ea8941039a318423a81d9186a07bc47f934e83b310b40c18c5d03aa25040e68c610832214462f41d5885a316c0ea8c3503b2106462f41d9885a317421681d5186a44f462c8a070cde060c4288c61125e204c3f28c5512c2105a0ead13d18b20f3c27641cd885a47c4bb0987d01ce489c61a41adabe218240d5919a830700145304181800a) (ReplayFast.packedGroup 6 0x310491f808508262cf407b83f30db62e02063c2a3185e111408a802d031222e49aa9827264605ac49688f7170203dc242816f0ad615941eb804f07e65544552964118f2009c50c876302720b3c07080c682ab0174094c85b18fd02662b5804e80bb0174027950f128245ec04c81b507860a8c0948c2f243a5c446204129854602643b6961f14d10266338827480bb158c26783cd05460d0c0c48c6900ba2e0404c83ed02520f7c1f483e5185e03dc1f987f90c0a5f5c3878fa525261ecc3e28c79129e1a340af81bb26e627e4a768a8082535ce44a688fd05460d0c2428129185e110c2a683c282532e04338811505461fe41b5970f0786042c62040998ce220ec13a405d879a31a4b9c867105460d0c13a894d11fa25048bd82a3094a1db41e1805d090a10ec21f852918810176267876d146200b415181892f2a0174051809901ee009c1f1920302f20fca02ec4a5078600b415193a522d25c3c0c991db188100b602e8c2f02aa0fb401683c30252117c63f412990d604a2016c05d185e05541f6802d0546088463f81591882104c96483f3132e484c89e97392a1e31e4634984f009d0566016822118fe0874004805d185e05541f682a3031237c4be583c901ce1d240ac8941227a5ce4a878c7918d2013c4f891ca82b35f2c073846b088a247c8f891e90c2e24d4027833702b104a634181288273062428a850d004e31a49288fea8253055413a405d805a0174004822b18fe05541f682a3043a0f0c4d18c41247a06ba02ec7f1005a182402e804f03560a8c08a83d1025204e463f82352a1e253444e84712ece0f4c07b919b281e18cc128413982520f24016815507da0a8c11083c3304621ac6414129822a0a8c09480f708120cc2094c129054605541f6802d04420f0c2238139247a119465d83f28253045402e804f02aa0fb401682a318fe08d42f9950f128225144a691f125a2227409480f7281e01dc0739227188248fc22088410b8e38440b384e5164a320c2b3964282530454bb3823480bb00b409483c302aa0fb40ad8009045631fc0de8b25247a01720dec2a3035f109c1f9415b854605541f681290786045411a886b079a608c2b583c8825300b4110866f0c0e06ac0aa82a30fe2056c1f981af0bd611c41e98129244e5892094c60706120c5413a85770f2e13c40948a2c835f1fc401681ab0c6611c49778af307a60c540eb415b805a0624271415582aa30bc01682a3066211cc0d587f907a6182457994c701ee48f4410836f07e63c0cb49846f07c612fc5ea41558546055407783c282b35b9424280f707ae28241f9415590b631fc01682a3031207ec11a815322f648746208165027d054e4a097392a1e31a4090c579009d03d63f685692e1e31a40ff8c40805b0a8c53480f5078600b46178b810546048463f818102a60fb40c2813e82a717d4330819905461f9c0ad8339190615cc2c083c9009e132433d894123e229dc499412183de0894004833710b60fb459e81cd03b103d60168c2f17020a8c0fd823310b60fb443583cd0672609a016cb810272054c09083c3045e00b442d83ec805b0a8c08a886b079a04bc5128a21088e0554b6392d703ca079c19c97ff0c3612143a98057068203d4016887682ab0a8c223812f22f623dc19c84848243054c09c82a3044a489c0f7800901ce546447f83c907da21ac1e687532ec222644b2834302421df20a9c139046648e40c0413994d20a8a097c3e907ca03dcb0883f2825b4a4c63c4109825e0b44546410185de0bd485c4079aefa149a025c09d0452092200fc01f28a60504656401fa8a6007c03c8c8c803f012c3348c8d28a61a8434c801f0e3206f434885470212463ca658153019604fc18f8101072a0e92080c3290aca044a025cc8d28a6012c3508699003e1c640de823f012209d203cc04b0d421a6400f874480971a843528699035d011e16480f705520ff414d82991ea1004e4c18c8d002623c405d81390391004e4c18013191a02ec025853901c5004e24880cb06ea004c023815905ee1ffc03c404780260dd424880cb191a260c05d8411020209d41d78047238e05940aa407980d611e4214812d00f1040623c81010b02121a009c01306ea3a8c4c1849514fe0dd41d7401386ea32344c180bb00251256115810686eb01ac23c84950922125c400812c85ef09d417b81ea847307bc0f5412d8196323412b947f025a15d42bc831504ea0dd40f5412d991a260c05d80e1238e038cc2b812d0afe16547778238892f11e424a89830b0215dc0704495809e1384400842889231f3c2488c8d130602ec3ae4491991a260c05d848b86ba1f3c9484487809e138421444818e5e564209cc139020d11e6a9a82f108f111ee2ec80331d9111e6a9a82e921a509ce1e1843904e50ab6156843905d911d6229804e806f025c01b446f862e0c4c76744698be617442708cb888cf384c17788ca88c7016402b8e5887371d9c1cd445989ba146c22c427b817609ea118c95300a21b5415d94c9107220641188a5e88bb052c127445b8a02013a1a5c34b085a31ba13dc27b06ba09d20c6c39d031903ee18e80fb0466053222cc8810e21115e262826288ab1b3c38e82d501ca003416b8262889f1c74428921a889b1b0c3c985790e85098619b833b04c110f632e835d107110de2bb804e8857045407043c58302))) (q (ReplayFast.packedGroup 6 0x318c32b8c7518964c7c036886107b101b631e8679128e25a439883392c3201b42e840698cb619740168c630cae18f4119806918ea312c33c894712d221840338731067258643c0806d8e961bbc41b814b00d901a632d8b5b0cae18f421683230cf2250421083a30866164c32d885102760d1c9aa833c805b20d40a580118cb6197441b8983274e092a003c06922ce201a002c011085a00140e583c3061a00b41f68007002210b4002830d0c8a062401683ed03960f0c9fb825d00c604fa066c56f009d031e48c8d4480bb15a4004400788be0d42002c007079215c400383c90aca1a0c0048011085a0c1c067886b0009001e43583cd000e00b609f8011085a0624016805d06a211cc06381ab0b7a05b43e98a04818f0044216805d06a200b442d830d05da10b45068a0525261ecc078830a80bb216c008842d00ba002442c819680bb216c008842d03960f0c016830d0312017417692af0fda181421d844904ba14a43fb92bb0eca1184b64405d802210b442d830d0c8a01748bd96fa80d72164033405d90b6004421681cb078606249cd816504b900b642c8011085a013c016805d06a211cc008842d009e00b402e83510ff20f3442d830d0c8a17cc33b894525a219b40c48197001215a41e480c70ab218c40d682ed1c7601ac07b40c7809e00b442d8011085a065c004805d06a20f34008842d10b60c34322874b031201ac07b833506a901ae1a482710305017628d8011085a216c18686450be619dc4a0891f22f6072c1e181e1031206849cd92f5134a097421d80e7032e2794294800907921d2c77d861124da0ef495d8165096e0bb4a188360805b0044216885b061a013c32285f30cee25048bd81cb07860784016835127364bd412e843b0a521d2c3b6840a805b004494482ca800f004402e83eb00220fb40168009085a0d442aa83c30312001c12e82e103c64b242258995124a01ac063982b0db60c2c2ba80f7009e0ec414b40c787da004421682ed113e02162ba804e80d71d4c2168399060e4bec2df8b90800f00442168351002210b41f6802d001215541e191cd05da1d4c2028007063e2024abd889f132a013c4b495670aea0c1a003c011001203342aa83c308d61d4c003914d15320c0c18e8fd4800f0b3c0088009019a10b42aa83c3239a0bb40cc846b03de1f9c3a981890706001cabd889f132a013c44d896913860494ab3877f01ce01ac18386ef1cba4d3a003c0110012033421691cd05da198c306861302ea0c1c2ba804f09925efc2fb800680bb00441658011005a00241f6875300ba07cc06696132f3a0f0a016c3ed0ea60044216802d0456089417683c303ba395c12e835103120174031d58f0212269a02ec3eb002100b61f680110ee2152c216808506a25fe41e1857b07320c1c01682ed00c6065428281e10ea645c42fb8927124622fc2e093df107a1992016c011085a5fe42bd860129be4a1402e809f005a07a2042c3ed002210b404282ed0af60c1c06380df087615fc9c3804e818f0044216857b060e0fb41e1977300c502161f6875300220214ba28e570785021621682e1113e018e2bf804e80bb15ec6d492850afe00b63298160802300b41518063078600441f68415018d004602e801110d631fa008c2a3002230bc0428b8107be17d410a80ef066e0022077c2a300c603bc1e140858546018c1e18011185e00b49158c412592104c4cb83f3242644f476a8c7880c70044617802d03f6018c1f693551282021463f8551227a31e476a813e810b21ac02e406390b20172008c05d00220a8c016820e802302141e1805d005a310442c83ed10d631fca9d8c7900222e040d5927902e10046151805d010a0f0c620885907da21ac63f93f70c8231a4a9d8c791d0e2504455819508260fcc031940b002203da042c02d00ba0a8c23887a308fd018e02e886b18fe44f4385812c80bb00b4042800901ea30bc02e97f90785017607a8c2f010a002402e83c9079a018c1f68753005a0a8cb838965021603dc19f97ff07d22e040d59275195e013a085c05d07920f3403183ed054600b4042800901ea30bc1a4847f04ea1194bcc8c4103ba2e0207ac085001201741e483cd00c60fb43a982a3032226548f8896902a631fc2bd961918d103be01697450661021603183ed00ba0f241e6802d05460624c1183c3010a30bc0e2929717020f741eb80f707e61824535408580ba0f241e682a300c60fb4c1183c306861d4c01691dd188211042389455212a0c44839406380c602141e1406380ba0f240318009054603bc61787f910b631fc77f8557087e1d2cb828c4081df0a8c2218eff0251018e15183cd005a216c63f80850786018c617844302a645ec9cd913f1882077c410846d081a07f419c907280c70a8c02e885b18fe02141e180631882587c4dd81ae80c711cc01682a3087e042c74a8b81035618249428e0b0ff6018a063d8191881021607782a280bb0174004808510b631fc151854d0eda0f0c07a8c2f2c3e0cc2042c05d001215c413a405d879a0a8c1a1805d18fe05541f68085025e031c5c0412f805a33c41e182a30662111c232812f210d031e151815507da00b41e6834300ba31fc0428cf1078604540c4817b005a180c2b28c6903560a8c6208e871252384493c91d318f2057ca1c8098810b0fb401682a3031230bc06383c3301e) (q (ReplayFast.packedGroup 6 0x9541f0402d809e0cbc008858f00ce0d2407b825f0de21b4c0ae915905f603ccbaf96fc800f19ac00880590a1a158c2b28569000e0c1417f830106065cbc2b085e50bb2135403684f90eaa00b4046805b13c1023602c873d0b4e2074041c76305f100b602c837f0e7a169c016881c80db15a41a985650a1a0044006835d3086213c036802d06e20b1444a809706ad00b602c802c80db00341ae80590022430c016c1a50b5620cc3d840078ad20d4c2b2850d0022000401a802d00da001c00790c300a2094c026810507c23be411a81d31066058c040d0171396164a003c569000201b42868011000e4c04a1f8548800f15a41a98001057600b404182b1006a143402c866b04aa020440e8763021e1f3c0034081800215a41a9825500b2159415d802d00da020c15880350ac6013c0088081308621443e7808d1072068c49b830f0a6e1fac211869509b20604075408dae5e01643e7883909ea1cdc0138a5f0ba628c2041c7ef0719020602c85a709aa1dac9b98d0b0a5d01b601a83530a1a0164335801128561bdc05c804927a6206c1f08255103a1dac3db4069aa6e051202dc231230a1f6c98040598486091c000404594a22042017c3850862123a012c08105de0bec88a40118cae19743118011019220dc01289831cce11743d180ee804b0094017814b019d00be41a8011004a00b417d883705de195c32d865d0f4600bc37786c905762d8412f804d00ce1e044b6921305fa571c3da821b227a034c5be402f804a1e8c0338025106e004401682fb0cb619749d380c9005e03dc8cb92f1009d00be9d382830562089a016c14905720d4a012c65b0cba4e9c00888370cae009441a8019028e032425040258022032441b88350cb619749d3882900560094250402b85de0bec88d9115019228b4125902b03ee1ef46259101082a30ec61683f908fa029a012c8610c4a189c32e865b0cae004441b80c9106a00940338115274e0bec1779115070a00ac21680d302ae0f5463182330bda06e461685d10556020a015c0110192195c41b883505de0bec88d865b091a440431286270cba009409a900101620e1402b886100ce04549d391150d7a18f44148c2d005a31d462596df005500b603381150d7a004417d82ef0cae197441485a1005a127c027856f00560b340ea8851079500ae3d283890056016c0178888805b0f5406a84e10ba1009606482ef070a0bec9d3800906fa0fdcc0880d1022e109c20a824b182230dc83c9001041a3b1200cc0c906fa604412583e709410046008865d01c20504bc688370cba09e40ce40118cae196c32e801100320d4c012883713fa0dfc9d382b9015d009632e86570032004431386230f46162c08895ad061e066a00cc011004a195c32d865d0c7a1e8c033801918960b04166913d0e62250c48c852515b61414027856f06990066008832f00da00443d180670cae196c32e83cf0e62318c00887a300ce196c32e863d0bda011441b883502be00b483293a7049d004601286570cb6197441b8983106a4e9c00c808110c2019c0088fd3079e1cc40ab83db0582039c631401180b2196c32e80250cae18f4178806918960b041668011227a013c4a1856f12324afc1a64069906e016404680690941023641b865d0cb6195c0128983274e0204430805900ce0cd407b8835003218f42d085a3008a23ac1c94045808a44f48af895112860f6c30c80c681033f3c1788fe280b3002401286570cb6197441b883513060f1400c93a710c2163c07882f100b203dc04084ff011a564c7e8868f1f960a547d9884d05010206303939324921b2412f817f082d01667e7860709ba06e414180a31e5a4e4c01882b51f96105c0e38fb307220e7402c8fc901020ed424d40f18cb6197441b8983274e20d400c86571fa63f8c19d826104fe258c53880e78bda168c8af40df8866312a012c8610cba0094070865701be002419b8837078a3f4c516863d0c4e188c2c583cf2f863e4407382350f3656b206fc8370cba009407086570c46037c3d18e6701df162c18183052b59037e01280cf86a6197432b865b274e0ae44fe80af86a620d48ec4025804a050c0128837085a033c32e9247015d033e00981ae815f05040ce402590c20092008d3bd12d6057c3d98010804b195c32e8067067200941e7806d815e20dc0a58fd2804b019c32d865d00da009463180690e6202be41b8f9a80db019c3138eb9085a033c19c865d0c4e3e4441b81371f36085c1098731087606cc10d80af184900962f68339085a196c32e862700da00947c88837106a10541278f9b274e1cc48328c37031a120a012c5ed00da06e419c842d0cb619747c88837106a109c0a4824f30163e6c1f98f27274e0bfc39890651f2e3e341ce802501663e62036c42d0cae197431e806d04660f6c213841507e630dc06f8c25282a214463540df8cba0ecc4ef40cf80d244f44a288af0bda00b40af865d0c4e0874430806700da086ca1e835f184901a6016815f0cae196c31e862700d231d46258679128a22bc067821d0f6a4c7ca1e835f1851033e32b863d0cb600b40af806918ea19e44a3896912862464625865d18c620d411981cf10c2019c398833900da148c3c085f3093a1bbc8cb804e80d310b419180452eb22d6a016c6570cb600b403480cf085a011419140cf80d2087432d865d005a) (ReplayFast.packedGroup 6 0xee0018cac8047000c01184a0805b0284ac9402390c6000c01685a900460dca016c0030f05008e38e8059005a1b3c00180110102206c04d814d077e03fc18c802301ee24c4a6183690fc6074cac78793089a06dc4bf4023810200b400180111036026c1df871d0d9e106c1638793007614ac00d89d1004621fa04dc2cf0d9e106c02195930ede50644e6876306d21bfca7e85730a310206008806d9062039202cc02d0d9e000c20d80110cde040cba297f9029a0b4c75f80432b26360c4c680650bba179c2f487870dda1d7c193402d80060c82011d3530f61003e1df8256800f14dc8cf40038f46003c001800702860202007c00f0046000c003886302661632001c00f004600b41a98003057600040708e66800700b40078023000e000c02c858b0d06602a02cc02d06a6008c00780031cce0ae4008857500b2181c20b8f55107208c488640598302602a001c02d06a6003c01180112f1a0b7428d80010aea0ae4158800307a2060437b9143105e1a52001c0030ccd00b60078023028604ca007c02d001e15e4007806d004600b400090a706a60aec30285370e6e0164bb489b723b1003e04d8349001d00d60548064801f003c03380ad009e008c016800101ee5614378984c801f02b40368023005a000439e82bb0d4e5b8c09b832d0576292412f800f00161a1449882d7214e00d4418897f0166074c1e380a6815b052c04dc0070103218c2c6406d804600b4000803507c214ac77c806d0296218c11a406d804600b4000948b26025774082943f002220cca5a8080805b00b40369301214e530c04d883323b1026e00388630b0901b60168881004601b4129835301ee019c056804f244a026a056c02d00da094c1a9804d00a2003c006800b0d9e00d4853802302961f3caec88810b4e00443a182d7231a51640e992a5232e1ffc27780a72ff2018c56240a7823e0c7c0db406d90c601b204bc20704120702036c0070b1600b436780f880d30124a4582d72d0900b68e480070046218c1b2858a804701a4016835300461c7417f8305048e001c431858d0b161cf44e895b9048e1c7439e89d1077646ea029c66f06da066c02985b880d300b41a9800710c63322029c5dd1cb500b643183010046052c1348149005a0d2407b80670e3a1cac18182ff060a091c003832f00220a8437791c5089a20c441987810a56013c428880512ca25b48bd891f23e2484c48980531c32076c8a792850bc6061c03682fd020a0fcc1368267227609f2029c3972a1e03cc1a584c91c760fec5eb82e72552329478b402d8692008c008803529fa1b3ca61807905ae14ac9a988332549008e03480230286454a011c06906060c14029800906a60ae415d802310aa02ac34182870ec23d1408b8f9a804701a4029835305760ae401a8007005a16342c5824700221524886947f0c52143c0118838805b014c182806906a60ae415d82df000e163414182ff00a208c4279808d1eaa105c0c0802c80a701a41a4803506060c0418280070296218c4a98011012e292441c924122b20d748868217001a161412f86050d9245b41e08052812f004440a9691109e20e48c585d50bd2179436984a70432456c12f851d01866152034c2ff00d2025c1a48149053e03da04bc06906060c04123800706a61dd42c6837f06ae0db450483e080d30bfc00380bb14a6050c1a988630b1a1c3c162402d805a0bec7a290132106422c82c8387023500b61438f9a800f001c0a18096800f025c1a480f700ce001c0168069110215bc912809700ce0d2407b802d0ade013c04dc6f102ba0b8c0a5906880d315bc02786f100d100b604b834901ee019c016800d000e0bfc2b7804f0de2029c04d815d29fa010c17d90e322460a4c7b9409b800e00b40068097069215bc053806701ee013c37882ff0292026a053c35d002202b48e289d68137052c7a14097805a001c1a980e110c6163c267809b014e025c18282ff06020c0c56e97630c6e066c1bf91c50589029e1a9809b00a20aec2294097800e218c0708e6708325164418831f06360f82016c097000e00b405388630b1d029e0278067069203dc37880a7110248948e494d9046d029e0a180699cce01a442940978ade00b400380e1012e5164053856b083220c4419831f06361b1c17940a7800e025caec84cf0cd6004401a86cf0f0e1d0c8c697630222043c4198456812f001c0708353005a399c12182b105720aec2b580970462016cbb5876b1a15025e73380838f9e512a016c0070cd60044123830506020c0c3aa802d0c5e18d42539685010620e404680970ade15ac1bf409780225a1441c808d04ca093a046c39f2895020e008866b005a18d4003862f2d0a0c0425385130c6e091c18183050eaa53f4af188df069e1b340418097014e013c046806706921bc407b40a789ba15bc2b5892b00120d4c11a82832282275405a8c6301a23e2c7cf8f9707363df204bc303060a001c016834f29fa004433586350c5e5a1412383010eaa025c2b7856b046a09aa04bc007005a18bc31a94fd069e0044335968504ca09aa046c8630701020e2ad802d86060c0417f8305048e19ac00885610bb2135c016883100db020c31d402d800e5e341818305005a1174003978d0eea56b2016c3050606158426784d50ba6001c00891870f1a0804431802c80b7004441c91590b4e)))) (q (q (ReplayFast.packedGroup 6 0x163c2c584cf0cd6023c51680111296008c40a876d014e18ea011c017000e0024001886102321a0c2c78243002201944e8976d26021f3c34a8180802f001c070853f00460b5c00b80070006004451e8029105e279a014c861000e00240088839102a00a419d80aa8053004441c8817103201241218029009e02a425686bf232d00a629c80111072205c40c801700060b94121817709c2210c43f95368047090ca4593f5299e2a44347805a802f001c8a9400b81c2001e430803b0056001c36180031052002c00b9453045a097c4a9893106f600a4244883316c6080c35e87bf12f2242425484590955005e01d802b0006004400b81bf1c4201b440d8023005600ec0018017000e1b0c38e8743001600b42268710805b38840df86e30dba0cac1ff86fe804704d401140178056001c361871d0e86002c001803b0836008c92480790ad2266439492a30dc604d4195857b07f2006c952400b800600ec20d802b000e1b0c0168ebf00161c740188263002e005412682d4806300ac016800b29fa20cc003802300060044006804d0ad204d438e82d529fa0ad475f86c30af614ac227841d254609dc9d4832b0bc60ffc2004017805600b400594fd0e3a20c40038ebf056a019c141803b0046000c2bd857900fa14ac00b804f0372000c0038ebf007600ac3618263006a0b5c20d86ef0e560454008804b0a4e115407980c300e6119c01e84630be61744018807b05de221c7268ad91c65012e1678059004d00d638e80c105160c641b482d4802f106c11980fb083a025c037400b805620cc003802d1d7e00ec01180030022218c00580170466015c03f40178056000c01d841b005a20c400b800b006a217c5ac8833000e004456680550406012c129810501be164a025c6c304c61bf4025405580a21d8c2a04035809a280437a400b800e1c3c003802d056a218c011800300763afc01a8233010e06a456681b900561b0c005826300aa005c4198b63147e217c5ac8283083604548c284890d7a00c403d88891206161428d87370956080c0e886df1331005e4318007005a3afc15a8023012a005c119803581fa355c0d880352ac5005e00b8015000600ec42f8b59005620c40118011043a021c0fa863b0dfe525a04ac02d000e3afc1f0825310c603cc001803b147e0ad403386ef00561cac011811500fe08cc0dc8acd0e1e013c8c2950f08d212244a382ef006225a434482db0ef501fe001803b10be2d640158831000e106c36180230022025c8c686ff0e85012e3b1918d0095015e028804d296a080c52287b4805b000c0118147057e00ac01d800328a6388400881bf1062039400386c30e3a1d0c20d86e3013a14ac9a9887c800f008c0a0802b0046000c003945329e21c74016804f028e1e5c03e80338066138402b824480fb1b3429b874280af0ba41778f28806704042848fce805b001c00180470006001c008802b1062025404f886328a638840df80e528a6067c23583b6800f00ac367807d005a01f42c0802b106602c403e86cf0046000c41481350af21e1ca7e8a3f000e1224018834516c61ac426e811500ce0ddc12080570b22013410189b9120e242c4bb888f00fe0a0c116837b0f7d001e01580030af253f45ac803300221b3c3a1918d0f0e106c0118051000e4c0446e85b3081e132a058c57f00fb00ac36780030836008c41980b110c6051c3cb885101661cdc03e841c8167013c8c394fd0479025e10280968163218c0158003068a1c7441986cf0836008c058803500fa08ca058c02b00060d14057c79729f902b6367871d29fa03143c282b680e7000c0088489018a20c4442863b05de391a032c3710df6169a015c0650b02000c01d80ad00ca00ac4c180231492019c26e89831eaa28b414180a1005e04d4057807305de0bac17d902b20024a3c443888b232623b4a9590dd06261144616847d03760e3c1f740af945a0c5c16340ad900200aa032c0030076260c01580650046013c8c38025015a200402240a78a3a21ea015c065000600ec51689830822008c008883906ba003405380250056013c05680450d92169c37e825e815b13840a3802e8057000c01d8a2d002220e41ae800d102e20648ac8983082202a401583e081531b24356825e8057000c011803b145a49040088839102a0d7400686050822260c03280a70c5620a44ec84d10b4e09544ec85e5130602a42b7808f0b02019c372893f005601ca054c5fb0401029e40b881900061b5426089530b4e1ab405096f280cb000c01d8a2d1306008c00880a71072456440a910d0f3215e4032857b230a16cc11940a7800615f42bd801a80770504011c0030076008c0ce40699eaa1fc48de8605127d008e01d802300d2000c13c4069807601a401180d7091600ec001819c80d3008c00180d90076035c05380690879029e01d8003002232342eb809ba2b20f82034d44b020d016616b859d03e210041b4403b804604f4430802300d2026c923871d00762c8c02780030e861b0c02c406980d2026e29f802280d301a4011800301c6012465640698046000c00680d70f2e0af401180d70f2e02e405b80bd0022522c36782d729f61e1c8c6886308f500ee034803b0e3a1132034c023013600ee41880230a7e004401d803300d1026e29f8003248e011a02ccf3f00b20ba479b84e1208d016682482e920ed) (q (ReplayFast.packedGroup 6 0x54dc0a6406985060c54034406180aa3afc013405580aa0a0c0344055804e041c38e879100a9009e141898100c2029483b907105563cf401380c301831b3cac940a5850603044c080a5054e56141778f98814b0a0c4c080c12b0a0bbc7c9406180c2415c844829120a9018683b86af20e1009e4c080430506018405295930d9e010c030841105a61284034825b062602ec97c80268187030483b907105563cf404084a081830bc484582a7213902f607688a126de5dd204bc09700cd02de4358066816b190c09140b38f46019a058c001015f10bc00240ad822a6022055c115272d02a608a80da814b045405240a7822a162a051c1150225028608a8234813f04540c0409d822a0d4a004c1210011026e0668008812f05a400440318062002204ac2230011024e2be8008811b15ec004408b82820022044c14b0011021e09880088107051c0044081827a002203fc103001101f61a4800880f70874004407980020e2a039c64d0c8d01be000827280db0004156406982560dca032c64125d1016eb2f86b680b3000434540578002054202ac0012435014e0008740809f000409f404d8002032a025c0010d2d00f600090028077158c02740358ada013a018c0a1009d00b637d804e80571c0c02740238c0a013a00cc0010872001200bc70f009d0046027857f0011003e405800b80020012003d07b1e8e04747ce4003874e27541d740018006001c005800f002e000c005800f130600444a986d5000200fc5668172802f218c1e240118016000c0078a2d1306000401f8411000e004400b910d0a924f5c41c887b28961b4c373825f006e08bc25040178002000c005800f130600fc003801704be0064051802907890066003886310c2163a00bc00b0006003c51689830002001c00886d310720d7400b87d7159a469200bc00b0006003c4c186d3002e0954003800901ee0ccc0058003001e28b4008883906ba0004bc189831d7e0114431884d185a006416982951f65005e00580110135003e0008003001600fc0038a4710c60044005885110c2000c000800700123afc007883922b2205c13d83a1002e02ac426833b043e069c5688a99039e0de421283a905e5005e43188610022002c007883904f6001c00181810339003e0008003001600fc041400b90c6008c00b871d05aa030c006887b001e000c005841b0002001c0088831005a1dbc367825f08aa0b5c01585db029e1cec1c684fc805b06fc4f7402b818600343b7825f05660b5c05640238016000ca2986cf0002010c12f876f10be2d6420d8007002200ac41888330f2e00b427a80270116008a016d18d0dfe53ea015c8310016000c42f8b59000e00b437f81ed005500b63cb800b0006514c36780010086097c159885f16b200443c394fb231a02fc19340178006002c20d80010022206c00b876f00861b3c16b802d002a0b3c42f86f52556145c04696c50e8500b600080170ede010c001800b08361b3c12f8037005a02bc4318003000e000400b876f0086206c005841b0d9e097c01b802d0dce08bc2d482d700221cec29b852b0036012c9a983a926ee5392016c0030016001c011c8630059005e3cb800b0006514c0088007002e008c2c5803108d6044402940318016000c003818e8047002c0018022802f002c0018034801f000c0058001000e1b0c75f81bf28a61c743c987430a5600c4000800b00063afca298e21037e0202005c53f00150006431800f000e0fd4000881b002e001c001801112de32342ef803b0e4e08e431d403b801e005c0018c8d01760004008915910362184003803b191a07ac12b81ef08d60c540cd403b991a0dc43fb846d047209ba000c00f002e001c001803b23060004070403b80260f82007c01710c2001c001898328a61c7401d87430d861b34bb68003002e260ca29871d10c200ec3a186c30d06003a01dc003002e260ca298e21037e00440368003002e260c01ac52b037e001c018cef9031e008e3418320802f00ec0188017000600d4516883110be2d64003885110c2008c29586ff1df20dcc341841d041208142c683ab275201a4211403b8062005c0018035145a20c401187370d9e217c00382433086159401689d10806069c30480dd009a157c2ae8754806300d40018017006100d64318023002e090c43080070006004400d8035007620e41e28819221a2b340d386090daa461427589d130b900ee01a866f000e0024428886101560cec011801700060044418803b0232014c29582090c7622b492f8e38807720c401a866f10a2008c00b80030182149c04481ef140200ec20e820b275100ee2d486fe806b218442880170006008c00d8007001202ac19d851b048600444148235029a16a479e8e8f094241f406083150e6e149c829807d0a564d4c83a887d20de255c11d81a5201241dc37e8930805b06041b940238046218436787430e364e3c0038035005a162c0888adc805b008c00b800310c253f401640358046005c001886129fa00c60038093005b1a0c1b9402b90c6024a011c0170006008c014c6830941008e4288011002e000c516802301820d7441c8861000e0dc43e793012ed9008e00b8861000e002400181190d06008c36486d52ed9008e00b80070006218400481190d06162c51680290c6e2b74391876d004500a600b80070012000c43081190d06) (ReplayFast.packedGroup 6 0x1bbc01e4003800221440694001801600040078007000600ec0274003801a0004007801500de001c001809901aa032406c923326aa18640394003801a0004003800f002a01bc41d801b01ba000c06a80c9006a036400c803f0021001e414883b000d003e007806c80031a0c000400f801e000641d8001000d003e341800d001e20ec01c80d90032009400280170c9a202c9d78991132647c448c8987115e20b400687b30c9a005c00f800f00de065491987dd0c32149428f849d1d4603542f885a300e6070c08b80108073037c012800500c610d4072402590c6007e007806f01be20ec06d8039001600342fa94b7002e202c031971901c9003e03f800d01a2003407780d90fce0004007801f000a037400b864d004901063a58012801315340694003800603ac004402f8012000c01740298012000c014403f817a0022010c021001100f60fc80088037006c004403b80061c4a01bd309001100d64b88008804b4f6c00440178e5a0022003c007001100360018001015e035a004c0030076003406e80b70012035c06d973912862464038899f0009003603880050076005c01a8009001a01b403a80b7013e036c06f80ef00de26fc03182ae802f02dc004800d013e00ec035801f0071003605b801701660024050800308560092004c0b10012003403f806e801b02dc006806b03f600e2012c003000212841b987e1064100360018009016e01c400280db01ae02cc0778733001a4a1404a91fb02be4ef406a927b009d00360018071000a01ac069880b00de035c06d806d00aa44dcb8c800c8013002405980ad0116000c0048097004a014401b40258166020c0128096807701c4057403981a601bc06d845f01b100de36a90b2804b0094033403381d20132017c7712ab100a63b880a6803f603c026401dae1e013200dc77101c5005e6f8804c802b48ac0264013ae0a0132006c0e1009900263cb8066800f1dc413a4003802a14dc02785ad002a005c0018007003e011a003c003002a1b3c026804f002e004c20d92bb0002001421780150026005c00487970772022402b856501c6001a001c04f002a14ec00b80130836002400186cf00860304159879700f2016402b8327064a55c405f8211014613142b2801a8007013c00a852b0a76004c00b8367037e007c38e8797007200f400181bf05ae003402089ed26a60eb2001c2d700020e9c00185ab26a623141f84015809e005c00a80130012007401f804d145a106c16784a10142027c02995510219007616b80170026260c00a8ebf008a00fc0478a2d0836002443580850d02019c37880f7009a095416882cf13a200dc02f40158026005c004804f009a0054014841b019e0294aa880cb014100560098017005e013402780011306106c004825304b203dc03b8437010a0182009c017001214fc00a80bb0152013c0248012802b0004002853f0a72005c004836700920074054804d05ca005402d807d02ee017403384810101007600480170a7e00fc44a8367082200cc05480b9003a0054093889500021a0c0be809f034e070423b86b904ea0b4c1524017811a1e8c033800100120014026842f002e021401d80692b9a251c4b480f11915005e004809d002e013c12a80010f46013412180610012027402780cd0002001421780d9009a1e8c033856501ba012c037846b063e46240f784931012034c44f806c8097000400280ed1ca2039a00bc7a30126012c29f808d0012027400080b50772030c00b80ab0a9a028420f40178fda005c027804d0d964aea061c09f083d02d6049853f011a062a049c08d018e606a046c04d06020c1418187a300ce002404e832f00020014027872f2c2210bc294806704ea034c2b2868301ba520400c8a5c81131a0c1dc4025805e0094270879d00890206000827480fb28b429c800906760b64178806721f2017621b84e10f3a210a019c009015202ec29f819c80130004049806700120234019805d065e02d202ec05d006700cc049807d010203141904081811201f429f8081009e013420887ba8113024c046827480bb03dc019805d004d00ce04480830116017400480c3130653c429b80328187022c049808d0112006c041805d001203cc07a8537018608f207ac0f3000200bc13a84e10fda0094889880681e70d14061804480bb1bbc046805d012600240008067000a01343978069085e54444a389690ef603c63a5971501c502d6000800501ee02d4034405388d607bc75089f4803f1b0c3c8805300b2007a056c013009d017e02f80ac81df477402640eb81a6035c4c280dc806b00d4033405584660152073c85b01a5006600c840681cb00641f940e380320f2a070c01906c5037e00c835881bb00641a640db80320b3206cc0190585035e00c82c081ab006462540d380320a72067c09f01490336b08804c80b711b402d4017802e1a52065c1a706b503266d4804c80ff01fca43804c80c7018c02640c7818e000434187a304e9031e0268185009d02962508797014a0316250837301871b3c02c40a5829a514c18a8055057e03da034c439085e0b32030d2bb04e9015602a8027050601840349537014a3cf41778f26814b0184141802700aa01a4a9b80a520a60bbc7c640a585260a3c8384069850a01a4144828f207d01a602a91ab20a5015601380551d7e009c141805500d2))) (q (ReplayFast.packedGroup 3 0x4422d8029010e020c0194011801a000406980df0dde00b40158037051a1d2c048400b8c1200bc014809500f64e82004c00700020022003c00b000e003e2f2800101a6003c00e80dc801f036c26385e5001a000406997391282247c02092fa8017000407340078002034c42d80070002034c3f6801d005d001e00680db2e72250c48c800101a61fb40018005002e001c03682330bea002c04d80dd00ca1274009874b007a0084377832f004e11d401880f68017000400580d2800f003400180050046036cb9c89431232000406987ed000e002e00e8028800f003400b800101a6025404d80dd00ca1274009845b0e96) (q (ReplayFast.packedGroup 1 0x216c0018007001e0024006800101a600143f680dd01b6002c036890d00220104b394011801a005c06e80db12862464032849d128e25a400080d30046) (ReplayFast.packedGroup 0 0x58800101a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39341 : (runProg 6 (evenMask 217) (s39341,get4 s39341 0) p39341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h30 h64 h78 h87 h92 h104 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3089 124) 128),Z7114,(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R Z4148 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R Z5083 u78 78),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5871,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z165,Z3326,(R Z7345 u16 16),Z165⟩,⟨Z986,Z4484,Z986,Z986⟩,⟨Z1630,(R Z5186 u78 78),Z1630,Z1630⟩,⟨(R u128 (R u104 Z2478 104) 128),Z6226,(R u128 (R u104 Z2478 104) 128),(R u128 (R u104 Z2478 104) 128)⟩⟩,⟨⟨Z333,Z3632,Z7639,Z333⟩,⟨(R u87 Z1176 87),(R Z4758 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1887,Z5377,Z1887,Z1887⟩,⟨(R u124 Z2665 124),Z6518,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨Z1310,(R Z4919 u78 78),Z1310,Z1310⟩,⟨(R u104 Z2094 104),Z5693,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6905,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3147 109),Z7198,(R u65 Z30 65)⟩,⟨Z810,(R Z4181 u78 78),Z810,Z810⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5128 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z186,Z3410,(R Z7392 u16 16),Z186⟩,⟨Z1004,Z4554,Z1004,Z1004⟩,⟨Z1743,Z5248,Z1743,Z1743⟩,⟨(R u113 Z2515 113),(R Z6280 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3682,Z7728,(R (R Z377 u16 16) u40 40)⟩,⟨(R u87 Z1193 87),Z4795,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1965 u40 40),Z5592,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3930,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,Z4990,Z1343,Z1343⟩,⟨Z2169,Z5736,Z2169,Z2169⟩,⟨(R u104 Z2885 104),Z6932,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3234 u64 64),(R Z7296 u16 16),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4240,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,(R Z5146 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R Z6064 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,Z7432,(R u65 Z232 65)⟩,⟨(R Z1037 u92 92),Z4592,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1780,Z5276,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z6364 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3758,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1220,Z4858,Z1220,Z1220⟩,⟨Z1986,Z5615,Z1986,Z1986⟩,⟨(R Z2782 u86 86),(R Z6772 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z586 u16 16),Z4012,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨(R u43 Z2217 43),Z5762,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2973 124),Z6966,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R u124 Z3301 124) 128),(R Z7321 u16 16),(R u65 Z117 65)⟩,⟨Z933,Z4426,Z933,Z933⟩,⟨(R u87 Z1607 87),(R Z5164 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6124,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3559,(R Z7527 u92 92),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1101 22),Z4692,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1853,Z5351,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,⟨Z1279,Z4892,Z1279,Z1279⟩,⟨Z2048,Z5653,Z2048,Z2048⟩,⟨(R u87 Z2823 87),Z6814,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z622 45),Z4088,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1421,(R Z5060 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z5784,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z7012,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3105,(R Z7176 u16 16),(R u1 Z18 1)⟩,⟨Z753,(R Z4156 u78 78),Z753,Z753⟩,⟨(R Z1514 u94 94),(R Z5115 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5966 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z173,Z3352,(R (R Z7357 u16 16) u92 92),Z173⟩,⟨Z992,Z4512,Z992,Z992⟩,⟨(R u128 Z1660 128),Z5195,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2496 49),(R Z6242 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3639,(R Z7648 u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1180 87),(R Z4763 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1905 45),Z5384,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2671 124),(R Z6552 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3875,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1314 30),Z4935,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u104 Z2098 104),Z5708,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2870,Z6915,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z35,Z3158,(R Z7228 u92 92),Z35⟩,⟨Z820,(R Z4186 u78 78),Z820,Z820⟩,⟨(R u30 Z1531 30),(R Z5132 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z190,Z3418,Z7407,Z190⟩,⟨Z1008,Z4562,Z1008,Z1008⟩,⟨Z1755,Z5256,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6298,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z381,Z3707,Z7809,Z381⟩,⟨(R u87 Z1198 87),Z4832,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u104 Z1970 104),Z5598,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2731,Z6716,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z3976,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5000,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2178,Z5742,Z2178,Z2178⟩,⟨(R u113 Z2924 113),Z6938,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3238 128),(R Z7302 u16 16),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4248,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,(R Z5150 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z247,Z3496,(R Z7448 u92 92),Z247⟩,⟨(R Z1041 u92 92),Z4616,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z1789 43),Z5297,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3762,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u87 Z1233 87),Z4862,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1994,Z5624,Z1994,Z1994⟩,⟨(R Z2786 u86 86),Z6779,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R Z591 u16 16),Z4032,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,Z5032,Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z5768,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2979,Z6971,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3306 128),(R Z7327 u16 16),Z139⟩,⟨(R Z958 u23 23),Z4431,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1611,(R Z5170 u78 78),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6154,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z304,Z3581,Z7571,Z304⟩,⟨(R u30 (R u22 Z1106 22) 30),Z4716,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R Z1863 u40 40),Z5356,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2616 113),(R Z6454 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1286,(R Z4904 u78 78),Z1286,Z1286⟩,⟨(R u104 Z2079 104),Z5662,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u87 Z2831 87),Z6825,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4104,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1430,(R Z5065 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z5812,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),Z7032,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3119 45),(R Z7183 u16 16),(R u65 Z22 65)⟩,⟨Z764,(R Z4165 u78 78),Z764,Z764⟩,⟨Z1518,(R Z5119 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2306 45),Z5978,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,Z3375,(R Z7372 u16 16),Z178⟩,⟨Z996,Z4524,Z996,Z996⟩,⟨Z1678,Z5203,Z1678,Z1678⟩,⟨(R u113 Z2507 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3654,Z7663,(R u87 Z346 87)⟩,⟨(R u87 Z1184 87),Z4768,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1925 109),Z5406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,Z6612,Z2677,Z2677⟩⟩,⟨⟨(R Z511 u78 78),Z3882,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1320 30),Z4946,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5712,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),(R Z6920 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3186 128),Z7244,(R u1 Z39 1)⟩,⟨(R Z825 u78 78),Z4208,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1535 30),(R Z5137 u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2323 109),Z6044,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,Z7418,(R u1 Z195 1)⟩,⟨Z1016,Z4570,Z1016,Z1016⟩,⟨Z1770,Z5266,Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6312 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3713,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u22 Z1212 22),Z4843,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1976,Z5606,Z1976,Z1976⟩,⟨(R u22 Z2750 22),(R Z6732 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z556 107),Z3998,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z5006,Z1360,Z1360⟩,⟨Z2203,Z5752,Z2203,Z2203⟩,⟨Z2942,Z6946,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u124 Z3291 124) 128),(R Z7307 u16 16),(R u65 Z71 65)⟩,⟨Z907,Z4274,Z907,Z907⟩,⟨(R Z1593 u23 23),(R Z5155 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2339 45),(R Z6105 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u22 Z263 22),Z3505,Z7464,(R u22 Z263 22)⟩,⟨(R u87 Z1083 87),Z4636,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),Z5305,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6410 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z429,Z3767,Z429,Z429⟩,⟨(R u87 Z1237 87),Z4867,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2017 u40 40),Z5638,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2793,Z6788,Z2793,Z2793⟩⟩,⟨⟨Z604,Z4048,Z604,Z604⟩,⟨(R Z1410 u92 92),Z5043,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z5773,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2986 124),Z6977,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z156,(R u128 Z3314 128),(R (R Z7333 u16 16) u92 92),Z156⟩,⟨(R u87 Z967 87),Z4452,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),(R Z5174 u78 78),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z6172 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z318,Z3587,(R Z7593 u92 92),Z318⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4741,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u104 Z1870 104),Z5367,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2647,Z6466,Z2647,Z2647⟩⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,⟨Z1301,(R Z4910 u78 78),Z1301,Z1301⟩,⟨(R u104 Z2084 104),Z5667,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2840,Z6858,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z663 109),(R Z4124 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,(R Z5075 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z5841,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7056 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3139 109),Z7189,(R u65 Z26 65)⟩,⟨Z775,(R Z4170 u78 78),Z775,Z775⟩,⟨(R u30 Z1523 30),(R Z5123 u78 78),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2310 45),(R Z5992 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3392,(R Z7379 u16 16),Z182⟩,⟨Z1000,Z4540,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5241,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6266 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3672,Z7682,Z356⟩,⟨(R u87 Z1188 87),Z4787,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1939,Z5414,Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z6638,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3886,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1326 30),Z4981,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5719,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2881 128),(R Z6927 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3209 u94 94),Z7288,(R u1 Z43 1)⟩,⟨(R Z829 u78 78),Z4220,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 (R u22 Z1539 22) 30),(R Z5141 u78 78),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u109 Z2327 109),Z6054,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3463,Z7427,(R u65 Z225 65)⟩,⟨Z1027,Z4582,Z1027,Z1027⟩,⟨Z1775,Z5270,Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6336,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z390,Z3722,Z390,Z390⟩,⟨(R u22 Z1216 22),Z4849,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u104 Z1982 104),Z5610,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2772,(R Z6765 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z565,Z4008,Z565,Z565⟩,⟨Z1365,Z5014,Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z5757,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2965,Z6959,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R u124 Z3295 124) 128),(R Z7316 u16 16),(R u1 Z91 1)⟩,⟨Z929,Z4292,Z929,Z929⟩,⟨Z1601,(R Z5159 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z286,Z3528,(R Z7502 u92 92),Z286⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4676,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u107 Z1830 107),Z5342,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z4883,Z1254,Z1254⟩,⟨Z2022,Z5645,Z2022,Z2022⟩,⟨(R Z2810 u23 23),Z6801,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z615 u92 92),Z4072,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1415,Z5052,Z1415,Z1415⟩,⟨(R u107 Z2232 107),Z5778,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2990,(R Z6982 u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z161,Z3321,(R Z7339 u16 16),Z161⟩,⟨Z971,Z4472,Z971,Z971⟩,⟨Z1621,(R Z5181 u78 78),Z1621,Z1621⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6194 u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z328,Z3616,Z7614,Z328⟩,⟨(R u22 Z1114 22),(R Z4752 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1877,Z5373,Z1877,Z1877⟩,⟨(R u124 Z2659 124),Z6480,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z488,Z3848,Z488,Z488⟩,⟨Z1306,(R Z4914 u78 78),Z1306,Z1306⟩,⟨(R u104 Z2088 104),Z5678,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨(R Z693 u16 16),(R Z4140 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1503,(R Z5079 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z5858,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R Z7064 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3090 124) 128),(R Z7173 u16 16),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),(R Z4150 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R Z5084 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2275 107),Z5954,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z166,Z3328,(R Z7349 u16 16),Z166⟩,⟨Z989,Z4492,Z989,Z989⟩,⟨(R u30 Z1636 30),(R Z5188 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u128 (R u104 Z2481 104) 128),(R Z6234 u16 16),(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩⟩,⟨⟨(R u87 Z334 87),Z3633,Z7641,(R u87 Z334 87)⟩,⟨(R u87 Z1177 87),(R Z4759 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,Z5378,Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R Z6540 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,⟨Z1311,(R Z4920 u78 78),Z1311,Z1311⟩,⟨(R u104 Z2095 104),Z5696,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2867,Z6906,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3150 109),Z7200,(R u65 Z31 65)⟩,⟨Z811,(R Z4182 u78 78),Z811,Z811⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z5129 u78 78),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3412,Z7399,Z187⟩,⟨Z1005,Z4556,Z1005,Z1005⟩,⟨Z1745,Z5251,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R Z6284 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3683,(R Z7759 u92 92),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1195 87),Z4797,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1966 u40 40),Z5593,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2720 113),Z6694,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3934,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1353,Z4992,Z1353,Z1353⟩,⟨Z2175,Z5737,Z2175,Z2175⟩,⟨(R u128 (R u104 Z2886 104) 128),Z6933,(R u128 (R u104 Z2886 104) 128),(R u128 (R u104 Z2886 104) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3235 u64 64),(R (R Z7297 u16 16) u92 92),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4245,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5147 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z6070,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,(R Z7434 u92 92),(R u65 Z237 65)⟩,⟨Z1038,Z4600,Z1038,Z1038⟩,⟨Z1781,Z5283,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6372,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3759,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1221,Z4859,Z1221,Z1221⟩,⟨Z1987,Z5616,Z1987,Z1987⟩,⟨(R Z2783 u86 86),(R Z6774 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z587 u16 16),Z4020,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1384,Z5020,Z1384,Z1384⟩,⟨(R u43 Z2218 43),Z5763,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2975 124),Z6967,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R u124 Z3302 124) 128),(R (R Z7322 u16 16) u92 92),(R u65 Z118 65)⟩,⟨(R Z934 u86 86),Z4428,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1608,(R Z5166 u78 78),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6130 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3572,Z7557,(R (R Z298 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z4696,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R Z1858 u40 40),Z5352,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3825,Z463,Z463⟩,⟨Z1281,Z4893,Z1281,Z1281⟩,⟨(R u104 Z2076 104),Z5656,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2827,(R Z6819 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z628 45),Z4092,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1424,(R Z5062 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2237 107),Z5785,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),Z7018,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3108 45),(R Z7177 u16 16),(R u65 Z19 65)⟩,⟨Z755,(R Z4158 u78 78),Z755,Z755⟩,⟨(R Z1515 u94 94),(R Z5116 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5968 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3355,(R (R Z7358 u16 16) u92 92),Z175⟩,⟨Z993,Z4514,Z993,Z993⟩,⟨(R u128 Z1661 128),Z5196,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2503 49),(R Z6244 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3641,(R Z7649 u92 92),(R u87 Z342 87)⟩,⟨(R u87 Z1181 87),(R Z4764 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1913,Z5388,Z1913,Z1913⟩,⟨(R u124 Z2672 124),(R Z6554 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z508 u78 78),Z3878,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,Z4939,Z1317,Z1317⟩,⟨(R u104 Z2099 104),Z5709,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u128 Z2871 128),(R Z6917 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u30 Z3176 30),Z7234,(R u1 Z36 1)⟩,⟨Z821,(R Z4188 u78 78),Z821,Z821⟩,⟨(R u30 Z1532 30),(R Z5133 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2320 109),(R Z6038 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z191,Z3432,Z7411,Z191⟩,⟨Z1009,Z4564,Z1009,Z1009⟩,⟨Z1756,Z5257,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6300,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z382,Z3708,Z7812,Z382⟩,⟨(R u87 Z1199 87),Z4836,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u104 Z1972 104),Z5599,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2734,Z6718,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),(R Z3978 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1357 u92 92),Z5002,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2200,Z5743,Z2200,Z2200⟩,⟨(R u113 Z2928 113),Z6939,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3239 128),(R Z7303 u16 16),(R u65 Z68 65)⟩,⟨Z883,Z4252,Z883,Z883⟩,⟨Z1585,(R Z5151 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2336 45),Z6088,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u22 Z255 22),Z3498,(R Z7449 u92 92),(R u22 Z255 22)⟩,⟨Z1042,Z4620,Z1042,Z1042⟩,⟨(R u43 Z1801 43),Z5298,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),Z6402,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u104 Z399 104),Z3763,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u87 Z1234 87),Z4863,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1996,Z5630,Z1996,Z1996⟩,⟨Z2787,Z6781,Z2787,Z2787⟩⟩,⟨⟨Z592,Z4036,Z592,Z592⟩,⟨(R Z1407 u92 92),Z5034,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),Z5769,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2983 124),(R Z6972 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R u124 Z3307 124) 128),(R Z7328 u16 16),Z141⟩,⟨(R Z959 u23 23),Z4432,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1612 87),(R Z5171 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6156,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z307,Z3582,Z7573,Z307⟩,⟨(R u22 Z1107 22),Z4720,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u104 Z1864 104),Z5358,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2617 113),(R Z6456 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1287,(R Z4905 u78 78),Z1287,Z1287⟩,⟨(R u104 Z2080 104),Z5663,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u87 Z2832 87),Z6827,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4108,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1434,(R Z5067 u78 78),Z1434,Z1434⟩,⟨(R u107 Z2241 107),Z5816,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7037 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3121 45),(R Z7184 u16 16),(R u65 Z23 65)⟩,⟨Z772,(R Z4166 u78 78),Z772,Z772⟩,⟨(R u30 Z1520 30),(R Z5120 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2307 45),Z5982,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z179,Z3384,(R Z7373 u16 16),Z179⟩,⟨Z997,Z4530,Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5204,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z348,Z3658,Z7664,Z348⟩,⟨(R u87 Z1185 87),Z4774,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1930 109),Z5410,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6614,Z2681,Z2681⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1323,Z4950,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5713,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u104 Z2878 104),(R (R Z6922 u16 16) u92 92),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3195 128),(R Z7253 u92 92),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),Z4212,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5138 u78 78),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3452,Z7419,(R u1 Z200 1)⟩,⟨Z1018,Z4572,Z1018,Z1018⟩,⟨Z1771,Z5267,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6320,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,⟨(R u22 Z1213 22),Z4845,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1979,Z5607,Z1979,Z1979⟩,⟨(R u22 Z2754 22),(R Z6748 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u107 Z557 107),Z4000,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,Z5010,Z1361,Z1361⟩,⟨Z2204,Z5754,Z2204,Z2204⟩,⟨Z2946,Z6947,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3292 128),(R Z7308 u16 16),Z87⟩,⟨Z923,Z4276,Z923,Z923⟩,⟨(R Z1594 u23 23),(R Z5156 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2356 109),(R Z6106 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u22 Z267 22),Z3506,Z7470,(R u22 Z267 22)⟩,⟨(R u87 Z1084 87),Z4644,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u107 Z1819 107),Z5308,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1244,Z4870,Z1244,Z1244⟩,⟨(R Z2018 u40 40),Z5639,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2795,Z6789,Z2795,Z2795⟩⟩,⟨⟨(R Z612 u92 92),(R Z4052 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),Z5045,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z5774,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2987 124),Z6978,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z158,Z3317,(R Z7335 u16 16),Z158⟩,⟨(R u87 Z968 87),Z4456,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1616 87),(R Z5176 u78 78),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6178,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z3609,Z7605,(R Z321 u23 23)⟩,⟨(R u22 Z1111 22),Z4745,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u104 Z1874 104),Z5368,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R Z2650 u60 60),Z6468,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨Z1302,(R Z4911 u78 78),Z1302,Z1302⟩,⟨(R u104 Z2085 104),Z5668,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2841,Z6874,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z664 109),(R Z4126 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1467 30),(R Z5076 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2247 43),Z5852,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),(R (R Z7058 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3141 109),Z7190,(R u65 Z27 65)⟩,⟨Z776,(R Z4172 u78 78),Z776,Z776⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5125 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u45 Z2311 45),Z5998,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z183,Z3395,(R Z7380 u16 16),Z183⟩,⟨Z1001,Z4546,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5242,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6274 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3675,Z7683,Z359⟩,⟨(R u87 Z1189 87),Z4789,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1943,Z5417,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6646,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z3902 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5723,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u104 Z2882 104),(R Z6928 u16 16),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R Z7293 u16 16),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4224,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,(R Z5142 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6056,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3464,Z7429,(R u65 Z226 65)⟩,⟨Z1028,Z4584,Z1028,Z1028⟩,⟨Z1777,Z5271,Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z6340,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,Z3733,Z391,Z391⟩,⟨(R u22 Z1217 22),Z4851,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u104 Z1983 104),Z5611,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2774,(R Z6766 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,⟨Z1366,Z5015,Z1366,Z1366⟩,⟨(R u43 Z2213 43),Z5759,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u60 60),(R Z6961 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R u124 Z3296 124) 128),(R Z7317 u16 16),(R u1 Z100 1)⟩,⟨(R Z930 u86 86),Z4300,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u87 Z1603 87),(R Z5160 u78 78),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3545,Z7507,(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1098 22),Z4680,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1833,Z5346,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1275,Z4887,Z1275,Z1275⟩,⟨(R u104 Z2023 104),Z5646,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨(R u87 Z2817 87),Z6802,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z616 u92 92),Z4076,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1416,Z5053,Z1416,Z1416⟩,⟨(R u107 Z2233 107),Z5779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2991,Z6990,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z162,Z3322,(R Z7340 u16 16),Z162⟩,⟨(R u87 Z979 87),Z4474,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1625,(R Z5182 u78 78),Z1625,Z1625⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6206,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z3618,Z7623,(R u87 Z329 87)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z4755 u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1879,Z5374,Z1879,Z1879⟩,⟨(R u124 Z2662 124),Z6484,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z489,Z3849,Z489,Z489⟩,⟨Z1307,(R Z4915 u78 78),Z1307,Z1307⟩,⟨(R u104 Z2090 104),Z5685,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6897,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z724,(R Z4142 u78 78),Z724,Z724⟩,⟨Z1504,(R Z5080 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2270 107),Z5862,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7065 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u124 Z3095 124) 128),(R Z7174 u16 16),(R u1 Z8 1)⟩,⟨Z751,(R Z4152 u78 78),Z751,Z751⟩,⟨Z1510,(R Z5086 u78 78),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5956,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z167,Z3339,(R Z7351 u16 16),Z167⟩,⟨Z990,Z4496,Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5189 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6236 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z335,Z3635,(R Z7644 u92 92),Z335⟩,⟨(R u87 Z1178 87),(R Z4761 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1892 45),Z5380,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2669 124),(R Z6542 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z505,Z3873,Z505,Z505⟩,⟨(R u30 Z1312 30),Z4924,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u104 Z2096 104),Z5703,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u128 Z2868 128),(R Z6907 u92 92),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3151 109),Z7215,(R u65 Z32 65)⟩,⟨Z812,(R Z4183 u78 78),Z812,Z812⟩,⟨(R u30 Z1529 30),(R Z5130 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z188,Z3413,(R Z7401 u92 92),Z188⟩,⟨Z1006,Z4558,Z1006,Z1006⟩,⟨Z1746,Z5253,Z1746,Z1746⟩,⟨(R u113 Z2517 113),(R Z6286 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3684,(R Z7764 u92 92),(R (R Z379 u16 16) u40 40)⟩,⟨(R u87 Z1196 87),Z4798,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1967 u40 40),Z5596,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2725 113),Z6714,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3966,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4993,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2176,Z5739,Z2176,Z2176⟩,⟨(R u49 Z2902 49),Z6934,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3236 u64 64),(R Z7299 u16 16),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4246,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R Z5148 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2333 45),Z6072,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3493,Z7442,(R u65 Z239 65)⟩,⟨(R Z1039 u92 92),Z4604,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z396,Z3760,Z396,Z396⟩,⟨(R Z1226 u23 23),Z4860,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z1988,Z5619,Z1988,Z1988⟩,⟨(R Z2784 u86 86),(R Z6775 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z588 u16 16),Z4026,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨(R u43 Z2221 43),Z5764,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2976 124),Z6968,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R u124 Z3303 124) 128),(R Z7324 u16 16),(R u65 Z128 65)⟩,⟨Z936,Z4429,Z936,Z936⟩,⟨(R u87 Z1609 87),(R Z5167 u78 78),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6132 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3575,(R Z7568 u92 92),(R (R Z299 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4704,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R Z1859 u40 40),Z5353,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2613 113),Z6450,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,⟨Z1283,Z4899,Z1283,Z1283⟩,⟨(R u104 Z2077 104),Z5657,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u87 Z2828 87),Z6822,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4098,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1425,(R Z5063 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2238 107),Z5788,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3016 43),Z7027,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3115 45),(R (R Z7178 u16 16) u92 92),(R u65 Z20 65)⟩,⟨Z758,(R Z4160 u78 78),Z758,Z758⟩,⟨(R Z1516 u94 94),(R Z5117 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z5972,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3357,(R (R Z7359 u16 16) u92 92),Z176⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨(R u128 Z1671 128),Z5197,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2505 49),(R Z6246 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3652,(R Z7650 u92 92),(R u87 Z343 87)⟩,⟨(R u87 Z1182 87),(R Z4766 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1918 109),Z5395,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z6558 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z509,Z3880,Z509,Z509⟩,⟨(R u30 Z1318 30),Z4940,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u104 Z2100 104),Z5710,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2873,(R Z6918 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),Z7236,(R u1 Z37 1)⟩,⟨Z822,Z4192,Z822,Z822⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5134 u78 78),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u109 Z2321 109),(R Z6040 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z192,Z3433,(R Z7413 u92 92),Z192⟩,⟨Z1012,Z4566,Z1012,Z1012⟩,⟨Z1768,Z5258,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6302,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3710,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u87 Z1200 87),Z4838,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u104 Z1973 104),Z5602,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2748,Z6719,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z551 107),(R Z3980 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1358 u94 94),Z5003,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2201,Z5745,Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z6941,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3242 128),(R Z7304 u16 16),(R u65 Z69 65)⟩,⟨(R u22 Z894 22),Z4268,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1588,(R Z5152 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u22 Z261 22),Z3500,(R Z7451 u92 92),(R u22 Z261 22)⟩,⟨(R Z1068 u23 23),Z4628,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1802 43),Z5301,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),Z6404,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z400,Z3764,Z400,Z400⟩,⟨(R u87 Z1235 87),Z4864,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2012,Z5632,Z2012,Z2012⟩,⟨Z2789,(R Z6783 u92 92),Z2789,Z2789⟩⟩,⟨⟨Z596,Z4042,Z596,Z596⟩,⟨(R Z1408 u92 92),Z5036,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),Z5770,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2984 124),Z6974,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z150,(R u128 (R u124 Z3308 124) 128),(R Z7330 u16 16),Z150⟩,⟨Z960,Z4436,Z960,Z960⟩,⟨(R u87 Z1613 87),(R Z5172 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6160,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z309,Z3585,Z7574,Z309⟩,⟨(R u22 Z1108 22),Z4732,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1866,Z5361,Z1866,Z1866⟩,⟨Z2626,Z6462,Z2626,Z2626⟩⟩,⟨⟨Z477,Z3831,Z477,Z477⟩,⟨Z1292,(R Z4908 u78 78),Z1292,Z1292⟩,⟨(R u104 Z2081 104),Z5665,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u87 Z2833 87),(R Z6843 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4116,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1435 u60 60),(R Z5069 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2243 43),Z5826,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7053 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3134 109),(R Z7185 u16 16),(R u65 Z24 65)⟩,⟨Z773,(R Z4167 u78 78),Z773,Z773⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5121 u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u45 Z2308 45),Z5984,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z180,Z3385,(R Z7374 u16 16),Z180⟩,⟨Z998,Z4532,Z998,Z998⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5206,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6262 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3670,Z7669,Z353⟩,⟨(R u87 Z1186 87),Z4778,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1931 109),Z5411,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6616,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3884,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1324 30),Z4979,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5715,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2879,(R Z6924 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3196 128),(R Z7255 u92 92),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),Z4214,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R Z5139 u78 78),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u109 Z2325 109),Z6050,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3460,(R Z7424 u92 92),(R u1 Z206 1)⟩,⟨Z1019,Z4574,Z1019,Z1019⟩,⟨Z1772,Z5268,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6332,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u104 Z388 104),Z3719,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u22 Z1214 22),Z4847,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u104 Z1980 104),Z5608,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2763,Z6752,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z558 107),Z4004,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,Z5012,Z1362,Z1362⟩,⟨Z2205,Z5755,Z2205,Z2205⟩,⟨Z2952,Z6954,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3293 128),(R (R Z7310 u16 16) u92 92),Z88⟩,⟨Z924,Z4280,Z924,Z924⟩,⟨Z1599,(R Z5157 u78 78),Z1599,Z1599⟩,⟨(R u109 Z2357 109),(R Z6108 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z269,Z3510,Z7479,Z269⟩,⟨(R Z1093 u86 86),Z4648,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1827 107),Z5312,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1247,Z4877,Z1247,Z1247⟩,⟨(R Z2020 u40 40),Z5641,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2801,Z6794,Z2801,Z2801⟩⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,⟨Z1412,Z5046,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z5775,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z2988 124),Z6979,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z159,Z3318,(R Z7336 u16 16),Z159⟩,⟨(R u87 Z969 87),Z4464,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1617,(R Z5178 u78 78),Z1617,Z1617⟩,⟨(R (R Z2457 u16 16) u40 40),Z6182,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z323 u23 23),Z3613,Z7607,(R Z323 u23 23)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z4749,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u104 Z1875 104),Z5371,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2651,Z6476,Z2651,Z2651⟩⟩,⟨⟨Z484,Z3843,Z484,Z484⟩,⟨Z1304,(R Z4912 u78 78),Z1304,Z1304⟩,⟨(R u104 Z2086 104),Z5670,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2844,(R Z6885 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z665 u78 78),(R Z4128 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1468 30),(R Z5077 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2249 43),Z5855,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),(R Z7061 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3143 109),Z7191,(R u65 Z28 65)⟩,⟨Z808,(R Z4174 u78 78),Z808,Z808⟩,⟨(R u30 Z1525 30),(R Z5126 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2312 45),Z6000,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z184,Z3399,(R Z7388 u16 16),Z184⟩,⟨Z1002,Z4548,Z1002,Z1002⟩,⟨Z1731,Z5245,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6276 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3677,(R Z7693 u92 92),Z365⟩,⟨(R u87 Z1190 87),Z4793,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1962,Z5587,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z6674,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3910,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5730,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u104 Z2883 104) 128),(R Z6929 u16 16),(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3224,(R Z7294 u16 16),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4232,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,(R Z5143 u78 78),Z1573,Z1573⟩,⟨Z2329,Z6058,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3465,Z7430,(R u65 Z227 65)⟩,⟨Z1031,Z4586,Z1031,Z1031⟩,⟨Z1778,Z5273,Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3735,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1218,Z4853,Z1218,Z1218⟩,⟨(R u104 Z1984 104),Z5612,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2777,(R Z6767 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,⟨Z1367,Z5016,Z1367,Z1367⟩,⟨(R u43 Z2214 43),Z5760,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2971,Z6963,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u124 Z3297 124) 128),(R Z7318 u16 16),(R u65 Z115 65)⟩,⟨(R Z931 u86 86),Z4308,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1604,(R Z5161 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2363 109),Z6120,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3553,Z7508,(R Z295 u78 78)⟩,⟨(R u22 Z1099 22),Z4686,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1837,Z5347,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1276,Z4889,Z1276,Z1276⟩,⟨(R u104 Z2028 104),Z5648,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u87 Z2820 87),Z6806,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z617 u92 92),Z4080,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1418,Z5056,Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z5781,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2992,(R Z6997 u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z163,Z3324,(R Z7341 u16 16),Z163⟩,⟨(R u87 Z980 87),Z4476,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u30 Z1626 30),(R Z5183 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6214,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩⟩,⟨⟨Z331,Z3619,Z7628,Z331⟩,⟨(R u22 Z1118 22),(R Z4756 u78 78),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u104 Z1880 104),Z5375,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u124 Z2663 124),Z6486,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨(R u30 Z1308 30),(R Z4916 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u104 Z2091 104),Z5691,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6901 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4144 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1505,(R Z5081 u78 78),Z1505,Z1505⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5864,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7066 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R Z3102 u92 92) 124),(R Z7175 u16 16),(R u1 Z9 1)⟩,⟨Z752,(R Z4154 u78 78),Z752,Z752⟩,⟨(R Z1513 u94 94),(R Z5087 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),Z5962,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z172,Z3351,(R (R Z7354 u16 16) u92 92),Z172⟩,⟨Z991,Z4508,Z991,Z991⟩,⟨Z1659,(R Z5192 u78 78),Z1659,Z1659⟩,⟨(R u49 Z2495 49),(R Z6240 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3637,(R Z7647 u92 92),(R u87 Z336 87)⟩,⟨(R u87 Z1179 87),(R Z4762 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1904 45),Z5381,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2670,(R Z6550 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R Z506 u78 78),Z3874,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1313 30),Z4927,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u104 Z2097 104),Z5707,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u104 Z2869 104),Z6913,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3153,Z7227,(R u65 Z34 65)⟩,⟨Z813,(R Z4184 u78 78),Z813,Z813⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5131 u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u109 Z2317 109),Z6032,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3417,Z7406,Z189⟩,⟨Z1007,Z4560,Z1007,Z1007⟩,⟨Z1754,Z5254,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6296,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,Z3688,Z7808,Z380⟩,⟨(R u87 Z1197 87),Z4828,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1969 u40 40),Z5597,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2726 113),(R Z6715 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3970,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4994,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2177,Z5741,Z2177,Z2177⟩,⟨Z2916,(R Z6936 u92 92),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3237,(R Z7300 u16 16),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4247,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,(R Z5149 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z6074,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z244,Z3495,(R Z7445 u92 92),Z244⟩,⟨(R Z1040 u92 92),Z4608,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1784,Z5296,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3761,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u87 Z1232 87),Z4861,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1989,Z5623,Z1989,Z1989⟩,⟨(R Z2785 u86 86),(R Z6776 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z590 u16 16),Z4028,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,Z5027,Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z5766,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,Z6969,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3305 128),(R Z7325 u16 16),(R u65 Z130 65)⟩,⟨(R Z957 u23 23),Z4430,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1610,(R Z5168 u78 78),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6140,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z300,Z3578,Z7570,Z300⟩,⟨(R u22 Z1105 22),Z4708,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1862 u40 40),Z5355,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2614 113),Z6452,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨Z1284,Z4903,Z1284,Z1284⟩,⟨(R u104 Z2078 104),Z5661,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2830,Z6824,Z2830,Z2830⟩⟩,⟨⟨(R u45 Z633 45),Z4100,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1427,(R Z5064 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2239 107),Z5805,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z7031,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3117 45),(R Z7180 u16 16),(R u65 Z21 65)⟩,⟨Z761,(R Z4164 u78 78),Z761,Z761⟩,⟨(R Z1517 u94 94),(R Z5118 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z5974,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3359,(R (R Z7360 u16 16) u92 92),Z177⟩,⟨Z995,Z4520,Z995,Z995⟩,⟨(R (R Z1672 u92 92) u94 94),Z5198,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2506 113),(R Z6248 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3653,Z7662,(R u87 Z345 87)⟩,⟨(R u87 Z1183 87),(R Z4767 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1924 109),Z5404,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R Z6560 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z510 u78 78),Z3881,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1319 30),Z4942,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u104 Z2101 104),Z5711,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u128 (R u104 Z2874 104) 128),(R Z6919 u16 16),(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3185 128),(R Z7238 u92 92),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),Z4206,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z5136 u78 78),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u109 Z2322 109),Z6042,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z193,Z3434,Z7415,Z193⟩,⟨Z1014,Z4568,Z1014,Z1014⟩,⟨Z1769,Z5262,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6304,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z384,Z3712,Z384,Z384⟩,⟨Z1201,Z4839,Z1201,Z1201⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R u22 Z2749 22),Z6727,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3984,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5004,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2202,Z5748,Z2202,Z2202⟩,⟨(R u113 Z2937 113),Z6942,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,(R Z7305 u16 16),(R u65 Z70 65)⟩,⟨Z897,Z4272,Z897,Z897⟩,⟨Z1591,(R Z5153 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z262,Z3503,Z7463,Z262⟩,⟨(R u87 Z1082 87),Z4632,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z5303,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1236 87),Z4866,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2015,Z5636,Z2015,Z2015⟩,⟨Z2790,Z6785,Z2790,Z2790⟩⟩,⟨⟨Z602,Z4044,Z602,Z602⟩,⟨(R Z1409 u92 92),Z5040,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z5772,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2985 124),Z6975,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z152,(R u128 (R u124 Z3309 124) 128),(R Z7332 u16 16),Z152⟩,⟨(R Z962 u23 23),Z4448,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1614,(R Z5173 u78 78),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z315,Z3586,Z7576,Z315⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z4733 u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u104 Z1869 104),Z5363,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2628,Z6464,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨Z1293,(R Z4909 u78 78),Z1293,Z1293⟩,⟨(R u104 Z2082 104),Z5666,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2834,(R Z6844 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u109 Z660 109),Z4120,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1439 u60 60),(R Z5071 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2244 43),Z5837,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7054 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3137 109),(R Z7186 u16 16),(R u65 Z25 65)⟩,⟨Z774,(R Z4168 u78 78),Z774,Z774⟩,⟨(R u30 Z1522 30),(R Z5122 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2309 45),(R Z5990 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z181,Z3390,(R Z7375 u16 16),Z181⟩,⟨Z999,Z4536,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5237,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6264 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z354,Z3671,Z7678,Z354⟩,⟨(R u87 Z1187 87),Z4782,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1936 109),Z5413,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3885,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1325 30),Z4980,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5716,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u104 Z2880 104) 128),(R Z6925 u16 16),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3198 128),Z7275,(R u1 Z42 1)⟩,⟨Z828,Z4216,Z828,Z828⟩,⟨(R u30 Z1538 30),(R Z5140 u78 78),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2326 109),Z6052,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z7426,(R u65 Z221 65)⟩,⟨Z1022,Z4576,Z1022,Z1022⟩,⟨Z1774,Z5269,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6334,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3721,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u22 Z1215 22),Z4848,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u104 Z1981 104),Z5609,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2768,(R Z6764 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z559,Z4006,Z559,Z559⟩,⟨Z1364,Z5013,Z1364,Z1364⟩,⟨Z2206,Z5756,Z2206,Z2206⟩,⟨Z2963,Z6955,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3294 128),(R Z7315 u16 16),(R u1 Z89 1)⟩,⟨Z925,Z4284,Z925,Z925⟩,⟨(R u87 Z1600 87),(R Z5158 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2358 109),Z6112,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z277,Z3517,Z7484,Z277⟩,⟨(R u22 Z1096 22),Z4668,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1828 107),Z5340,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z6422,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1253 u86 86),Z4881,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2021 u40 40),Z5642,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2804,(R Z6796 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R Z614 u92 92),Z4060,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1414,Z5050,Z1414,Z1414⟩,⟨(R u107 Z2230 107),Z5777,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2989,Z6980,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z160,Z3319,(R Z7338 u16 16),Z160⟩,⟨Z970,Z4468,Z970,Z970⟩,⟨(R u87 Z1618 87),(R Z5179 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6186,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z326 u23 23),Z3614,Z7608,(R Z326 u23 23)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z4751 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u104 Z1876 104),Z5372,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R Z2652 u60 60),Z6478,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z485,Z3847,Z485,Z485⟩,⟨Z1305,(R Z4913 u78 78),Z1305,Z1305⟩,⟨(R u104 Z2087 104),Z5671,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2847,Z6888,Z2847,Z2847⟩⟩,⟨⟨(R u30 Z688 30),(R Z4138 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1471 30),(R Z5078 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2251 43),Z5856,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),(R Z7063 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3145 109),(R Z7192 u92 92),(R u65 Z29 65)⟩,⟨Z809,(R Z4176 u78 78),Z809,Z809⟩,⟨(R u30 Z1526 30),(R Z5127 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3403,(R Z7389 u16 16),Z185⟩,⟨Z1003,Z4552,Z1003,Z1003⟩,⟨Z1742,Z5247,Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z6278 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3680,(R Z7695 u92 92),(R (R Z375 u16 16) u40 40)⟩,⟨(R u87 Z1191 87),Z4794,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1964 u40 40),Z5588,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2718 113),Z6680,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3926,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1342,Z4989,Z1342,Z1342⟩,⟨Z2155,Z5732,Z2155,Z2155⟩,⟨(R u128 Z2884 128),(R Z6930 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),(R Z7295 u16 16),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,(R Z5144 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R Z6062 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3467,Z7431,(R u65 Z231 65)⟩,⟨(R Z1036 u92 92),Z4588,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6356,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z393,Z3756,Z393,Z393⟩,⟨Z1219,Z4857,Z1219,Z1219⟩,⟨(R u104 Z1985 104),Z5613,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2781,(R (R Z6769 u16 16) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z581,Z4011,Z581,Z581⟩,⟨Z1372,Z5017,Z1372,Z1372⟩,⟨(R u43 Z2216 43),Z5761,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2972 u60 60),Z6964,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3300 128),(R Z7320 u16 16),(R u65 Z116 65)⟩,⟨(R Z932 u86 86),Z4312,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1606 87),(R Z5163 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2381 u78 78),Z6122,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z296 u86 86),Z3555,(R Z7526 u92 92),(R Z296 u86 86)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4688,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1841,Z5350,Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1278,Z4890,Z1278,Z1278⟩,⟨(R u104 Z2029 104),Z5652,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u87 Z2822 87),Z6810,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,⟨Z1419,(R Z5057 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z5782,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2997,(R Z6999 u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z164,Z3325,(R (R Z7343 u16 16) u92 92),Z164⟩,⟨(R u87 Z981 87),Z4480,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u30 Z1627 30),(R Z5185 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u128 Z2477 128),Z6218,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u87 Z332 87),Z3620,(R Z7633 u92 92),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),(R Z4757 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 Z1882 104),Z5376,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2664,Z6488,Z2664,Z2664⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨Z1309,(R Z4917 u78 78),Z1309,Z1309⟩,⟨(R u104 Z2093 104),Z5692,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6904,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4146 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5082 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z5865,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7095,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39341 ok39341)
