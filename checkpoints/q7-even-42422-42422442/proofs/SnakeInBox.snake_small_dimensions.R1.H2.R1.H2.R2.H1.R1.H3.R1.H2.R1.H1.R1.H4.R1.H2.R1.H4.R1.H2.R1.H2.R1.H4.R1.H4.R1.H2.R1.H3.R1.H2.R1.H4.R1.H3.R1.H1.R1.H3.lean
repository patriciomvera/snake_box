import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 1044936275599491084) (lf 57349)) (node (lf 10773348923201055662114) (lf 109962102112320) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 69823350956087) (lf 918826691014000680) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 122607895838776) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499207) (lf 3424567) (lf 90170691387428) (lf 110510650499207)) (node (lf 128105521160329) (lf 7822176171160722800656) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1099000916437008432) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3178861) (lf 801730897652367396) (lf 44531361882121)) (node (lf 16040419471) (lf 9297933715856727310360) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 1144037459110920256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648378493627318350) (lf 1062924286097981448) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 101715631349911) (lf 918841536568459288) (lf 801737494722134064) (lf 101715631349911)) (node (lf 93694038668630720082395158) (lf 918821190502973470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 936823495659749384) (lf 1728711) (lf 1728711)) (node (lf 66528440393833) (lf 87970459795468) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597575) (lf 3326223) (lf 1044949469739221004) (lf 1597575)) (node (lf 10847144912192639614982) (lf 139648916504640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1144019321196298398) (lf 9297978762848117375020) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714764448) (lf 1099000915631702052) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1138699) (lf 3506497) (lf 828759099197292592) (lf 1138699)) (node (lf 15772115115) (lf 900799095143661584) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 954865381221597242) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004648) (lf 1044951124375568440) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 936836693155233928) (lf 3277173) (lf 8560226089090658467876) (lf 936836693155233928)) (node (lf 1369129474381414440) (lf 927825091357048856) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027448525) (lf 9298167929425630068808) (lf 14027448525) (lf 14027448525)) (node (lf 16040960177) (lf 6493992579054663139336) (lf 16040960177) (lf 16040960177))) (node (node (lf 1269907) (lf 1008913529518686238) (lf 7674728336952530599984) (lf 1269907)) (node (lf 1515577) (lf 9371873817837565493278) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 122607358050316) (lf 8120967257) (lf 8120967257)) (node (lf 17114816747) (lf 101165807632396) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 747675607495917582) (lf 4630683653)) (node (lf 57727649128487) (lf 1144026466477916236) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 950356289807319082) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270329483268) (lf 3359055) (lf 107762877497404) (lf 9887797121270329483268)) (node (lf 59926672416805) (lf 9371864802941729341456) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9371873833230728282170) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 130856044576828) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220755) (lf 878285499884830736) (lf 1044926379994873894) (lf 1220755)) (node (lf 32439284424723) (lf 9371873814539030609944) (lf 32439284424723) (lf 32439284424723)) (node (lf 696403) (lf 1144026463994839116) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 765686707470549000) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 94562496806956) (lf 9002947957855609290808) (lf 10551960982613777399822)) (node (lf 1531963) (lf 774711502937882664) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 129756532932620) (lf 679963) (lf 679963)) (node (lf 139105000128748) (lf 1071946878649925644) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 747678906030800916) (lf 11208302727)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 9372080991117006307372) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 950357389721616432) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 3391835) (lf 8707610890496253411364) (lf 10671480971)) (node (lf 129754184655012) (lf 7822131139562495524888) (lf 129754184655012) (lf 129754184655012)) (node (lf 1062970472298815684) (lf 954875276826345536) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16980484331) (lf 1062977069569114216) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282175639) (lf 1008885487811190800) (lf 828755793951522858) (lf 12282175639)) (node (lf 16443138213) (lf 9371702681051725103134) (lf 16443138213) (lf 16443138213)) (node (lf 9002984002601856041108) (lf 9372081019704308629600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549861) (lf 882780298319200264) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780625) (lf 107214598045750) (lf 1099005860212703292) (lf 10805780625)) (node (lf 1126004372998013082) (lf 9297996775047603634216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 1062965520066510862) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 1071950177184858124) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 104457765879820) (lf 155655)) (node (lf 11611218085) (lf 113260637044800) (lf 11611218085) (lf 11611218085)) (node (lf 69823216705567) (lf 927833890268758056) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 130856850292846) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454789) (lf 3277113) (lf 765703206855852070) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 9371702673355143708688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 9371864823832450269238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1004407182454145074) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750796) (lf 3309933) (lf 8560118002699601379364) (lf 10035389090457605750796)) (node (lf 16040583311) (lf 7379517368183718068248) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 7822338331533634011208) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 7674485120582419595272) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715631349897) (lf 107212585238552) (lf 8560118009296671146032) (lf 101715631349897)) (node (lf 105015777091763) (lf 86869472182302) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 1098994316682887176) (lf 2023647) (lf 2023647)) (node (lf 8121131065) (lf 828740400519954444) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335443) (lf 3522833) (lf 1099005860212703244) (lf 1335443)) (node (lf 127005875314855) (lf 927851487487967304) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356228145) (lf 9297996777246626889772) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 950357389050527782) (lf 876645) (lf 876645))) (node (node (lf 10403045515) (lf 3227973) (lf 1044931881311469616) (lf 10403045515)) (node (lf 26941055131685) (lf 1008885487811166224) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 1144016568389730362) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757233557544) (lf 1071979319209607224) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 936845490254913672) (lf 3449251) (lf 9003056033251550101540) (lf 936845490254913672)) (node (lf 11215908654132547092496) (lf 1134990677303099416) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206735) (lf 9372081006510169096264) (lf 15101206735) (lf 15101206735)) (node (lf 15906709713) (lf 8560027915313891016712) (lf 15906709713) (lf 15906709713))) (node (node (lf 12550627475) (lf 819747502097350696) (lf 1062947375842558002) (lf 12550627475)) (node (lf 31339772715033) (lf 1008893186003435550) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 122607894986764) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 127554087092236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 792711603769704462) (lf 13221568645)) (node (lf 31339370061861) (lf 1135020368882270286) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1004403883382341674) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794827) (lf 3539279) (lf 130852622024764) (lf 43432789794827)) (node (lf 33538124849165) (lf 9371873810140984098832) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 9371954898024021098554) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 1004410481794383934) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 774698305241579536) (lf 8560226090190170095654) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 9298167903037351002136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 9298167932724164952142) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 792708305234821128) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014166282395) (lf 918841537910636588) (lf 1098982770468175932) (lf 105014166282395)) (node (lf 33539064487963) (lf 819747495453573160) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810643) (lf 134155384815628) (lf 1810643) (lf 1810643)) (node (lf 139104597410012) (lf 855775192826560524) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 8707655917696434176020) (lf 11208417415)) (node (lf 128104984289447) (lf 9297843639466133225488) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 837769594302578742) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1004403883784994864) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955783) (lf 3440993) (lf 765702100633337892) (lf 113810124955783)) (node (lf 16040468651) (lf 6346436649659320827928) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 1144026463994478656) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1071986467847127148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282224791) (lf 107212048367632) (lf 9002839863767970807850) (lf 12282224791)) (node (lf 16443187349) (lf 9371720695450234617886) (lf 16443187349) (lf 16443187349)) (node (lf 680007) (lf 950350789967396872) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 1071931485487333384) (lf 2023543) (lf 2023543))) (node (node (lf 1008894837821472912) (lf 102265520652346) (lf 7674728344649111994430) (lf 1008894837821472912)) (node (lf 68723570860077) (lf 927833887450071080) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 1004399483859370004) (lf 8389402717) (lf 8389402717)) (node (lf 8523817057) (lf 96761050169356) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 129749620326412) (lf 1106053)) (node (lf 15369347237) (lf 123156241842240) (lf 15369347237) (lf 15369347237)) (node (lf 140200551866551) (lf 1008898683561574440) (lf 140200551866551) (lf 140200551866551)) (node (lf 2089183) (lf 950356289404665892) (lf 2089183) (lf 2089183))) (node (node (lf 110512261177481) (lf 3195197) (lf 792727003643379754) (lf 110512261177481)) (node (lf 10994736881380184383522) (lf 9371720687753653223440) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035269) (lf 1008906380142968886) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1062965522482430002) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 3244399) (lf 882795691481989156) (lf 97316511015049)) (node (lf 1071961176731336846) (lf 9297978751853001097240) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523123217) (lf 9371864833728054919240) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958119) (lf 792721504474628104) (lf 1958119) (lf 1958119))) (node (node (lf 7969714099905612644488) (lf 878296495940796446) (lf 882802288551755824) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 9298059819944828796958) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 14966587404) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 765693303332175884) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3277077) (lf 792721504877281294) (lf 872488965)) (node (lf 8486322021408760414342) (lf 109964249989192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575929) (lf 927836086473326636) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 122606687060006) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3408201) (lf 1062947379332612146) (lf 13624500363)) (node (lf 33538124898341) (lf 7527172381168909221904) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 9371846811632964010042) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 122608297689148) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 3219847) (lf 792724797909237798) (lf 12013756563)) (node (lf 11879653521) (lf 9298059816646293913624) (lf 11879653521) (lf 11879653521)) (node (lf 15101206733) (lf 8265096220299510841420) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 6789149491433807593480) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 120957017735316) (lf 1008913530189774888) (lf 1044936275599523896) (lf 120957017735316)) (node (lf 66524816023593) (lf 9372080983420424912926) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 116011227922444) (lf 15101272265) (lf 15101272265)) (node (lf 8389566525) (lf 792723697592205324) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1105927) (lf 3260709) (lf 936826793187835918) (lf 1105927)) (node (lf 57728185999397) (lf 1135023667417153620) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 954857687056285740) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 1004407181917274154) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365067) (lf 3424597) (lf 1098992669026058320) (lf 87420906365067)) (node (lf 97318390292645) (lf 1008885489422041104) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 918844280247222336) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 1062972120357503038) (lf 15772246187) (lf 15772246187))) (node (node (lf 1745045) (lf 79169334018064) (lf 792726996932493354) (lf 1745045)) (node (lf 16308953267) (lf 6346436652957855711262) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9372081009808703979598) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 8707655911099364409352) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 8191210140627843104910) (lf 954870334929666092) (lf 1071964470836232252) (lf 8191210140627843104910)) (node (lf 34638576115755) (lf 9297978760649094119464) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 1004399483456716814) (lf 1827019) (lf 1827019)) (node (lf 8523735103) (lf 801734195516096524) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 40133852209157) (lf 3309873) (lf 936830091722719252) (lf 40133852209157)) (node (lf 101716705222821) (lf 711647910256951312) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 918834384642506806) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1004407182319927344) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3195235) (lf 8707628904894762926116) (lf 1187857)) (node (lf 12819243151) (lf 7527028270378879615000) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 1135020364117164096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 87970057125896) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759285257) (lf 1144003925214478352) (lf 1044928579018129450) (lf 31337759285257)) (node (lf 134152768077972) (lf 819742001653530654) (lf 134152768077972) (lf 134152768077972)) (node (lf 581655) (lf 950360685572194312) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 7674728314962298044424) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 918836589504331834) (lf 417827) (lf 417827)) (node (lf 1423205656265465914) (lf 1134999473396121640) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101305045) (lf 1044957719029415956) (lf 15101305045) (lf 15101305045)) (node (lf 8389599297) (lf 1044931877552914444) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1044939574134423564) (lf 1597573)) (node (lf 10846928731713944436742) (lf 138546787123235) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819292319) (lf 1144006672785539112) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 116009483075620) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454313395251101828) (lf 3326269) (lf 882798996190953514) (lf 7379454313395251101828)) (node (lf 12550774955) (lf 8264979093723850162192) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035209) (lf 1144014369366933558) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 122607895019576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817673) (lf 3482023) (lf 1071946878650122276) (lf 114909770817673)) (node (lf 26941055115281) (lf 9297996766251510611992) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 9371873840927309676616) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 882793497022201864) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 900809546275553310) (lf 1071953475719888944) (lf 1269787)) (node (lf 9076653869361651925142) (lf 9298077834343338311710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 122606686879756) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 90170691190796) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 936836692953399310) (lf 1409392645)) (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1135001672419377196) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1044957720237375526) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 3375437) (lf 936849888300892216) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 9371846788543219826704) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 127557509644348) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074117) (lf 3506559) (lf 8560118003799113007142) (lf 46730922074117)) (node (lf 11879686313) (lf 9298077831044803428376) (lf 11879686313) (lf 11879686313)) (node (lf 123709085524113) (lf 1008918474770874444) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857454665904) (lf 8707610875103090622472) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14765260948) (lf 878301994438541356) (lf 8707718987882426777656) (lf 14765260948)) (node (lf 12416639145) (lf 7379472340983537303592) (lf 12416639145) (lf 12416639145)) (node (lf 761939) (lf 116012436029452) (lf 761939) (lf 761939)) (node (lf 68727329366077) (lf 882795691481792524) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 1098956382189092878) (lf 2617368583)) (node (lf 57727649128457) (lf 1144037463741677664) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 9298167914032467279916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1044957720505810986) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431687) (lf 3424599) (lf 6789149506826970382372) (lf 113809185431687)) (node (lf 96768634470564) (lf 1143993478646005776) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989769924) (lf 109959216431168) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788191944845590572) (lf 1044951125180874820) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691241495) (lf 927831143100301328) (lf 8560081977201117233194) (lf 3691241495)) (node (lf 12416606373) (lf 7600815249972386922526) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 1144030862041350228) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 7010591485112017682440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805829777) (lf 94568939716652) (lf 1071971067906097212) (lf 10805829777)) (node (lf 138001260109995) (lf 7600896320263237877800) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 122605076447246) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678942) (lf 882798990016725004) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 747687708834709540) (lf 40134926082057)) (node (lf 128105521160357) (lf 6346436645261274316816) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1135007169977516086) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1044957720908464176) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 3228009) (lf 7231916400593078714404) (lf 26939175854089)) (node (lf 11476983951) (lf 9371702677753190219800) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 1135023662652096576) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 828737101985054728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 774708756306296856) (lf 8707718980185845383210) (lf 10330573028832560988168)) (node (lf 34638441930803) (lf 837756400163045406) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 1004407179635572744) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 8781587002582412951560) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 107214866939962) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 900812292504485928) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 122606956314666) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 101159096745996) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 1062950674377408524) (lf 90117)) (node (lf 88255274378863047984037892) (lf 109964249595968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 9298077839840896450600) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 14161281084) (lf 2072797) (lf 2072797))) (node (node (lf 92919001325703) (lf 3506487) (lf 936838893184614436) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 8264898028930557345808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 9371846809433940754486) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 950360688390766642) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 3195245) (lf 828752495416639524) (lf 44533509398541)) (node (lf 12819161231) (lf 9371720692151699734552) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 138546787582016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740300103758) (lf 720654014831771656) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 88520954912905) (lf 927848735823216664) (lf 828759092486406192) (lf 88520954912905)) (node (lf 93696104730989123407855654) (lf 927828389891932190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 1004417075240370184) (lf 2023635) (lf 2023635)) (node (lf 66528440393785) (lf 738668406630367244) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1204363) (lf 3375377) (lf 1062963868517138444) (lf 1204363)) (node (lf 12282306727) (lf 139651063988288) (lf 12282306727) (lf 12282306727)) (node (lf 35738356260921) (lf 9371765739143089799212) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714698912) (lf 950352991003951142) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1006739467) (lf 3547567) (lf 96767761154096) (lf 1006739467)) (node (lf 15771984011) (lf 918813493921579024) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769480) (lf 1008908577555349562) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 1044957721445335096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936845489248256136) (lf 3309941) (lf 8707800041680603316260) (lf 936845489248256136)) (node (lf 1369121227708629008) (lf 954846689523925016) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573321) (lf 9371954905720602493000) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040927441) (lf 6789140484234552836104) (lf 16040927441) (lf 16040927441))) (node (node (lf 1269899) (lf 107212987891742) (lf 8707746005082144538672) (lf 1269899)) (node (lf 35737953558569) (lf 954849990474891294) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 116010422517772) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 10737909772) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 765690006005432334) (lf 4630814725)) (node (lf 31338833174537) (lf 1144026468625399884) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1004399485335765034) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3408207) (lf 114359947362364) (lf 1171471)) (node (lf 33538393350157) (lf 8265069165716397735952) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 9298113878533520130106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 130856849883196) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 878288798419763216) (lf 1062940778772791334) (lf 10268876933)) (node (lf 63225878470707) (lf 8265096191712208519192) (lf 63225878470707) (lf 63225878470707)) (node (lf 679955) (lf 9372081008709192351820) (lf 679955) (lf 679955)) (node (lf 16846332147) (lf 7674611221371986198536) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777367054) (lf 107213926957100) (lf 8707908139066776682552) (lf 10551960982613777367054)) (node (lf 34638710399027) (lf 9297933724652820332584) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 129757338238988) (lf 614427) (lf 614427)) (node (lf 139105000128732) (lf 1098968476816801804) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 6494019607249497178132) (lf 13355786375)) (node (lf 128104447402149) (lf 684626312492679184) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912811079) (lf 837769590544482358) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 1004400585250062384) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 3318163) (lf 8781397866791225835556) (lf 113810124955787)) (node (lf 11879669927) (lf 711652312061558808) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 1008918473160097856) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 1062977070374420584) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546515) (lf 1008913528579162128) (lf 7010591503803715354666) (lf 10671546515)) (node (lf 16443138197) (lf 774706001621647390) (lf 16443138197) (lf 16443138197)) (node (lf 9003002017000365523092) (lf 1144052852273938552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 936823494652952584) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813465) (lf 1008913531129298998) (lf 1071986461069115452) (lf 15100813465)) (node (lf 1126002723126591642) (lf 9371783751342576058408) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 1071979316391034894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849849) (lf 1098971775351734284) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 107756703416332) (lf 155659)) (node (lf 11342749829) (lf 113262784528448) (lf 11342749829) (lf 11342749829)) (node (lf 69823216672799) (lf 9371873823335123632168) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 134155385176180) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3326265) (lf 792724804620124198) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 774698305040252944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 927841586850152502) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 950367285460631602) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750792) (lf 3342701) (lf 8707691955289546227748) (lf 10035389090457605750792)) (node (lf 855780697633505422) (lf 7527091320773662916632) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 8265060189303468556360) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958123) (lf 666607515668217864) (lf 1958123) (lf 1958123))) (node (node (lf 119307817394313) (lf 1135014318682636312) (lf 8707691961886615994416) (lf 119307817394313)) (node (lf 101717107957927) (lf 1134993975837982750) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 116008006303756) (lf 1826967) (lf 1826967)) (node (lf 66528306077753) (lf 78069352218636) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 3178773) (lf 1071986461069115404) (lf 1597587)) (node (lf 12282290311) (lf 1008916278633300040) (lf 12282290311) (lf 12282290311)) (node (lf 4362592313) (lf 9371783753541599313964) (lf 4362592313) (lf 4362592313)) (node (lf 942181) (lf 950360687585460262) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3293509) (lf 1062946279820984368) (lf 11476787339)) (node (lf 33538393350187) (lf 79172890787856) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214667) (lf 7527172404258653405242) (lf 5302214667) (lf 5302214667)) (node (lf 15638257865) (lf 1098994319904112696) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 3473785) (lf 8781713118765142343716) (lf 3422724115)) (node (lf 11879686313) (lf 1143997876692058136) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 8265069198701746569292) (lf 14027448465) (lf 14027448465)) (node (lf 15906709681) (lf 8707601867903835865096) (lf 15906709681) (lf 15906709681))) (node (node (lf 12550627467) (lf 92369916002344) (lf 855785088431390776) (lf 12550627467)) (node (lf 66524279136297) (lf 9298167906335885885470) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 5570527244) (lf 15101272277) (lf 15101272277)) (node (lf 8389615725) (lf 129753110380556) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 7674638246268285353998) (lf 11074183301)) (node (lf 26940786647049) (lf 1144027568137027662) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 927836089292013612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 116009885728810) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794823) (lf 3244369) (lf 134151156957244) (lf 43432789794823)) (node (lf 59927477723173) (lf 954842293893496848) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 1135009369001230394) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1004417078864248894) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 878296495001272336) (lf 8781695105466144456742) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 1134990677303558168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 9371954909019137376334) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 7010555456314998652936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282383) (lf 927836092177694764) (lf 936856480001851452) (lf 105014166282383)) (node (lf 67624059232307) (lf 7527091329569755938856) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810635) (lf 122606285078542) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 936839987327189004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 828743699323617300) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 9371630615761105649680) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 9297996782744185028662) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 96762593771568) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706439) (lf 3473761) (lf 7010528450110397169700) (lf 13892706439)) (node (lf 12819243175) (lf 6715371531134182948888) (lf 12819243175) (lf 12819243175)) (node (lf 61028197523471) (lf 954876376337989696) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 1099008065611399276) (lf 16980484325) (lf 16980484325))) (node (node (lf 12282159239) (lf 1134986279256350736) (lf 855777391849996330) (lf 12282159239)) (node (lf 16443023509) (lf 6863008537417445982238) (lf 16443023509) (lf 16443023509)) (node (lf 974931) (lf 950352988990685192) (lf 974931) (lf 974931)) (node (lf 8523817079) (lf 1098953083654209544) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 107214866481210) (lf 8707800059272789360708) (lf 303139)) (node (lf 68723839311917) (lf 954855485616947240) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 1004403881905946644) (lf 6241820749) (lf 6241820749)) (node (lf 8523817025) (lf 855780690384781324) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 130849266171916) (lf 1138821)) (node (lf 15369281669) (lf 123158389325888) (lf 15369281669) (lf 15369281669)) (node (lf 12819325087) (lf 9298167911833444024360) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 1004399484933111844) (lf 1826975) (lf 1826975))) (node (node (lf 110512261243017) (lf 3244349) (lf 801734202898137130) (lf 110512261243017)) (node (lf 10994736873683535806474) (lf 819734301314039824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455598217) (lf 9298167919530025418806) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1071972721737187378) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3260783) (lf 936838887815741476) (lf 114908697059465)) (node (lf 1071961176328683662) (lf 837753097870065688) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412305) (lf 8265069196502723313736) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 828750301493657608) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 878304192522305566) (lf 936845484885508144) (lf 7969822190145161576596)) (node (lf 135802505322675) (lf 9371846796239801221150) (lf 135802505322675) (lf 135802505322675)) (node (lf 9076798002143725928598) (lf 116009482878988) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 792714901499052044) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 828750301896310798) (lf 1409359877)) (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 954857684640202796) (lf 4362575921) (lf 4362575921)) (node (lf 942187) (lf 1004407181648838694) (lf 942187) (lf 942187))) (node (node (lf 909820593553129611) (lf 3424585) (lf 101165807665208) (lf 909820593553129611)) (node (lf 24741897609229) (lf 7822320286348798918672) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 7600977394952135344186) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 116011630624828) (lf 15638012073) (lf 15638012073))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 1450153) (lf 9371846792941266337816) (lf 1450153) (lf 1450153)) (node (lf 123709085556881) (lf 954875279242330188) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723297968) (lf 747672308961034248) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 120957017735316) (lf 92369916461096) (lf 1062950674377441336) (lf 120957017735316)) (node (lf 66524816023577) (lf 6715389554328785485864) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 122608297689100) (lf 15101272217) (lf 15101272217)) (node (lf 8389501021) (lf 828752495148040204) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1044913185855340558) (lf 1006706695)) (node (lf 57727112224777) (lf 123158389522528) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 9298113870836938735660) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 950367284923760682) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956875) (lf 3473749) (lf 1099005863165591656) (lf 9731956875)) (node (lf 130304007577771) (lf 9298167898639304491024) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 927851479636181056) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071979319612260414) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 107212047908880) (lf 7010555475006696325162) (lf 1237015)) (node (lf 12550824083) (lf 6862945487022662680606) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1008922872817385556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316500) (lf 801715504489578504) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8191210140627843072142) (lf 1008900885470511148) (lf 1098986069003108412) (lf 8191210140627843072142)) (node (lf 94905178124558541550600218) (lf 9371765736944066543656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 950357387439915022) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 828755793682972684) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 1044916484390223892) (lf 22541666230281)) (node (lf 97318121808009) (lf 711647914015047696) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 927841584031465526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 950367285326413872) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3228003) (lf 8781415881189735350308) (lf 9346855575561)) (node (lf 16040583345) (lf 7822176175558769311768) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 1144027563506122816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 738665108095467528) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330428896601853558792) (lf 1143993478645571600) (lf 1062942977796046890) (lf 10330428896601853558792)) (node (lf 134152365310100) (lf 9297978755151535980574) (lf 134152365310100) (lf 134152365310100)) (node (lf 974871) (lf 1004403881100640264) (lf 974871) (lf 974871)) (node (lf 17114783987) (lf 8560172030501967134728) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351843) (lf 927848738104918074) (lf 1351843) (lf 1351843)) (node (lf 1423205656064114732) (lf 1144006672785080360) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101305037) (lf 122606553661476) (lf 15101305037) (lf 15101305037)) (node (lf 8389402689) (lf 1062946276330831884) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 1062953972912341004) (lf 1138823)) (node (lf 10847144912192706764834) (lf 138549404860480) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325175) (lf 9372080988917983051816) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 122606552842276) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793297612932) (lf 3244351) (lf 1044928582776586282) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 837748703581650960) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 900822184887844922) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1004407182856798264) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559497) (lf 3178869) (lf 1098968476816998436) (lf 114910844559497)) (node (lf 35737416605713) (lf 9371783742546483036184) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 954873080219074632) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 936836692550746120) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080595979) (lf 900827138461597726) (lf 1098975073886765104) (lf 2080595979)) (node (lf 9076626847213796245654) (lf 9371864810638310735902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 116009885581324) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 91270202834956) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 6493992582353198022670) (lf 2483134469)) (node (lf 57727112241189) (lf 112161125761100) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 1144008871808335916) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1062965521677123622) (lf 1990885) (lf 1990885))) (node (node (lf 9887797105876965343236) (lf 3391821) (lf 1044936279357980728) (lf 9887797105876965343236)) (node (lf 59926403964941) (lf 7600977371862391160848) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 9371864826031473524794) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 127558314950716) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243006692703223812) (lf 3539327) (lf 8707691956389057855526) (lf 1243006692703223812)) (node (lf 11879686289) (lf 9371864807339775852568) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 9298167931624653324364) (lf 14027399313) (lf 14027399313)) (node (lf 129757943038128) (lf 8781397851398063046664) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1302559) (lf 878304193461829676) (lf 7674728341350577111096) (lf 1302559)) (node (lf 12416639129) (lf 7527046293573482151976) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 122609505796108) (lf 761931) (lf 761931)) (node (lf 139105067245805) (lf 936838887815544844) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 7674728318260832927758) (lf 2617434119)) (node (lf 57728185999369) (lf 138549404860536) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1062965521945559082) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671497359) (lf 3473751) (lf 747687702123823140) (lf 10671497359)) (node (lf 1062946280693907620) (lf 9372080975723843518480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697860) (lf 1135017065582231616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429720636300764741676) (lf 1062965523690389572) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893331) (lf 927848735286345744) (lf 8707655929791062081578) (lf 10268893331)) (node (lf 12416606357) (lf 8264898036627138740254) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406084) (lf 9372081013107238862932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549875) (lf 7674674271766769500168) (lf 16980549875) (lf 16980549875))) (node (node (lf 15100813471) (lf 94566053601324) (lf 1098992666072973372) (lf 15100813471)) (node (lf 855786745484361882) (lf 7822257249148155150376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 1004407180038225934) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 936842186350477324) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 765702107344224292) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 6862945479326081286160) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1144014369366474806) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1062965522348212272) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3260777) (lf 8560081973902582349860) (lf 44531361898505)) (node (lf 16040419495) (lf 774702703086764056) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 1144030862041055296) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 74770817318920) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028832560971784) (lf 878296495538143256) (lf 7674728333653995716650) (lf 10330573028832560971784)) (node (lf 31339772796967) (lf 9297996769550045495326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 950367282642059272) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 9002947931467330224136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 9298059825442386935848) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 122607358967856) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 855785088431357964) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1071957873766367244) (lf 155653)) (node (lf 10773348921001831055364) (lf 112161125400640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638576148511) (lf 9371864816135868874792) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 14966587452) (lf 794719) (lf 794719))) (node (node (lf 110512261111943) (lf 3178809) (lf 1044925284241702948) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 756683910288834576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 918834387595395126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1004403883919212594) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 3244397) (lf 7010591500505180471332) (lf 44533509398537)) (node (lf 16040583335) (lf 6863008534118911098904) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 139646433427520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300070990) (lf 6493893499862860808200) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 7010591507102250238000) (lf 101715631349909)) (node (lf 93696104730989123407855638) (lf 954849988058808350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 8121147497) (lf 765690004797243404) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1335435) (lf 3440913) (lf 1071971067906097164) (lf 1335435)) (node (lf 11342766215) (lf 918844288233209928) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 837764092986343468) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976446263456) (lf 950356289538883622) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2885787659) (lf 3178821) (lf 855780696961564720) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 927820693310537744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 102262634971194) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 1062965522885083192) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936845490254913678) (lf 3252619) (lf 8707908128071660404772) (lf 936845490254913678)) (node (lf 1369129474381414416) (lf 1008889885857677336) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027448521) (lf 1135017065582624840) (lf 14027448521) (lf 14027448521)) (node (lf 16040927409) (lf 738665109706276872) (lf 16040927409) (lf 16040927409))) (node (node (lf 1532059) (lf 1135014319085289502) (lf 9003074054247129382960) (lf 1532059)) (node (lf 35737953558553) (lf 9298113863140357341214) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 122607492284428) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 104464342564876) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 7674611224670521081870) (lf 10000343173)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734143692805) (lf 918828890037256236) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 950357389318963242) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204107) (lf 3440975) (lf 127554087092284) (lf 17043571204107)) (node (lf 59927477755949) (lf 927820696129224720) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 1008908579166224442) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 134154579509308) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253525) (lf 756694357259911184) (lf 1071947978161750054) (lf 1253525)) (node (lf 11289668611578869858322) (lf 954846691940007960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 954876378753957966) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 8707628889501600137224) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 900814494413422636) (lf 882809985133166652) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 9371720700947792756776) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 130856849883148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105000063196) (lf 828753594659684364) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 765693304540315668) (lf 10134610055)) (node (lf 101716705222823) (lf 7822104113566684741648) (lf 101716705222823) (lf 101716705222823)) (node (lf 4899528711) (lf 7527109351664846848054) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 828759094029910064) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892706443) (lf 3375457) (lf 6494019616045590200356) (lf 13892706443)) (node (lf 12819243179) (lf 9297870665461944008728) (lf 12819243179) (lf 12819243179)) (node (lf 44535523139655) (lf 112158239719488) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 1071984269629177960) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159251) (lf 89619862323216) (lf 8560118005998136262698) (lf 12282159251)) (node (lf 12416491669) (lf 774706005379743774) (lf 12416491669) (lf 12416491669)) (node (lf 729159) (lf 116007603634184) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1044909887320457224) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100813457) (lf 107214598504502) (lf 1099008059235991612) (lf 15100813457)) (node (lf 35738222026797) (lf 900812289283194920) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 122606285127700) (lf 6510321749) (lf 6510321749)) (node (lf 8523849825) (lf 801737494051029004) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 114354578489356) (lf 548883)) (node (lf 15369314469) (lf 116559171977280) (lf 15369314469) (lf 15369314469)) (node (lf 11732696719620923932726) (lf 954855488033030184) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111941) (lf 3391803) (lf 828753601639153702) (lf 110512261111941)) (node (lf 1400875) (lf 774698308798349328) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8265096208204882935862) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1044951123972915250) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605734408) (lf 3162479) (lf 9002839860469435924516) (lf 10035389090457605734408)) (node (lf 1071961176731369638) (lf 8264961083723387158552) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523155985) (lf 918844283200045128) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 7674512142180183867400) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428072601) (lf 1144021517937393688) (lf 8781478938181588418608) (lf 119309428072601)) (node (lf 105015777091751) (lf 1144001175226941470) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 122605076070412) (lf 2023623) (lf 2023623)) (node (lf 8121032761) (lf 936826793187459084) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 1099008059235991564) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1008916280780783688) (lf 15503646887) (lf 15503646887)) (node (lf 4362592305) (lf 900814488306450476) (lf 4362592305) (lf 4362592305)) (node (lf 827427) (lf 1004403883113906214) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3342661) (lf 1071953479075741744) (lf 13624270987)) (node (lf 26941055131661) (lf 1134986279256588304) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 900822188109135930) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 1099000916973879352) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 3539321) (lf 765703200144965670) (lf 12013707411)) (node (lf 11879686289) (lf 7822320290746845429784) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 927853681478058060) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906513073) (lf 8781388844198808289288) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805797013) (lf 107213658521640) (lf 882806686598266936) (lf 10805797013)) (node (lf 66524279136281) (lf 1134993975838441502) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 14160461836) (lf 14564368585) (lf 14564368585)) (node (lf 8389615677) (lf 747687700647411724) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 828740400788733966) (lf 13221666949)) (node (lf 57727649128485) (lf 1008922877850550356) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 9298086849239174463532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 122606955495466) (lf 1990851) (lf 1990851))) (node (node (lf 9961376916589078724614) (lf 3375445) (lf 936856485370658884) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 9298113855443775946768) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1144016568390189114) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 1044957721847988286) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220741) (lf 878304191582781456) (lf 6567833617236861780010) (lf 1220741)) (node (lf 12550856883) (lf 1143997876692516888) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1135020364117508174) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7674638242969750470664) (lf 2007157) (lf 2007157))) (node (node (lf 8191075032088930599054) (lf 927848737165393964) (lf 1044942872669356092) (lf 8191075032088930599054)) (node (lf 33539064422427) (lf 7600878305864728363048) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056413) (lf 1004393985898496014) (lf 2056413) (lf 2056413)) (node (lf 8523833455) (lf 1062940778772611084) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 1122313) (lf 3211569) (lf 7674674278363839266836) (lf 1122313)) (node (lf 128105521160359) (lf 6715326490739862650896) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 116010288382000) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892837519) (lf 3514795) (lf 7674611236765148987428) (lf 13892837519)) (node (lf 11879637135) (lf 6862945483724127797272) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 1008919572671742016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 1099008066416705644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 1134986279256612880) (lf 882798990016872490) (lf 1253401)) (node (lf 101167016476820) (lf 819741997895434270) (lf 101167016476820) (lf 101167016476820)) (node (lf 679959) (lf 1004399483054063624) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 900822190994817082) (lf 8707908152260916215888) (lf 319523)) (node (lf 1423172670715281452) (lf 1008898681950699560) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8389369941) (lf 116008409333780) (lf 8389369941) (lf 8389369941)) (node (lf 8523620417) (lf 882802288551657484) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 134148203708428) (lf 1204357)) (node (lf 8412490009117514285188) (lf 10939727936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 9371954888128416448552) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 950360687451242532) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3277117) (lf 828755800662409258) (lf 6198790635083801870468)) (node (lf 90068884532266470469812234) (lf 9297978747454954586128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906181) (lf 9371954895824997842998) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1098994319501459506) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817679) (lf 3285391) (lf 1044925280483246116) (lf 114909770817679)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 927851482454802504) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 87970057519112) (lf 2089199) (lf 2089199))) (node (node (lf 7969822186296669536392) (lf 89620801388574) (lf 1044931877553012784) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 7822338308443889827870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 122606552645644) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 81367887151116) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 87970460172302) (lf 2483101701)) (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 1008900880973955116) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 950367284655325222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42332338626571) (lf 3457353) (lf 855785095008075832) (lf 42332338626571)) (node (lf 59926403964965) (lf 900799098364952592) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 7822338323837052616762) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 122608700391484) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 3359103) (lf 801731997163995174) (lf 1220629)) (node (lf 1450129) (lf 7822338305145354944536) (lf 1450129) (lf 1450129)) (node (lf 14027432081) (lf 9298113888429124780108) (lf 14027432081) (lf 14027432081)) (node (lf 1071986469257216176) (lf 7674593206973476683784) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14765260954) (lf 1144021519011135528) (lf 1071957873766400056) (lf 14765260954)) (node (lf 66524279021593) (lf 6862963506918730334248) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 116011630624780) (lf 14564270233) (lf 14564270233)) (node (lf 8389500989) (lf 90163980304396) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1062927584633257998) (lf 2617319431)) (node (lf 31339370061833) (lf 1135030262339436640) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172896167502018) (lf 9371900847131911159852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 950373881993625642) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 3539285) (lf 6272640672762163413028) (lf 87420906365063)) (node (lf 130303739125925) (lf 9371954874934276915216) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 954873077803057216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1099000917376532542) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 900827137522073616) (lf 7231916403891613597738) (lf 2080579607)) (node (lf 16308986035) (lf 756691603112132638) (lf 16308986035) (lf 16308986035)) (node (lf 102762089264516544363790356) (lf 9371954912317672259668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 7674647250169005228040) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 1044949469739221052) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 837761893963087912) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 1004403881503293454) (lf 1826971) (lf 1826971)) (node (lf 140204578824383) (lf 93462515236876) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 1062930883168141332) (lf 40133852274697)) (node (lf 128104984289445) (lf 9297870661063897497616) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1004410480854859824) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854093) (lf 3178857) (lf 6789194542823244169252) (lf 26939175854093)) (node (lf 16040468623) (lf 756688308335345688) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300559) (lf 1008922871206674496) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 765686706262343688) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573011789929414664) (lf 1144021517400522768) (lf 1071950177185005610) (lf 10330573011789929414664)) (node (lf 134152767963284) (lf 9371765731446508404766) (lf 134152767963284) (lf 134152767963284)) (node (lf 103367511432038938879508502) (lf 116007604027400) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 8560226073697495678984) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 1423205656265465900) (lf 7822320299542938452008) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16980386013) (lf 122606687879206) (lf 16980386013) (lf 16980386013)) (node (lf 8120967233) (lf 1098975073886666764) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 936856480001851404) (lf 1204359)) (node (lf 10847144904496058220550) (lf 138546787147840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551833759) (lf 819749694476828716) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 1004407181514620964) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 1062942981286101034) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 9297996761853464100880) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 918836583665762362) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 950367285863284792) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 114910844690577) (lf 3195253) (lf 8707718976887310499876) (lf 114910844690577)) (node (lf 35737416572945) (lf 900803493190172696) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 9371900862525073948744) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960233) (lf 6125057697579801018376) (lf 16040960233) (lf 16040960233))) (node (node (lf 3959676955) (lf 918841536971112478) (lf 7231979457584931782704) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 927828392710619166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 122606955347980) (lf 5973385241) (lf 5973385241)) (node (lf 16980598971) (lf 93469226123276) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 738668408241160206) (lf 4630618117)) (node (lf 31339370061863) (lf 112163273244748) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 900814491527741484) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1098994318696153126) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270329483274) (lf 3440973) (lf 1062950677867495480) (lf 9887797121270329483274)) (node (lf 33538393350181) (lf 918813496874467344) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 927843785873408058) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 129756532932668) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678052057092) (lf 89619861889040) (lf 882796790993616934) (lf 1243039678052057092)) (node (lf 11879653521) (lf 927825094175735832) (lf 11879653521) (lf 11879653521)) (node (lf 15101206673) (lf 9371954907919625748556) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 6494019600652427411464) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 94562295316515) (lf 8707746009480191049784) (lf 10551960965571011592206)) (node (lf 12416524441) (lf 7600833269868454576168) (lf 12416524441) (lf 12416524441)) (node (lf 761883) (lf 127557509644300) (lf 761883) (lf 761883)) (node (lf 139104664527069) (lf 1044925280483049484) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 87970862825492) (lf 9597689991)) (node (lf 97318121824421) (lf 138551552344184) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 1135001672419835948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1071979318270083114) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124972175) (lf 3539287) (lf 7674593222366639472676) (lf 113810124972175)) (node (lf 129754184655018) (lf 711652308303462424) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472298815690) (lf 1144024264971190336) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110016824868412175078228012) (lf 1098994320709419076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671562903) (lf 954852740864573456) (lf 9002803834970951778346) (lf 10671562903)) (node (lf 16443187379) (lf 756691606870229022) (lf 16443187379) (lf 16443187379)) (node (lf 8117540287063797563540) (lf 1135030259722158176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 8560117987306438590472) (lf 16443662549) (lf 16443662549))) (node (node (lf 123705863954585) (lf 107213927415852) (lf 1062977062656868412) (lf 123705863954585)) (node (lf 1126004372998078634) (lf 8264979106917989695528) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 936826793389326350) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 1044928579017981964) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 792723705108496420) (lf 84122371432583)) (node (lf 101716705222793) (lf 756683906530738192) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 7527172402059630149686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1071979318672736304) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398543) (lf 3309929) (lf 8707655926492527198244) (lf 44533509398543)) (node (lf 12819193999) (lf 7527046284777389129752) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 123153356161088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 855758700151930888) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 878304192119652376) (lf 8707746001783609655338) (lf 84122774184073)) (node (lf 34638441930791) (lf 9371783745845017919518) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 936823494854443016) (lf 2023641) (lf 2023641)) (node (lf 1144050111280365750) (lf 8781695088973470040072) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 55528088969221) (lf 1135014320964337722) (lf 55528088969221) (lf 55528088969221)) (node (lf 69823350956091) (lf 9371846801737359360040) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 122607493185586) (lf 1810645) (lf 1810645)) (node (lf 3219847) (lf 882806686598234124) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 1098979471933243404) (lf 90119)) (node (lf 10773348923200854310916) (lf 112163272884288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216705591) (lf 8265069178910537269288) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 122608298491966) (lf 778319) (lf 778319))) (node (node (lf 84122371432581) (lf 3211577) (lf 1062939682751217700) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 9297915697060171284496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 9298077847537477845046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 116010422599730) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 3260781) (lf 7674674287159932289060) (lf 10035389073414974177288)) (node (lf 16040386703) (lf 819738699360550936) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 1144052852273938496) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 639585917903945736) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715094446217) (lf 89620399194136) (lf 7231952435987167510576) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 1008893184392560670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 1062965519663857672) (lf 1827015) (lf 1827015)) (node (lf 8121131113) (lf 792711602964119564) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1597579) (lf 3457297) (lf 1062977062656868364) (lf 1597579)) (node (lf 15503532199) (lf 927851485340483656) (lf 15503532199) (lf 15503532199)) (node (lf 4362592317) (lf 837764096744439852) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 1004399485067329574) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3195205) (lf 936845490254381104) (lf 2885804043)) (node (lf 1417261) (lf 954842291477413904) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1135009369000771642) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 1071972722139840568) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 8781695104366632828964) (lf 7674638256168252850312)) (node (lf 1369129474381381648) (lf 83570937298968) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858284177) (lf 1144024264971583560) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040730801) (lf 7674584199774221926408) (lf 16040730801) (lf 16040730801))) (node (node (lf 12550660251) (lf 1144021518340046878) (lf 1044932977064640562) (lf 12550660251)) (node (lf 66524816023607) (lf 9371900839435329765406) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 116010825220108) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 114359947362316) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 6789194530728616263694) (lf 11074084997)) (node (lf 57727112241161) (lf 113262784872526) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 9298077842039919706156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 950360687853895722) (lf 1990891) (lf 1990891))) (node (node (lf 43432789811215) (lf 3457359) (lf 129753110380604) (lf 43432789811215)) (node (lf 59926672416781) (lf 9298086833846011674640) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 9298167921729048674362) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 134155384815676) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295441557) (lf 774708755769425936) (lf 1098969576328626214) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 1008889887468552216) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 1008919574282502222) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 6789194527430081380360) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521357615247) (lf 900827139401121836) (lf 1062953972912341052) (lf 88521357615247)) (node (lf 33539064487979) (lf 6863008542915004121128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 134154579509260) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 91263491948556) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 792714902304587796) (lf 11208351879)) (node (lf 97318121824393) (lf 684626316250775568) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 8264979114614571089974) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 950360688256548912) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3408225) (lf 6789167521225479897124) (lf 10671480967)) (node (lf 11879669903) (lf 9371657641756916432920) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806791) (lf 1135019264605519936) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639757) (lf 1099005866588143720) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546503) (lf 79172890812432) (lf 8707691958588081111082) (lf 10671546503)) (node (lf 16443187365) (lf 9297933719155262193694) (lf 16443187365) (lf 16443187365)) (node (lf 729111) (lf 122604673400840) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 1062924286098374664) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 123705863905425) (lf 1144021519950659638) (lf 1099009158747635772) (lf 123705863905425)) (node (lf 68723839311931) (lf 918826688061112360) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321741) (lf 1004393986301149204) (lf 6510321741) (lf 6510321741)) (node (lf 8523849793) (lf 828759092217905164) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 127550328635404) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 116561319460928) (lf 11611185285) (lf 11611185285)) (node (lf 12819325111) (lf 9298113868637915480104) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 950352990869733412) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3178813) (lf 91270203015206) (lf 110511187435657)) (node (lf 10994520700901422022666) (lf 9297933711458680799248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455614601) (lf 9298113876334496874550) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1044957721042681906) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417992841) (lf 3211631) (lf 855774093315112996) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 819738703118647320) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 9298077857433082495048) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 765699906710355976) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 774708756708950046) (lf 855780690384879664) (lf 6789122479188201341064)) (node (lf 105015777091735) (lf 900806794946347038) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 122605478772748) (lf 1630359) (lf 1630359)) (node (lf 113643491687329514818043960) (lf 1062927584632881164) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1089541) (lf 3227925) (lf 738678309348737038) (lf 1089541)) (node (lf 15503515783) (lf 109962102505544) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 918828887084367916) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 116009617293350) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3375433) (lf 97867272781874) (lf 11476885643)) (node (lf 59926672416811) (lf 1143993478645547024) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 9298059835337991585850) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 116011227922492) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3187075) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 1450157) (lf 900803496411463704) (lf 1450157) (lf 1450157)) (node (lf 14027432137) (lf 9371873843126332932172) (lf 14027432137) (lf 14027432137)) (node (lf 15638077617) (lf 6494001586253917896712) (lf 15638077617) (lf 15638077617))) (node (node (lf 10738679956) (lf 1008898686447255592) (lf 936849882932019256) (lf 10738679956)) (node (lf 35737953443865) (lf 1144001175227400222) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 14965768204) (lf 14564368537) (lf 14564368537)) (node (lf 8389566573) (lf 765702099425329164) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 8707691943194918322190) (lf 13221798021)) (node (lf 31338833158153) (lf 116561319755860) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 9371873825534146887724) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 950363986388828202) (lf 1990819) (lf 1990819))) (node (node (lf 9961593089371192508422) (lf 3391829) (lf 1044949473497514064) (lf 9961593089371192508422)) (node (lf 59927477723149) (lf 9371900831738748370960) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871749) (lf 9372080998813587701818) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1062965523287736382) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 89619861864464) (lf 6789194546121779052586) (lf 14295408773)) (node (lf 12282388627) (lf 9372080980121890029592) (lf 12282388627) (lf 12282388627)) (node (lf 64327672045589) (lf 1144027563506466894) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 8560081958509419560968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104918) (lf 954857689941966892) (lf 1062957271447273532) (lf 8191210140627843104918)) (node (lf 67624059232299) (lf 819747499211669544) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810587) (lf 950352989393338382) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 792726996127137804) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 40133315338247) (lf 3244337) (lf 855765297222090772) (lf 40133315338247)) (node (lf 128104447402121) (lf 6862900443329807499280) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 900819985864589366) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 122607358148656) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3539297) (lf 8560054952304818077732) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 756688304577249304) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 113257751363648) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 639585914816921608) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 1135014318145765392) (lf 936842186350624810) (lf 13745439023113)) (node (lf 134152768077988) (lf 8264961087021922041886) (lf 134152768077988) (lf 134152768077988)) (node (lf 974919) (lf 950357387037261832) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 7674701293364533772296) (lf 8523800679) (lf 8523800679))) (node (node (lf 352291) (lf 900827140340645946) (lf 352291) (lf 352291)) (node (lf 11658900736126696767532) (lf 92367030321192) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389369933) (lf 1004407180440879124) (lf 8389369933) (lf 8389369933)) (node (lf 8389599329) (lf 936845484885409804) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 936853181466918924) (lf 1335429)) (node (lf 1368103) (lf 13087211584) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 1134999473396580392) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 1004403882979688484) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3309885) (lf 93469226270762) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 837748699823554576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595131529) (lf 1135007169977974838) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 116010825252920) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773257) (lf 3342703) (lf 1062939679261163556) (lf 97317584773257)) (node (lf 35737416605737) (lf 837753101628162072) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388905489) (lf 9298086864632337252424) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958095) (lf 855771899257929736) (lf 1958095) (lf 1958095))) (node (node (lf 7969822190145161560200) (lf 107212987432990) (lf 1062946276330930224) (lf 7969822190145161560200)) (node (lf 9076653869361651925158) (lf 918821193455861790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 116009617113100) (lf 6510288981) (lf 6510288981)) (node (lf 17114833147) (lf 1062930883167813644) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 855771899660582926) (lf 4630585349)) (node (lf 31338833174565) (lf 1144024267454660680) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 94566053576748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 1004410480183771174) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3539273) (lf 882806692772347960) (lf 42334217707533)) (node (lf 33538124898317) (lf 9298059812248247402512) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 918836586618650682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 116012436029500) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 3383707) (lf 828753594928267302) (lf 46730922074131)) (node (lf 97318390276241) (lf 918817894920978456) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206729) (lf 9371900864724097204300) (lf 15101206729) (lf 15101206729)) (node (lf 130857723101360) (lf 8560036922513145774088) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14765211796) (lf 819749701120606252) (lf 1098979471933276216) (lf 14765211796)) (node (lf 11511308769138242404392) (lf 774711499179786280) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1008925627771322520) (lf 122608700391436) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8389369917) (lf 855774093314916364) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 1071934784022216718) (lf 4764803079)) (node (lf 57728186064937) (lf 1135030264486920288) (lf 57728186064937) (lf 57728186064937)) (node (lf 7822338331541218279556) (lf 1008900882584829996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1044951123436044330) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3359063) (lf 6494001601647080685604) (lf 9731956871)) (node (lf 130304007577765) (lf 1134986279257047056) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1008916274136809536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 950373883738456132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 918841536031588368) (lf 7674638261661448142890) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 7527028273677414498334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 1135023662652391508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936103172250566740) (lf 828737102253850632) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805829785) (lf 94566053412899) (lf 1062963868517138492) (lf 10805829785)) (node (lf 105015911276699) (lf 7527109343968265453608) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 116008006680590) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 855777391849848844) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 9002947938064399990804) (lf 40134926016521)) (node (lf 101716168319113) (lf 9371657637358869921808) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 100063611715638) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 936845485086998576) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3211625) (lf 792723698397610020) (lf 44531361898509)) (node (lf 12819194023) (lf 9297915701458217795608) (lf 12819194023) (lf 12819194023)) (node (lf 114912858267791) (lf 116556286296128) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 792708304429219848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 878288798956634136) (lf 1098971775351881770) (lf 10330573028832560988180)) (node (lf 1499191) (lf 837756396404949022) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 122604673794056) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 8707800026287440527368) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8265042157312772997160) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 116009886548010) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 97860561813516) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1062957271447273484) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 138551552344128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325151) (lf 819749698234925100) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 1004410480049553444) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767399556) (lf 3375425) (lf 1098971778305130538) (lf 7379454317793767399556)) (node (lf 12550758539) (lf 9371783738148436525072) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 927843783054721082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1004410481391730744) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 792721505079378056) (lf 3228021) (lf 7674728330355460833316) (lf 792721505079378056)) (node (lf 11215908654132547092496) (lf 918817891968090136) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573325) (lf 1008916275747618888) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040960209) (lf 6272631650169745866760) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302683) (lf 927848736225869854) (lf 7674701315354766327856) (lf 1302683)) (node (lf 9076653868811560468630) (lf 9298086841542593069086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 116010288283660) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 96767761055756) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 8707601871202370748430) (lf 2483200005)) (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1099000915765919782) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270128132100) (lf 3457357) (lf 1098979474886524984) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 9298077826646756917264) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 9298086856935755857978) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 129757338239036) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268876947) (lf 734170311808974864) (lf 936839987327369254) (lf 10268876947)) (node (lf 1466419) (lf 9298086838244058185752) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 1135019264605880396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399830) (lf 94568939257900) (lf 8707800052675719594040) (lf 10551960982613777399830)) (node (lf 101717040758936) (lf 8264916056523206393896) (lf 101717040758936) (lf 101717040758936)) (node (lf 680011) (lf 127558314950668) (lf 680011) (lf 680011)) (node (lf 1139548161054703836) (lf 1062939679260966924) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 936836693356052500) (lf 10134560903)) (node (lf 101716168335525) (lf 139651063988344) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 1144008871808794668) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1098994318964588586) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892722831) (lf 3359067) (lf 8560036937906308562980) (lf 13892722831)) (node (lf 129753983303844) (lf 7526983234382605828120) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472097464516) (lf 927853678659469376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788191944442740780) (lf 1062965524495695952) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268893319) (lf 954870333050617872) (lf 801734196187250730) (lf 10268893319)) (node (lf 12013838485) (lf 9297915704756752678942) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834406036) (lf 1144037459111116896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8707691939896383438856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123705863954577) (lf 100066497396790) (lf 1071984262045827132) (lf 123705863954577)) (node (lf 1126004372998078618) (lf 837761897721184296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 1044957718626762766) (lf 1663131) (lf 1663131)) (node (lf 1148553160883421374) (lf 1062942977795899404) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 92918464454791) (lf 3408183) (lf 828752502127525924) (lf 92918464454791)) (node (lf 128105521225897) (lf 7527028265980833103888) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 900819989085880374) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1098994319367241776) (lf 1892455) (lf 1892455))) (node (node (lf 26939175837705) (lf 3342697) (lf 9002803831672416895012) (lf 26939175837705)) (node (lf 16040583339) (lf 774702706844860440) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 1135030259721961536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300103782) (lf 936823494652559368) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 88520954929289) (lf 107212584779800) (lf 8707908131370195288106) (lf 88520954929289)) (node (lf 34638307680295) (lf 900806791725056030) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 950373879711924232) (lf 1777815) (lf 1777815)) (node (lf 8121147509) (lf 9003074032256896827400) (lf 8121147509) (lf 8121147509))) (node (node (lf 10773096719422698307588) (lf 1144021520219095098) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356211743) (lf 8265060171711282511912) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 116010826072120) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 936849882931986444) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p33366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c1b08f5b1eaa10bc1e18f6f05fa0bdc78481231e6a03d411e8a7ca4af24c4436522f86923d347a181ef06ce0d847ad8f551ec63bfc21783c724ad24064808292921748bc14948099012242a934c92f10a9499e10e80591e1149964008858a4c71aec14852618d861b142f14909869224247a6525f8642497642a892f10d548ee219832092133bfc05282ad051d226e42b83f19262218a1a4c34907e20bac7b743f18692242444d83f0921307bc3a9489b8ea612961e28f6287e3129478689090692097491c8f7111363dec2a8866524763d6c7b1842318861ec41f888931002247c3ab878b24b31cac7ba489b86921294786890924763d6c1b08eff1eaa3d8c09583c306f2108c1a288750ff2223c1f682b70ea70b8c7a1434986923d8a206c12b06890d263a98f6f06923dec20683c306c23d52206c9091e6a1d4c7b792591e8648ec7ad842306fa07b417482e71ef23c24342805904422164400889b0fa2103292dc80510f54966484923b1eb61d4c7b784231e6a07b41e28eff24af029415b83ed051e491648d888e8ea73d8c3a982e51e860adc77f490385e23c22444c333176d1d4e484923b244222241a48f7b1e6a242491d8f5b06c23d541bd83c7183a103c61243499e6a129478689090e9a1d4c7b183491eea09d491c8f710aa21cac62143499ec61ec4484923b1eb61e2c32c82450d060d2435048fb8876013c33e8458910f10ec027867d08b50d26484923b1eb61e2c32c837d1ede0d247aa84a51e1a07cc47b87fd1122240c48e87570ea215342a886330e7a3dc421d804f0cfa117425c8f63110e3ddc36e82b911130b947a148879ec60ddc77f922107e20fd41e082b706ae3d0c01186c705491d4e79a84a51e1a242491d8f5b0ea608cc13a8f750cb21e2c34188870a9a15447b8843b009e19f422d84750d4a23ec402888924420eda443cf350ea609d47ba890924763d6c3c5865904663d8c91083b7110e1ff448e87b10ead1d4e484923b1eb648e47b886650ea63dd43c58683048a491492ac8550ff2494e47a86a0a48b3d6c1228683106707b410d4807900e20ca3a9c4a51e1a242491c8f710aa21d4a621ceff1ee235fc7bb84db09820b3c62185fd0ac5246e49788608ea73d8c77f8f710e9a1cac7bb84db0f7213041678c47188617f43e4434983da1294786890924763d6c095873f06f60d2443a87f91236491491c8f710cca15443c48752a48b242491d8f5b06f607b439f84a51e1a04ac1a488770ffa215c11982751eea1a0c10d44a5921207cc02592451eee19dc10a827506be0dac7ba8f631eaa3dec32c87b10949494642b924d926221da252c73f03e2242491d84a51eb5491677f92451e86012c484923b1eb60d7c1b58f631eaa3dec16787b903e21cfc32f924d24721296119825d04ea3cd47ba837b0f161d4448d87f910aa21d4252924f80120d22926cf7b0daa242491d8f5b03e63dc426d84c1249a085413a8f750f163112926c90924763d6c338820d1eea2eec12282e31e69491605282bb248a3d8a270c57f0739136e27085cb09b5491e25884dca48748340db4909a4863dc433e82d71eee3d8c77f82d11e86083c05286bb054e491478692471eaa0d847bd865f1ef61ee47868039014a1aec1538d7f249a1b7405f89091037238c40d524d887612e422c845d249716b4924c5fd0abd491e01c843b014a07bc1e3812b052a21843fc8813105602fc09e84b90a9a1172922c6bb03de0d941af836b1eb63d547bd83c70cbe1ee439f829510c221943fc8801111e246c43c83ef0ea20e9c1a352439dfe0b447a180a505ae3ddc35d81ef1ec60a9c33084c1007a490c7aa83c7052a48be9178860a48700f421c835f06c23c347bd8551017e1134920c817247b2494454522f8ff248ba91dc27124723dc491e802f00963c341ac83671eaa3dec7b181f102561cfc2a8813d247620aa91fc0a5057602fa91ec27124723dc40f9821506ca0d641b386550cee3c347aa8f7b1ec63ddc095855103e21cfc3dc8755123648ee3fc887506960f1c1e18f4305ca3dba91cc1f3009e19f410a5237920a48d6492884ea467198c01f8206a4631b4405882a4a45f204c05f49018db621844978900a45b17c42d5861ea45707bc02c821ca453208c913c937107d48962ba884312522362575c3b1074e0ecc575522387560ed458352219ec610c47ad521f80aa1a0c10e521d8162178a90dc7450cda1d9a90cc70f0ca5485e306861b0fb2177427e521586760492495c92b2427246445a52118c1a16c429c861e81ab03540e64db1848208d479441cd833e073224ac60f23fd123624a848d0b251e9e73a8e730b250f5e6d88db30b250e4e3a381f907260d5c1ea83d701651e963d387a50ca51296341821e893f12942bd849ea41f10ec2ac867908b91b2e32c87870d491b2636586c90bc548360d081a30059482e47386a99266233a353c6a90c4e1a9a904c4a90989481e25a8504a40b369c2188daca4070ef40a58194a4030a641f051ff88ce140a8fec7a30fb914b6306852d0be618728fdc4ad09ad47e67978f47048a3d3a49cc60303711bde0bc83dd907e24dc41a4197908e23b449c418f832e15fc0c743db87ba17841ed46e98dd21bdc32951f7834e073a049c093094147ce1ff91f2a3eb067c0e751f382b206fa8f8c1ef078a0a428f7c1eb0405) (ReplayFast.packedGroup 6 0x19643c583210d422066437880b924a23e23fec3050ff112964838f43094a1ff2402c9071e863d541e387fd805e0d247a687f904be3d6c21789071e8607bc9178233052249e443041ab835606a401647f9900a0d6479a802f100a09e47ba8683120e3d0c0f782331eaa206443187fd10ae086c915837f1e123dbc3fc86bd06123de23fccf551e6a00bc11989071e8607bc1a4880504f23dd4341881910c61ff442b821b06fe3dbc9158f09043a014448788610ff221ac405922f1e9a0c247bc83230e0203c4271927501dd206679a802f100a09e47ba8683120e3d0c917823324fe07bc148828f0c66001c005821d24a20d2a402c9071e6a3d0c0f7922f005e08cc7ad880510323d541bd821b10ae1ff443188771ec60f1c93b8633052120661a48f5b1e9a497c40289071e6a3d0c917802f04663d8c1b08f7b10323ddc35d87b9249e1fe444783f4903300bc1a482890e3a3de41a48f4d120e3d6c0178819245e08cc7a18f35100a1af493c924f83de2154430821d110b001c1494819869210d47a6481592622052402cf631e6a1a147bc862f120e3d0c0f7922f100a0a4414984a5014e4a0c7b7480586923d347ad842f100a00bc79a89071e8607bc119886110c61fe43fe888510ae0edc10c8007249e3d541b087891ef520164838f5b0c5e3cd43428f7906fa3dbc7a181ef245e20143fc88610526029c94148059eb63cd41bd8f551ec60d847bd888f1009202e40c9273101520161a48f4d085e48bc402481986924a0443087f9111e3d347ad92731eaa3d8c2178361245e2062940d2810142241c79a8f4303de48bc0178233051e0a4c252862f0d7a3dbc91592859ef24a0e1848f08a50349cc7aa8349245e3d3442a87f9111e0d641b08f5b1ec610bc40c52738142241c7a181ef245e49cc42b87fd10c60a3c93fc3c71ec549ce050924f120e3cd47a181ef245e00bc119821b24560ddc1bd837f1e123d6c7b780e106123de435e829310c621943fe8801121e21e437f87cb08420f04939524f920e3cd47a181ef245e00bc119862f0c621a0c1498f7510c6219413c87fd10023d6c42b887906f6493c10c527d8d7a3de293dc88f07d925263dc8f768fef1fdc007490786923d344a48f5b120e497e2178f62920f49ec7b7890703da49ec7b789491eb648bc017823306923d3417e8f0924be248a93cc7f924f149ee93d87f910aa25247ad802f04660d2448f8f3504c60bec39c527ba45e00bc11983491e9a49e64358320a4ef07b41bd83469247247c02c8f6f12460872938c855125e21ac18f4949a4e21b344a45271805e09e41a489490d8e1cd24a4cf6324e20d647aa83c31ede0d94786812b005e08241e082791eea097c79a868303da48bc11983491e9a07cc152926f05fa028442b8f0902463bfc3fe805901ea252401c87fb8ff6003a938c80b24e249ca93ac1cb1e3549ce017825f1e6a07b41b383651ef63c3439f812b069549c6017823304be3cd413c8f750d0621dc3fe885724df07b410d821d06fe01647b7926b85fa3c22917c349081b10347a649238d0a0bfc7bc491f83da0df410d82190d0a01647bc83011e11241e17b8f34907b249448244d5a4ba0c9a22ec54d0279113626a84cf0bc500be1a48f4d005e103677f82c31ec500be7b1840d1ef6113422e802f009e3dc40258f0d0f6220f244cc92f10e920f62a886651eb620f436f812b101520f639f880b86b23d523abc1790cbf202c41e445d889a3d6c7b1840d1ef60d247a687571e1a241c7bb865f0f7210cc1ac8f550e7e04ac48f8eff00720fd436f88991012117248fc6710e7524262ee84dc8dbf1d5409e88071245117648387571e1a10347bd854d0aa23dc421d845d09721b7a483c7571e1a11347ad8f63081a3dec0f98677042a0b541ac8f431eaa07bc1e3873f02560d2c48487c190f224944324757889a0d947ad462d8f8217343e4444d9ec610347bd83491e9a10bc77f844d0eae18a431686651ee248e416a8f43014a0a4c43087f9111e20667b18f7b100b1ec41fa47579ec610347bd87b1089a19dc77f83491e9a3d8c217840d1ef6241c3ab922f05aa0d7c7a18f0d03de029401c83f5111e224c44a87f910022014430891f10320a4c05f863309721d542a685511ee2310e21d845c8eaf0d247a68f63085e10347bd804f00963dc4786855107ea224c400891f0f121d5a483c3a1081a3d54483922f00960dc2483c1f1089a0d247a68f63085e0b549378f42889b1134027843b06923d347b1842f081a3dec7bb87b91886084432f89070972117447d854d0b5a49c41af8f550e7e49ac3aa52719afe4922483c3491e9a3d8c217840d1ef63ddc3dc865f07ea241c44a46df881a3dec7b18f770f72197c36f444d9ec610347bd8f770f72197c77f8f7109821134483c805120e1b7a226cf711dfe3ddc2068f7b0cbe0d247a68f63085e1ee42268f0d06be3d5439f89210f121d42226c4c1007a10e43dc865f0aa20fd4226923d1125310e7b1840d1ef648e49178f7100963c342a88c42a4df0f1c484924507dd49b61828f6ea4d7247c400889307e948be1a481f3042a19c433b873a92031aec0f780a509822402206cf631dfe48bc1a48f4d06d60d9c1b08f0d1eb63d5401c842f03e204ac1f6888f1122224c3fc87fd100221d4436882f081a0c841d4813aa45f48bc77f83491e9a)) (q (ReplayFast.packedGroup 6 0x3cd420686dd109624bc430885500b63d6c0178f2704d23d3412481eb06fa247c10d82191e8618bc4425257a4ae3dbc20686dd109624bc430802f1e4e07ac17b8305060612947a1440d84d2103292bc05b1eb609a47a6842924c63d0c17c8f091dfe016c7ad802f1e4e09a47a6824924ad498e02d8f5b04d23d34214802f1e4e0924154887f0db9497e78480f51dfd495e15f80f50dba241e18f925710991b7602d8f5b005e3c9c1348f4d0492499a134cf630dba09a23a9c0af0bc509a613482e51e861d4c933884b125e2184134875585e649f40178f2703d60bc49314269a4ea09a2169c2e31afa3d0a134c2d31ede09a43aa805b1eb63d8c2118c1d176e0eac61b4755869a49aa134d26b078200bc79381eb0466497c7a182691e6a49cc48342698466497c7a1926b078200bc79381eb04d23dd432e82ef0eaa3de2935cf6f05a6016c7ad927904663d8c21186dd24ce212c4978855184a0f149355279a4f21d4e02d8f5b005e3c9c1288f750ea61cac7bb52799ede0b4c93c8f431ec61b741e28bb4a4f3497c93ac6dd1ec549ce497884b24cd497e933884b125e215492f526d8b2206523a9c02f1e4e198c02d8f5b03d608dc79a82ed1e121d4c1718f430d76029c1498865124a213c1e7c3cf040d1d4e0178f27056a1d4a931d2631e11497e02d925f1eb549ae92f8f42a49f1af492744a59ef23c241c5c6bd24c50b4e1c58f3505da3c241698f43014e0e2c79a8f6305d61292933c02f1e4e07ac93344a5854e00bc79381eb1ede0f141478861125e129477f438b85a63d0c153805b1eb600bc793823707160bc47848d8180b207ac935821d0c4e18bc1008d8124c549ae0f5885510ae24bc498884b10c608043149262871700bc7938237054e07ac7b7837d1ec60e2c497884b24cf153c0ff52178af615f490b4895922a2252931c0a70525493e342924ea44317c42af42d39dfe3d8c15382d31eee1ed40178f2703d6198c01d805b1ec6081c4278925112648841fa525f805e3c9c17182e51e6a3dbc11b891ea457180c3e151f18bf61f0a1c5c85510c20e2a6bec02f1e4e0ac40f58d7d051e3de405382f51e11360e31782209b03246c4254d7fa4d2212a4a4c1eb040d248630185e2920b11a4251490384763cd247cc7d10dfd22ae1598efe8dbb00bc2468f2680b700bc7938f6300b612361648efe87ab0164110438b878a0a44147862f000e0882034c6bb0db9016e0178f2703d60d747bd866706b63c3401f8207109e2494482884b125e21847b1805b07aa3cd41c5823b00d23dd21eac05b05de0bac1718f791ede35f47a1438b86b63c340178f2703d60d747bd8667007e081c425892f10aa016c1c583d50d0a0ba47bc43d5805e3c9c0f582e724cd0e2e77f886110aa3d8c0178f2703d63d0c0528293120e18bc1e2922b12063dba034c02f1e4e199c392872b1291016e0fc802f1e4e07ac6bf8d831e9a016c1198235049a3cd47ba838b0d1e08c400d801d00d20f541ab835b06ba18ec32387471e1a3dec47c803f0cce081c42986b511c611d424688ab1ee210e42a8844a87ab3d340178f2700b608d479a8233071607e41268f750d1e08c40338f09004207ac1e0835506b60d747868f631ef600fc33383cd057a3d0c10382a11096213c329892f124a19ac430889307aa3dda1e6c1eb0552029c1478865124a213c103405b9e9a016c1e68f4d00b600bc79382f71ede3d8c15e89208eab1af41488865124a213c10043cd9e863d8c0178f2705520f34425892f10c21d540538f09060e0c0c7bc8f6f1afb1af48f84921879a109443fc84d24ae0c823aac02f1e4e0af40f582930ff21af41e2926d1ef1016e7a6805b125e212c1e68f628d7f0afc77f43cd805e3c9c15e83cd06ba3dea2a7c02f1e4e0f3e01d8efe879b07ac333820080b73cd47a683a1067e00bc79381eb10aa21841ad835d1e1a3d8c7bd82bd24be3d0c48383cf078a0f343d8802f1e4e07ac01f81ff10a2245449086671b0235f493182930c5e18cc35f821b043a1d443aa805b0eda153c1c285c510fe24cc4705263814a3bfa4a4c94924c5497e0178f2703d63d347b182bd007e07fc4278925102e2134498886d1dfe497c7b784250641498e7bb8f790d721b6292fc02f1e4e3d347b182bd007e49ac917c0a301ea02e2483c86110aa0a44147862f000e08721eac3c1005e3c9c0f592631e860f547b78f63084a1ee41f748f9805e3c9c15382a9054a3d0a402c84f1003249444983ec8ff307ac154828e894b02940178f27007607ac42584a5052618a410344a5909600bc793803b1ede07ac432880110f2129479a820703fe18ac33382371ef63d6c7b183c506ba3d541bf8346894b212c0178f2700763dbc2528f750ff23d5434781f5005e3c9c0f582070caa198c33386691eee3dec7b8874508761ff637286528ff312947ba868f03ea212c0178f27007607ac1e8820703fe18ac33186670cd208cc1a3834b1eee3dec7b88377025608c478680110dea483a252c84b005e3c9c01d81eb0cba081a1a4c04d241d00be7b183491e9a00bc3fc825f1eb610bc3fc84a50c5e18a401782631eea097c7ad922f04660d247a6832110de20043c688f90d41129601787f904c63dd440286811ef23d8c25287fd1edd20167b1802f0ff2098c7ba825f1eb648bc11983491e9a10bc40283611ef6) (ReplayFast.packedGroup 6 0x16c42d9853d1772027457483bf14f201d478951f18f2e1f6a7bdc07502f13de63b191f091e718343058bc10fe22f0c2fa88f29eef1c4c23384ad09f93dbe3f58bc49e9b14f43114f4397821fac5db4f358296157a6c1c5490bc535f62958502977b17cc298861c977701d40ba493588864332491c6e10f361efa48fc59f0a36185a489c545244121264518848921717843e148819252220247cc8e9107324a441c48d18c062342479c61d0a0e14f429885290a6e29e45dd8bbd177212a4063846109dd23b62fa88d18f3a1f0a467c71309f922ae0ab840511411fe63fc883e9143168c302819d10c206fa442c7a10f3e194a43fc5490f3e1d2a43dc6110f46105c3f048798a8a157a43bc1590c5121660b488588ab715142ad48758c061efa431c1e50c4121861ee817690b70554314485983b247d204fc611083e1c543ef409d813a004404f48558f2e213e2fa87c287b70d341ed48058c061f12400c34d07bd1c36383870d0ca51fe649b88e481ab059c06a444f8b3a1504227475591da228236ec93712691afe3ce86978bfe1bc43e24631828a06ca006c411001904fe0a1813f0059189e30686268c57119c25146298c160fec0ce81be8c4f17dc31045f98916153e46784a5926622c2246c92911a1113e2ab8177081b233c499883687ab1a243ec43d182c2064a1e7c8ed108d0de62fa8620869720fc49b889e85a7183491642978b46185a101c043040509a62d685fd0ab9086e2fc844f0ab9081e1d985a902f107f634b86950b2500363d180098ef21f6a002c6590f0e1a82000c02f1e4e00347a686bf043600347a6805b1eaa00bc79381eb0002002479a80051eea0934933884b125e218443a81fd0696002c3fc820683fb00347a6802f1e4e00147ba824d24ce212c497886100123cd4000821b03d618cc1488206800b0a5c1348f5b04360b4c78681fd0009081e7a182f924bd001602d8f55005e3c9c0f583cf06960014103866706f10f3e02d8f550e7e0de61b48f7a83fb00347a681fd1ede3d8c212821b100221e2169c297043607f47b7805b1eaa00bc79381eb007e04ac91982071eee189c314862b069621ec48a89130e3a23e47bc429783fa3dbc0068f4d1ec6109410d880484d307f47b7800d1e9a3d8c212802f1e4e092443f9266800300347a681fd1ede10b40004009801a3d340178f27046a016c7aa81fd1ede0dfc10d81eb24ce212c497885510ea086400483448003086c0068f4d03fa3dbc02d8f55005e3c9c0f582691e12000479a830705f23de47a186bd0522218c498886d064900061bf8235063e21bc49283cf000109a60068f4d03fa3dbc02d8f55005e3c9c0f582691e6a0dfc11a8059063e497410c4269843600347a681fd1ede016c7aa802f1e4e0a5c7bc82fb1e86029c3fc8863126221b4134429783d61f44192886f10d62494497884f10f2243414b8207000a0d2c31986310dfd0a5e31386290dfd09a600683251e99086e0fe8f6f00b60f547aa400d83fa3dbc02d8f5507aa016c7aa82691ef61cfc0178f270cce07ac1bc8f4304363cd417782ed05a63de478480a7052e2194492884f10f223cc1a58005001a081c31a82b50d020f4210dc3791e86016c7aa82691ef61cfc0178f2703fa3dbc0f5837f068e21ec48a885b10ce103478482f51ef21af4342821a881b029c02c8d83052d0de602d8f5504d23dec39f802f1e4e07f47b781eb05ce0b8c1748f091e6a3de41bf80590d0a0d1c928822084d300bc793837904d2198c32e83d1a4b23dda1e7c62b03d60f3a1bcc1fd1ede016c7aa802f1e4e07ac31782d31e6a0dfc1bc8f7905d20bd47a18f0907a2016411088571262218c6be8f6286f3016c7aa81fd1ede0de41eac3c31ec50de60178f2703d60b4c79a862f00b63d540fe8f6f06fe1af47a182e71e1201641108857126221dc319834685a70b8c177927d1e8509a60fe8f6f00b63d540178f2703d60b4c1ea837f06f23cd47ad82e305de0bb47a18f791e120f4434080a71eea0a5c432872b124a3ddc42782b504d10f561ea8f7905de3cd434187251ee90f5631881fd1ede016c7aa802f1e4e07ac3428f3505c60bb47a18f0907a2029c14b8865124a0f3e43c834685a7153c0178f271ec6123402d8f55005e3c9c0fe8f6f078607ac103884b125e2154430829105a63d0c79a82e706fe0f54784421b8442001c14b41fd805e3c9c10d8f43115607f210dc21b005e3c9c17282f71e9a08d479a41fd843600bc79381eb03fa249443287551e9a08d479a830506061292134c02f1e4e07ac1e741fd83fa213c13443cf86d248cc7864269805e3c9c0f583ce83fb21e402d8f55005e3c9c0f5862b03fa3c34095927f069507f60178f270cce3dec3348f71043607f431481eb009a483c25c8eff014a242a10dc02f1e4e07ac10d8f3505d60bdc18283031e9a3d0c7bc8f0905520e2c4328925109e499a000c1eb109e216410180010431086e134821b1e8600bc79392671b02212c784892f0612493c7bc426984363d0c01788ab1e4d086e02d8f55005e3c9c17282ff1e9a3de4342926f10aa24bc42586bf24cd016e0178f2703d6016c7ad82691e9a092420686dd109624bc42a92571e6a086c7b788851e860bf44918f08910b086c7b792571e6a103436e884b125e016c7ad802f1e4e09a47a68249249e3604942421ba4ae))) (q (q (ReplayFast.packedGroup 6 0x10e4225420183d60802277c60709dd155e2a085568aa715042a941c58c1607120dec60b0379070e30581c28fa718243e944f38c0e13ca276c60709d913c630384f0840b07ac10241ff83d607fa3ffc9250ffd20be492882e901f24944074635926218d23fdc9310ff5238e498891c914f24c4453489192622242416c93110592136498884c917f246445f48279232209a401c92910052386494892691b724cc46d48bb926622ea2e2c9370b89227644e891691bf227447f48ad913a22b2408c8e3102120c648a88308fef24bc3fb48dd925e243231ac8f10c69171646f85c491b723842e2457591b615d246cc8dd0ae9200e46c8574801f200c00747ff8ffe003a10fc1ed043d49fe0ac81bf8c1606fa93ac5a30c2f181430b5231833e075c0ae81cea3e7182c8f943d58c220f52903c52525292ede3cb8bb6a3fb078c93a42698a8a09a21bcc61106f10e2e0f7838a81ab184c06a41cd8c2607328fbc61123f93d56307920688ab10ec22a445b8876116a3a5c5490e9504ce2a58132842b07cc10a423183ea08c2311c60d0c45188630686208c3f183430f461d8c1a18722b1c5450ac515762a2855c8ac315142b044b7887e12da22bc43b08ad116621d845889ff183c27f46258c1a1892239c43d08e50a960fb82a48a03183c28044fd8c1e13f2281c60f0a05141630785048fc318443f047d98c221f623eec6110fb93c9e0178f2680b7016c7aa435783f20d5a0e9c61303a547d630991f498b7184c8fb41cf8c26073a0e8c61303a11f6e30887da8fbf18443ef487f8ee621fa460c1f7246114b62d8852c916b20fc57d8f350c1a17dc61b9257185a3d3454588b50c42188c2bf850724fe14a42988c5b115e30c46178b63126e181c23084a9039a230406184ee916b3d3454585f724ae30b403c85a9076a18340ed92c116c620ec62d89190c3a22d42bd85ab178230cc61892c9185e145c94452c98c1a12b438b84fc9e9b17dc30681e51e994b060ed92c102f14b1e0b492c58832075630981d497871b5422084c1178630ba961c6110e2a106c3ef52c182aa2d8a7a1c6111e854afe2e685e1036d06c630081b0a57b06f42e184ee8a4f119c29384a291f3055c14bc5a30c0a05e447c8296a57712b426e48a182aa2282958c9bf13861fa461d86110f2e1de495848598c22107442c4f35986a30dc9568f35186d4ae60ab838687ab1ddc1ea52b78a1642e295ac75f0eb21c32004c79700113cd679a8b51137e270c3cb860325671f2495587c49e6b3cd45a889bf13861e5c958c7d90f2e180c3e487c3255f1d6c38652ad8fde30e22afc5fd0a8a05442af52ab8dc2483a954c68b0d691f2637587610f9122a63cb8696907b1f9461d46db8db620f44544bbd8c1a2ef2953c4612412121c252c4a511754a962a78484a54730e4950c7ef18694a7e2c784a2a53b182c0aa81bea53720e40bc52998f361e6432948b3925222ca94bc6eb252d211e2d381788eab211c3aa843683bf17d40ef52978dc2194a94ac71723fd2efe2fa925697732efc5dc8c56977f1fd45df52938f2e4a4620f8bb6a51f18341bc41df8c1a077c7a6528d8c221c4c3ec858d01be35f2945c6d50f894a2634f80770886122a53cc5af14f10026309841d00114a1e5e288aea3ff184c07691fe8aab15042aa52858de230ba941c6c1241d4a06230848898b7141c30592570a5214c493f8c2d186230bc45780c708c212a449b8c5aa4ff495c2948c2d178230c293ec461186149e60f9836e9e770dbc79d8370a3f31e748fc4a798ec629e2939c15502ed47e620a8bb69eef01cc0bc400d8c2200327a1c5070a2614646188f77185d3cee02582149e6b18445a848cf8b42185c3f4850b187630c4451c467119d20a645188289e5b3df4796823b1e75316e46084ee978b24dc460417b8fd62a420b9c17b0ace05ca5dbc611176d2f0e29784da8437151410d4bc18d3e169403b84610a2212225dfc7eb18b52ee63f68c5e976f1c543ee4bb58bc61efc49186f1096d2d463f48c3a95d321f44724a798a8a17ec79a48f3a266096c8fc48c78bfe1f1243bc525092920fe5df8bc317822edc43b8bb503b607940f18b5114f22ba40aa8629107e211449b8919106a231c1038075177216c4479487790ee3d0c5e28bbf0c1a00321cbc5fb0f8d0e561ca8591072d49be0aa844ea4d71de48f8c61123e13dbe2e685cf07bd157e3b1855e978749ac5748bc10b523dbc5a88155176e0ecc5e18bb50c5220fc49b883502f22efc93785b1177201d49398a78978706945e181b4a4df49bc5df4f6f977e18345db8877178205a48fa841d1edd49d62d98161077605140c952738c1a2f0c7a6526f8c1a2f0c31052598c1a4962935cbbf0c1a2f0c92c4bbf976e2f043fa8bbe97872edc5e087f50fe22efc2fa8bc2a4c718347a64087a41a06c203ec08700fa00b2925c54524952236499888ca4bf1504221855290fb24dc43e52598b66188238cc719241d492623088d7926e235c2ba520f8ee61ddc3294bb38a8a492243bd20f17662f045db83a70fea1fac5df8bc50bee07940f181db14f22ba41df8b5102ae16a41ff92571772027403a81791eb220d449b883f082a21dc5da52578c1a14dc2d8861ca49f180c0d952339232231a916c6010de2488629a84dca41f2ecc5e08bb7074e1fd43f88bbf178618342fb83790c46) (ReplayFast.packedGroup 6 0x1bc439d41d3888615542618087917e234a02bc0870a7a015a0e7c5eb08864a942aa415382a21d9a093c485094a130a06ec5f710c5015e043805715f630d461b880d11ca2f1416981530ae2055c0aa8c1d16c61fa461d841d0ef2074c0e780c301ba178461881270fc10b4e57d8c37186a168c043880d11d220e41698177075a307495892a282c7058c01642d380ae04d449c847a824f1bf4279408780ae021c1698c33120e417c61b81270bea17cc61c8c2f0e9e43441a490cd088630b413fc5b10c49049e02b8623010f021c02b905f100e09fa043c80718662bec0938057116a26fc4e1813502e23c6c03f80890bfa021a099c34f0265433e46f86a0a0db19e422c4807986a2bec2d18907186e049c2f2861711ce1aa440349078a9a049c02b88b515f626fc4e1813502e23c6c03f80890122483461681b1120d24d625684fc920f30bc22b8934824f015c093869d8bee188a093c057186a049c82f91c104ff05446194127824e30dc02b88b501e208cc85c8f1b050209dc13e8091219e420c8538c2d0d3a00fc48391ee833712a4277412780ae049c0cd8c3302a2417a0b7c5c309dd049e02b8135024e2d8c23d819f249d049e02b8afb217200cc0b78135033630cc0368c3500ae03c445a82330bfa21c461281270bce3e9c09480c104e209fc40b908320da433a438c1a50365049e57d85a30c2e23949138057116a06740de80c30662049a0cdcc35186e015c0cd8b63033e21c48e0c5e515f6168c45a90b90c2e23a441c817702ae0ee460e4871826a493c956419b986a179461b8afb0b46015c45a81552172185c43888e502ee489c1dc819b183941de2a78486a0db197491a91ee9cef130c36a862c87970f2c2e24db18f2e1f726bec5b10c3924c62068174912f088c18848918be216ac30e44ed8fde30da02bc05718661e04276480da4ea179c29a8c2e8f0317f40a887630617242c0db405780ae047408a8afb03b22d8c0aa81e5186a30dc2d488b50bca185c47288e9244e20e43c0829702ea0eb409a830a8f032bec61b85a903ca30d42f2861711ce1aa43c08171100f1e242ab478195f630dc2d481e5186a179430b88e9107223949138057023a04540ec8b6302aa22d40bb813503360c2e60e847b0c0606dc0cc85e1034a068c0df83f70fd230ec111830b0ef21f8436682a4833704d40aa87ef1872180c0db8199034a06fc2028c2480af079461a8afb186e16a402b85fd03361e04448880d11d222cc40381510bfa30dc43c85630b5a1104616878d0915224657d81d916c605540f28c35186e16a445a8f5b052e05e408780910bd2179c41d8c39185e484c49886f109b51e0602b8afb03ca30d461b878102e2201c0a88c370f1241da3c0c19b00ae2bec0ec8b6302aa182c0f28c35186e16a445a8151101a1e04403c76325591e0647488b320da17f42a688792382158c2be85ad088230b4403856f0f0212120cdcafb03b22d8c0aa81e5186a30dc2d483a110e205e40cd817690e32bec61b883911d2203223dcc35255a30da0cdc057026a066c61683a10bfa153457d81d916c6055430581e5186a30dc2d488b5077230743b6880d11ca23a423d88e10f1e1d3443c85630afa1104403480da4ea17a42f387e9187230bc4548c3a900f239447488b308f6121423087e90fde30c461d8c390e261e0e3cb87d888f700cc078823308f6235c19e85431cee04f4194880710e1066e0f28c35186e16b40cd44ed986e07949514477895213b20cdc55f2559015e57d81d916c6055430581e5186a30dc2d480f1116a08cc6198db10a821794036861711ca239c47486a91072066c44b85550aae05dc22080370e9e1e0c1d688d7183a117c02b847700f630b4406849f093a2134448857d0afe07fc1fa911320e20d7c131839a912f01b461985e50a822bec2d488b502e200cc44b874d0aa611046be8c2d08ee235c3f7876d18724ac460e4d7d8d66127a44bc135186603c48e0874f0aa246ec8d7837507ea480c44b84b9103603047ff419b95f630dc2d481e5186a30cc2f2861711d220e447292270a8236c40ec8b6302aa182c45a83a102ee0ee460e876d11ae015c0cd84610fde30c43f48c3918760fb63cb928c83372bec019815501e222d411989c1137a35f403d819b101a20440df889110e210141f6831f0662464a911c34d0729487e0268458a43305d42068554a40708341058c42926311046168931090e137423084ad186136c657d81e5186a168c0ec8b6302aa22d44e089bd1866179493a88e9116620e40ba8135026e04e46d88c2f0002043c0448091022e115c6168443090e468480e905b08ca48bc05187ff102d36c60788233137e270c25c86011b6201fc04492429b63499c77f8853103603026bec033026e01ec3fd880c926f119c24d49338be2188247cc3a911f124c66168441009219d4243845908be118426784ff186124be02280490ab924a60318592924f05940164925898613b45e288b8923f181c95e491d8d824862480c2bb12010e4e01183929147149445149198c1e35f248bc605123d080e334820290c7183443149158762488a486c23f1b6123fe123921e91e316bc90141c18c16070210cc1ed04310d1e0f88346868b07c41a2421d83da0872110c1ed04410a4e0f78292851f07bc147429583de0a52148c1ef0521112621c84488897)) (q (ReplayFast.packedGroup 6 0x2bec4df89c3186a30e461b8f430afa16b4616851b10ea06642f0819f16c61fa461d87d91e1a4ad42f392850f7d21d661a8057151630e47a185ad185a146c57d80750afa15e461b81b100b626fc4e18b510a8a180c3cb87d9256a1c4c43a8bb50e3e006c00980971e353d0e61c855f036130e661a8c330bca015c5458afb0362270461c8199033e2d8c61b87e918763c3428d8f4318593c360aa861711ca489c5db83f7037d30e60d8860300b606d24e0cafb0b5230da2fcc4430bd617e42aa483d88124a72276c603036906c661c81b10a0e016c276869d186913b602b883d151506c602d8afb036216542ce85a3186624cc61a41b19872016c0d88c330bfa13b461a85ab0c4126f60aa80c702ea24c641c808c923f17dc0da41b1987224c42f6805b137a247c61681b10bee188c169c5310a5230bc618844308c241dc2a941b19872247c61682d316c6067c4de85ed00b630d430b88e70d52154c2ab8443026a06c4617491f80b6247a169c9310bda150402d805715162bec3058155137a13b461a85f704fe30b461b86230a6214a46178c310886118406382d3011a1e1440149bd8e9e30da498c05b00ae2a2c57d8075185a247e4e0827f8a6e09fa0cdc461018e066c04644899262155a0cdc8b30911016e786805b033630cc4de891f186926f678680570c2a07a40cf819b1866180c493c151036d066e57d819b185a169c02b8a8b00ea016c2838927186a14c429481db185e30c45b1844308c2031c0aa848711660232493cc371e1a180c57d819b185a169c02b8a8b00ea016c28386150bca185c49381e911ca23a4617819f178a22cc41c86f113793c3661c8afb033630b42d38057151601d402d85071e1a30cc2fe84ed186a186c29481db18622d8c23080c702aa02344598839090e05d422081350ab93c362f68c370e9e4a8457d819b185a169c02d850700ae2a2c298852903b630bc6188b630886118406381550aa612340464c1d8bba137a0cdcc1d033630dc02d8537183a180c61a8afb0b46141c2978c2f0bce185c47386a91ee2155c3a68f0d0f8508a6114877b0d313dc602b805b0a6e07a460e8603033e201a786c79716a1307661c805b0a6e27062768c34937b21442908c1d18623c3423080c3090e13bc22084a709bd222e867888a923f186c2af48b580ba025a449c0c7123d11ee3d187da87eb1f6c3ec83f70dfa070c27880b5a466211202dc05b08f6224461991c1185e17ac5df8c2d0886015c8668afb151601d42fa8c370b52076c5b18155243230b46198c2f08862bec02b8a8b00ea1ea445a8233138226f409b81390f9211547b891cb07ea407444980b5246a1ffc0ff8051223e082c04b51c180b611ec2fa90d18de2242434b50cd8bea2efc6168a8b0a2e14446178c310de24aea206c40d02e530963ba83510e9515d62ba921309111c26259870909f911ee61c805b00ae2a2c57d85f7186e16a48668c2d00ea11ec61785170bde18742d58c330e9e110c16985530f1a235432f92c088f72bec02b8a8b219a30b403a805b0bee30dc2d481db16c605543058c390fc6187461d857b0b5611ec61985410bda1d3c8688c1d001a30943c9819d037a210435488db0aa6129c22084d8a1a316a40aa860b0eda214441a88d7259249f223dc0c308f5433602d905f8bee495a5e1c1a703a9153e022809688f7031c61884ad0e361402169c48b02cb153c2a9413382ca04ca046c843118a247a02dc05715162bec61a81e90b46067c23d8603011a30b403a851b05a630bc2f3891711d220e4493805b186e214460e8f0d00ba24e604b8045036d249e02b8a8b0bce245c47488391166239c354851b15f601d42d184430916121c2a98c370ae21e2c0bc42d3986a015c0468c2d08f6180c0f4819f0c2626fc4e186f105a630cc2a28c370fd230ec3cb85e30f7e12bc3af92b50d93483c3ec42d38de2015c545851b15f601d40cf85a30bca245c47488b3107230dc4288c1d1e1a030c169869b0d92122a444c571090d023623d808d033730cc2d6855e811b30d44448c2f0bce2bec2d180571516146430b88ef105223a441c88e70d5223945e288b50d6630dc23d81e9033e26fc4e18939093e01b4046808510a230740b4819b093615f478680c30396041c49385570aaa05cc5e183a10f160e641ce91ed06a208a494b4f0d82d2075420e8b50833705a40cd80c32589222645a86b308f608cc37888890e750b4e2f28afb0b46185c477882900ae2a2c085831505a51b2622084da89f71b2427d84b6927330bc2f3860315f6168c22088070aa9249e30189bf138604d49214907a5321a5a0cdc45f08ce066a41ec51b185a3d0c41e48cf89621362428c157075a05e202dcc33116a08cc02d8f2724ce05444288f0d106204ac01f813c90c7118427745278d4218d447b419b833630c222bc04908ad015e7a6805682d705ac49344a589fa15ec30e405780ae141c45a8c35067a12946178515185a02440948057186a12946178515185a141c45a80910d66142c618833d186e2bec2d1849f0882149c2d68c330fde30e43078c2f0bce18140ec8b630246030c43188cf09f61ce2431c1550c06239447392270d5206f42aa880d8332201e09a81b6894b015c61a84a5185a143c6188c370a0e12b430084dd0de24ab2252c8b5067a30dc61a80570a0e1acc169c7ef1872) (q (ReplayFast.packedGroup 6 0x363c3e38dc9032a05c46d4537d9b5e36742ea85d30c1a0f8c6d283c717b92f5e2858bd682e31ee40b88af6a6f7239493e53798c22183460a87bf244e23949bc85a118314de6308860d182a183c60585130ba6171c30b85e90f8a306a93ec59724f92d6e309860d16b618445b085d30b8e1f943e28b5ea6ef183c3098b53018e2f629baca8914fa1fac5425373843a4dc6351936f91be217a9b6c05d01dd0fc61688da0863f161c2c4858b0af236846e282f307ad029e05383f1063d15ce0a281ae870700ec0ff4381870615cc1c0536b849a094c7a3536986de15641b65367807a112492080baa6c702949b15365892623ea9b1c6bd06460fc61f88292a6c30164341925d8646497410e535f88c2143c277417d80be05f499f535d8e1e11b427e535b892e19bc024845aa6b3078c13f40878b32021a9abc601036d4d567f490f7059a465a9a9c73f24ed4d46024866f092e11629a7c11909b14d360a3855ca6974d2c88490df04863ca29a5d34b046e093c79b534b9eba08e489c534983ee07cc16c50d78cea19e431648bd8a2a22f2797cf2f049a090412c8f1c9e5f435c129823b1e5d435e86b8f20a68f43fc1648ff4a68b4d148b89115055246529a2d34505560af48775345a1f60ac48ac5343a682445480782bf23294d069a08ff1057a3ef29a0c2c9058643ea99fc04501354cf699e91130566403299ec2b705623eea876d16f1fb60b24876532786ea04b60968356856b4cf49938fd5056a3ed2993c2bb264d4cf68089117056645ca99dd33b056e0b24878533b9fbe0ac47df53398476090487b53378f2e20128bcd337267245e415b901aa6730ae41678fd6a66f471c8b582bb2011458e8b191ab056e3fea99ac18301294cce33b932504294cc63cb860325f9155e2cb8556a65f1e347fc532d905223ba3fcc5970ff14cae28f861ca6533e741588f98a64f0b348744083810600b286bc24721ad00a6014802b241d4c9600b8019241d4c8e2dd8616a64340543c3900ea63f1f743ef8777110913e639d84f90e654c76025804f0ab94c6e2fe855aa6331c4c2958738a62f0fdc37e91f68fb714843ed5315834a06da96cd2d911cd20c6418813c8b7f211491988430c16031c23088030b7e13ba989c1a5036912d625a802c843716b410d41b98d8a12da0a7c5fd029e06e2988c19f03694c3e3358286a61b483c3ef530b81a6035c016530983460684983c08900fe00b20d7c1af0b9e06e23edc713095a1ce427e86ad0d62163492747198fb61c643ee52e38a364b8a982c5250e261ce245ec44308c2179445e53038bba135a980c57f0b1e1282976c09125d94bfe351807b11fb204447e44f1895213c297ec6f30f8941de2d89076a5ab1e741ef416782ae4b520b1c16702c514ce2f98532a5f7166c2d28b2ca5f31bf43ec52498c0e49228f7c7150e6522f690491ef117a4bde459878709094b462f992d08aeb181c23085748a6714cc31152f58b5201b442852f380da1272441c1a1096e178a1e7c3cf1105021e2f58443010d4b8623092e0a5e30a9418087a10fc14bbe7fb9181057e4402976c6b30a76127a667d2ed199e1fa466352ed8fc61fbc66452eb8de60b82972d2e525da4bac8a882c91f9d4bb615482bf057a3f52975c2b105663fa2972d2e521ee3ec415b90e4a5cb4b947d782c321d14ba615482c1057a45ca973c2b1056a465a972c2ad05563ed28aed19b1fea0adc8ae526f8bca49ba96ec5a125b921860aa886125394b8e03a8296a5c301d44de52df82b2055c57152dd8b3616a45a1468b8d1a1a2c2c952db968a168c6a952d99176132295ac66d25694b5e2218554a5ab05545b852d38a52188a968c5310c450fc61f8886c9e073e0478180ff20614b3e3b0862ca59b1de494450d18bea14c48684c2d8de230b2965c71312694b2637e87328ff31fe493e52c58bfe1bc426b52c18a6a048a95ec013012d074e2cc81d2a57702ac01652b58cd618b2958c5290e2e1ce2956c5cb0c393dde1da8f76a5571c5c952c5210a014a8e78692a1a55e1f6294ac43f0bc54a2e33d8766a5131c543ef52858e2a47da93fd2bf0fb149f62f28616a4db1c4c27e52678886472a929c22b0059493e44287d8a48f06943ce8800a46b1b04329521b8026180492142d3818e0b4c2784f35818e06f241ec19d1079015e79a80570b66189c02b81e31e69486633a8458a23f1f643ed86fd07ee447c27951fb818e218a043c553010e132a8f7c5eb2412021c2a951ed8b8a22e28e0c7930b89447e4648849038124ce49981bca19f489c0e050cd8cf2115283bc6b30a6e128a80ec8e50c2d24b6424892c9ee31e8c3f04f4388ce13f2786c6eb255539de25485c4832315f42c881909877177c26e4c398afa49b261bc0c7038130d623084769867116c33a84dc98630754617c0e101ce00b2449c461112530b629091fa976b1fdc9294b638af6163c0ca4b518e9a234257dc67d18852a2e28c86169387180c378852f248d26fe1b6921b06e9155e4df8556938315544dfc6a911ce185a499c57109dd22c6285847690eb4a2c26447bf880a067493f42d38b8606f20d8c5ab1265016e3ce87c480af016c02b8a8b15f606c430189c10f7e2efc61686210c4601d42d585070a6214a46198c2f186217ac221846109520b4c243874d116222ec73b47bf8362270430180571516) (ReplayFast.packedGroup 6 0x27ac5118409132d1e9e2c385890b1615e470f87a704923a7a744ca7707f62a7a6e5c0c71b952d6e308861316b63a246e48db79b6e2e32744cb5b0c22184c5b68c7b1c6310246314e0d9c1639a470982371c4d382e7058e0d049238b2705c23d046a385a480c6611201379e7198d791b771a3c03082309b4b37ac11e8de69b0b3b9412b8ea89b0318443068d811ace358c3f68d5c9b0318443068d0719fe1fa46814895878e0a5492283f287df0e2c433889507de0f141e38e710722398a6b9cdf5047a38025eec35907bd26d6756823d1c7d21e64da88791b0926d612c82551d4521e612b82591ae520062ea85d31001214e70d8e6f046a38c2425c369036d0e2670287b11c150e0e1c18ec70f5e3afa1c1c7b50f623bb2100ce6f0f623a0201ac5c70af20d7c1b08878800f26d4003820106560b6401a812d05320ee45ad42018baa174c10083f724023692100c9b5054e00d4196938f1c0e37cc17882e505d6372c6fc8d811be900d6003884b136a00d415386110c260b6414c820108420bdc17f82fd07123a245ee8383085e386c6ec885310d90e0e7098dbb1afe0e0a5eece171baa38b4429c383050735fc6e1420190a6001a096c2011cde108c734400797ba212c0fc89b5006a0a9c2ea85d10b8e0cac17082d905320a6c9c1938f01e24bac0db814d02820544096828505061c74087809100fe4d6c188802d269e001c5078a03140e110c70f412d83f2088c112812d0c9a00b2975c5d50b8e37361ad81b69097212c5ee884b0c2218346e68d0125d633fc3f18cfca5d74e0c9c789b5066e4baa6e6c9b527064e3c19b884b0c2237349c292eb1a0d0f2e1e483caa70b212c3088dcd0fde34126e6c7e527064e3c19b884b136a1fa49758d02909717542e99383271e212c9c283df065a214c5adc61316b62dae201840107fa2daa5adc6110c262d6c63683fb16e92d6e308861307f20ffc5be485396b639c2425d383271e0cb49c19391077200d49c780f1136a0b6415385890b160a646d2884b1c3a0e7c738803b07060be44298ddb103648ba425c38d05fe0bf40038e130866386a003c03b0706212c4299269103636ec05c922f000e37341f88de2a72326d42c4858b07320e6c17582f705b14e3e2ea85c7271206da9c6c88f0f620fca92ed25d10a54e2e21884331cd14e263068613270f05140f453858baa174c308861308420a641f153838b8e17540da537f86ca06da4dac9b50baa174c9bf83e306be4df29c0ce051bf610bc700537f853226d29bcc0210ca5497640d80b89d133b0c73e842f1d5126d610489b517bb18345f6861117e61fa45f749b58412083c4da8bdc97c73a6421a8e6e80fb043c03e829b016526d60f985d50ba21624308860d0b16171c0db814106ca0d7c1cc839b24760bdc11580b3005a26d43f689b097bb2f741048da50baa184430985c708423ac40db836506be3a6c744842f078e39c41688e5097bb0824308860d17ba1fb45f14da58c22184c6d286110c2649745aa937788122fca92ec6110c260fec5b0c3fd16c148ee2c486110b16184c210830307353726205840716ed37165f88bf30fca2fb26dfc05507e136ee308861308420bdc1bb8dc51c4d36de2028ca89b331084175839a90670df44194d8f80aa087a6b3c6110c1a1fac6b0c7f50fe235825adc4331d6121b671882f71d6121361dd81e8863f18343098e071af23a6c0c481e8840310942148e9883ff1af414941718a32143428b8d12807f1a043514035863e05c41538daf040200d442681fe806b199c6e4865d1b7e19a46db8035007e359c5ad8d8e840336bc100884d909a21b491d431f8b0e16242c585791b32368418f82e507ad0c7e0b88da11b320c7c6dd884b123649a41538d9d0d7a0e2c149800707e2497417882eb1b9949766ed82ed1c651b6635c86d89b8701641f84da980c200b236cc7b50db136662ea85d307ee48040b88da91b4236ec42592691b860b8c1738d991b1a016410c4dc386ee0cac6e186110c26101c20283f91719371641982190d0a016473e83011ba1370e308861316a64ddc5f14da99b5236826ddc1eb054e080c0ff8201006a00fc32e86671b7e36dc6b38d8f16b637226d4c6110c260cac6ce8daf078a36965ea8b5317b3100c5f14b5b8ab24d6a53dc059043905c60b88d9487e31a1410e4171854e18441048d911b520b541f88daf14f62d6c0b88dc505fe36cc2128bf282e318443078c0b0c262d846e18daf0d722f646cc82f705f236cc6c683c3018e13a46d28a891b7604640b84bd98c22184c5b086850dfe244446e926510d620cc9bc832296b70a9c1048da907e20b546e18a7b16b6161c2c4858b0af210241eb82fd05ee0bfc6c68d991b8a0164342821d0d72217c92e889d018e1c0253dcda90412183453d829917b929ee6d483f105aa364410482a7053229ea5ebc36b036d29ee5eb8bd902e22f646b38a7b01e204546c6805326fe0bdc17f8d991b8a1a1492e537f8c222f8c3098b531b66100c5ea4a7b8c222f8c3098b530b12162c53d80f91b1a0be417e839f1b664dde2058bc697b3183c309811914f64ddc6c680ab26d92f5e3078bd90ba2171c6dd84dd17ad36a610485d50ba618446ce8daf1b524df62ea85c7036d36a61af83e31b4a4df41e38be30fd22f7a0b8cdaf1b86359c2e9858b0b8e15e41af836106b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9476580fb063d333e4da83c5000e0d3c02b8be305ce376c1748ed309d21cb476549b5878a001c1a789b500ad2196003834f00ae0f143098333066a2f8c66782e705c6376c719886516aa031c53e4ccf800e0d3c02b83c50c1e2f8c5f482e310ca38ca1ebc2b707ad2f8e7588e51056e36ca432c245046e090c7668e1d0b0e35e2400cbe31bf10f161a786110c1e20046798613171a0f1419a8aaf271e35ca400c3c51b1a0fdc1a785d50ba6184c400886516b62db41ef92eb199e0cd4309860d03d235b2667c1450b1615e40ca8193022e4e3a432c3f70baa16242c585c710ca0e72400c3f7069e18342048d911002333a6c8c40b07ee183c2ea85d316b631cc1f082e905ce0cd454980c70fa2378a6c6c2ef05c61f4472e4d739b960b9c6fc4d6d9c020df46fa43c58baa174c1fb828d07c20d3c00385890b16015c5ad83c5073a0e7c1ac8d6d1c360acc6d74d6d85620adc6ca4d679952333e65187e919490f16003834f00ae17542e983f7051a0f8417782ed199e359c1e28ec3066a1f4430786110c262e3467980c7155d359e307861316ee327c0638335152d333e6ec82b71b192f8e6c882b71c0926d66d98eb1059e3b4247fc1f903ee0f8a46ec6d30ca507b60f688fe917b018404a464983ee0a94324802c90f31fd4664486d858639c2434c2fd07c521966e6839e8f4f1e9c6d08daf057a36523d3c8651c260b0c70d434f8f4e0d3a432c2bf059239ba3d3c5d50b8e06dc2e985c706d21e9a1a7c34f1369206e40788648f831fb4608434f8402174c2e3937d069e0d8c3d3434f8baa174c1a747a78f86359a1a7c34f05ca0f8a333c19d253917462d288bc8b0f19c413d83ef808e08521e6c26f1b750e462e985d505fe0f8a1a7c5890c22162c3098d98865b237447a420184023ac42188e9a8403109c2158e98825b0d9c3e1407d855a4d8a01dc4e91549001e9c18007065a4e3a01ac29d05363b949bc8230800f001c3088613025a3ab401a803b270201f4738842106ee08041a783ef06c20dac17b83050ba10d3e3098611084239bc3068e0d05ee0e4472182db1cc61bcc1e38ccf194901f62c38007025a3ab401d807d006a0d3c70682f706060e4416d836d06de1bd41a487a7079a37ca1a7c587000e04b4756803b00fa0ddc01a83ef05ee0c141c885d106d60d3a2e8c2a71c0a37946fe8df91c1204ac1e386bd0f820a422c3c12d006a381a03ec6110c26108403e8eec87df00d401d8d73000d0f36124866900863a647248dd51d0a0f1c1e643898fca33f201dc03500760d3e75483891b0100ee1b3803500763ab409680070c22184c1a783bb0842381a1a7c233077e0d3c1c68e06869f37d411a8df2807737ec01ac03500764df41b482019d52080201dc34f26fa00d409682a70b0e16242c5857906ca0da49c480f105b20bdc17c8e1d1daa0f5c6ed86670076028c92e8948869f00d4003937d06ca0da44298ea907de08d41a78e3e87df38841a7c7b11b0100d6756812d000e1844309937d006a0d3c210807d1dda39c201ac03526fa184c0a681411d5a04b400385d50ba218440fa83ef1cde39c4734842107220bdc181822b1cc6390c05983c7005a25f41d789ea87df00d49be860d0c2607a4756812d000e16242c5881b10f201f41f7839924760bdc091872905b9206e1538007025a4df40a8881b029a05045f1806103ea04b4436829b05ee00b474d842f10d121b62ea85d1016600b44da88698c2218346c2481b842e3a64758886d1b5e095c12a8303060a393475d8d771bb23b0c1c5935b10d23ad440d803d245d00d64da803497c7043c9c749b5a7162f8a1f7c35f0722387474d824f1af10d3e2c4858b1c1a0d7c1cd407d84661844309842100fa39c201ac2a7000e04b47568d6d0466184430983ef006a108403ece9b047a09546f34035800e36940fc834f136a3a6c12482551c3a35e401a836106be01f49ad8a0f1daa37bc2a88ec89b4b162c2bc8da5028a06526d2c58b0b120e6c0fa85d50c2218340c1813300fa36165118a130fd2285a4dac0070b1615e40fc8391069e382c01a836106be26d40ca8da526b6361474f823d1c6d0fbe1538007025a3ab46b686110b16184c2bc8e6f1ce210841f781f907220d3c706803506c20d7c74081951bd24d6c73a8d858aa2283c03e43ef8c26184473884210b1218342c5839b2476398c17b83051ba2390c73e83ef078e328c3f28ca89adb18443098d851cde39c47348e790842091412d83771c4e35b418182f7060a0e440c18dd11c8639f47318e391bd13616308861310f2060c776842106ee38b418182f7060a0e446c28deb04ae3aec7478e591be238e46ef4deb9d3237ac6ea8e491d0a38e6095838b078e1f063e083449c5b38e471682411d4538e611e82571c713bb674d82571d9901f603e938e9ae735cc6fd4ee58c8a08bc0164ec78d1e08c2100c2011b013ab62e985d505320f8c9be835f05b1387e030805d061d359e308860d1ace36043f987e71abd04b62ea85d307ee48045ad8e1f025a0fdc3098ec71d5a3aa4772840307fa264a772c6111ace297a70fcb5b07ee17542c4858b0b8e387c763839d073207d4115834f036e0d7c0a6802d05360b62763c5890b164df41b2835b029a050416c839f03ee0a6c9294ead86d24df2754c5d30b8e1f0a03ec5d50ba201f270fc6110c26) (ReplayFast.packedGroup 6 0x160c3ec537f8bee07949895285882a4a12489c5ab12254df610483bea6f314a4627410d8a2e04329b5c82302154d8e09a84faa5cf4a649734a098f2e282450592b2a6c31e5c4a789532565330e2218cc2a5871de4961535ba452042290bc7130a524b4c90b861c8ad3182c2b4534f8ef21f622b4c4a9018e143476981bd0ad24d3646d8840a67b22ec22084c28e6b1acc39a5335895239f2959c60325654a8678692a0a65705443b2437586ea19cc70d53278f2e4ace9598e8ea5f7177c0db52a18f2e180c3e492a124554abe3b092aea5f30efc4df47658eca2eca978c33b05b94bae3cb92fca5cf1f143e187590dd10cde19b82d8a5b7024425152d9a466234a664d2d91946100c66452d987f6102468051c98e2647220fec1fd04614b5e322864d0efa3ab2962c4a10e521272935c5b501312996579807714c92bee0278afaa4cf1c7c3ec525da1ae1152929c1a309d9492e993836ea48f19ac14552458ef60e6a836c5ab122641b427d492f892624bc22c44cb8d8e0a92263c4c70b76132a91dc57d0afe0e6a911c1a50f460f82042c46b010a1282910c05d0129487631c86470ecd4846115839ca4071de43ef45798af2178a73ac60b1ce9480611780d7061d37c63018df0a39314ac2804f2d8bfa492c79651c18ce61d9a364c7130d91452e42188391c7d11be2378504a2671e5c3e251278bfa178a876c71701be1402871c6d5010d437e38b8502a0df02ac188483181d600b22b1c5fd0ac51b2610193050bba12cc35786c8892b149424a44e18afa1382099c1a10265003e418800e9feb1c4c3cb92b30fb13e4e36b80b7099139e62928e789efb08b434c4f7780c20262797c6110f4648741f04f2d91f6158a776c1f306d939a62d78e689dcb48342764c6d8daa1d343e34b7587fe0fec6364b6b96d62dd45be4ed58ed24be2769c4a9018e06f405a84ee9da30fec0aa866707ba081a766c40f244538362fb85ab1c193b2e20d926a9d931ab435888848abf16ac2af4ec3a1fa38b48ad4ebb882a1e8c0d292009d6b05340d74eb1834606d2756c43d0a8e164a441c0230a96220a754d20305153a8e6e685af20da39a274fcff50aa23e4a74dc1f903ea0e6a700d191233615448334deba0de47142a891c8811f023c7008dea96eb0fec5ba4e99894612743378c429d1f1e5c742c7150fb13a060d081f906ae19349064e7d8a8217ac46d44858b4a17bc221874f02cb05942424e798e2e3d0a73ac19d238139c61ba836d0e8a0d5a734c1471765316e2098c5a892b1c5c24a4e63881e491a72ec169083247d272cc5eb25ad2dd61fc83fd16e9394612093609c9302ac9784e3f8b523dda2fcc5990bf1073e2cc81ce8f1f16a43c74e3983ea3b926e4c4011b9138de02293349c6709449b545578bca155a716c2a925cd389e96e92da90a3180491046798b5221422acc6790ab138862f9932a9c3b180c98948cf8b524bea451c601119d080e30888a283d707ac10149c18b2e17944e0458b8bee387227dc5ab0b150d3e0f1834e81ab076406a435586aa21fa25ac5030a0211bc25a40ad8bc602b427d4e1d83ca4842492c4a91249386e1ba836d0e8a1d9a3c7c76d075a1e3a475c519099623ac93e4e13887617f4706c1510ab9382670487f31c171fbc50b4e09943e1fd452e4e07a3663fe426091ac9c0b18040da4e018c8a18f46b686b49bfb10ec21f86010a6a1362485c603121606d26fdd1d323ca130480a4dcd8bfa37326fcc5ab0be2156a6d2cda51e5a091c12990e29beb16642d28a4e9be709cc10a4df18de606d46f7c5e10f8936967be914b0472449a6b6c53b1b4924367978d6d121a437c1258f369bd710ec21e85b5094137a699e90ec8dbb12a43048835106e1b7446b88bb0fa6139c2644de78a6a37426f2c5e12455378e0ac89e29bbf07ec15a82cb2675024e2da843b087a1acc0494ddb8c22151c21e89378ef224da6ecc603087e151c4004dd58f3a178a61bc409186d374621d843f258937362d7934c9b771e5c308843f0a8e180c0cf85e29b67179c28584a925b249f2475c8bf11d5369621d843d011e36662da849c9b2b36543fa87ed14bd365650b87e91445364621d843f0bfe1bc426f4d8d8a12499a6bcc43f087a49b26b9c53b012935b67978f4f21f608e48994ccf84ea3cea5f1c19d0ff12d6e2fe855c926f05842c947f98ff206fa436c60310031e740d285e28e17281c2218a0e8b8f149449b458b8be215722acc55908b50e0e20a847a869f17dc92c4007863e0d3c003805707061e9a2c4c51719ad0e0e2ea85c726fe0e0c9be43918e221c2c329438390020d7c1c18007069e015c2ea85d30b12162c1f1839107322d6c5f143918b1218442c586130842088c1cd438386d60d7c400820d03e6001c1a78057063e0e4443682a50d8e0e0a436c5890ba61d2c308858b0c26009c1c186c70ca6089c1cd842116b63ac44368db287230dac1c883838ba6171c3e3838287230d7c2e985d507be0e449c18801063e0bdc17e9389000e333c09185870e71333e08c872905112fae2748c72936b0bf4035486599f633d43f48cf69003001c43282150cee2002432c04b26f920062e385d30f8a19ec1c1c3831b010f165f78beb0e9e2fc218fc335000e0c7c172834f00ae4e3c400431f90ca001c1a78057078a183c5f182e71bb626d466783350e5a)) (q (ReplayFast.packedGroup 6 0x139609e80330fea4d82255c5e7151504f63f487f50fde04f468344538ca61e946c143cf8b7a185a101c385079e070a09ec13d001a00cc3fa87ef0b4218540dd8aad03d2382463c81590406339c2f385190c2e23942558cf10e264ef2101c7a30c220694300820319e212b49d4830a840718040068c7902b2286c3d18611034a144c06384ab11ca080c30b8cf90b7615146e683f50bc6114c2ab44ab818e489c5e281c3262e0b4a228c4a907db031c4994355a5121f742c685dd0a090d062568e78861712b4290926c852f14bc251413d80661fa43fa87ef0b4218540dd8aad03d2341c653813d19ce14642f3861711ca489c3df8296827b1fbc3f487f51a0e04f414bd2c318f1080e2f2927d122e144c66d8cf1095a080a09ec19d0fde1fa43fa8d07143638242d0860b02b21db43df84051086489c0a288e5027a33e42d78e6904361d943ae8cdb0e1a245c28d85b90b7e200c678845f0a4224d209ec60b0a821fe440185070a26117c9658cf080671fa43fa87ef03c20c2c1f68e091652360450d8d0718f20eb414b8ce70c0214d401981a50f4604f42a285e3095e0d0490786ed08a6136a1a0c7ef0fd21fd41c18d06827b1fbc3f487f51a0e286c70485a119f217943d18601262a04d4939926f106e1d3435485550882136426d84af0dda483c1aa40338fea1fbc29a8c790eda2ca41d693b30fd2341c50c8a1d143638242d08ca70f7e10144558843108a04d441c8881246605e41c2838700da00cc1a0805508a233e409e821b1056336c3fb807917e20cf43ed812319e2030c255935e88a316843f787f5165231e41d693b3194e1efc421883902f201b43b6840511020e1c420819d0a6a1fa46838a1b1c12182c2a085e50ff2200c272847908be4a3466d8cf109ce3a142be877325b612745f883bf08a208fc386833523190a5e18587ef03c20fb43fa8c790fd2341c59482970efe17f40a893148eff179c65387bf244e23949ee9274852f179c25c830b0fea1fbc1f68c790eda078459483ad27661fa46838e090b42182c67c85410efe06941c1857d0b1a24640db85cb11b633c4285927d052e239403688d708c2336c29d8e99093a4b6c251804f25f1246667c85e70972286c0f08b29026a05340a09273106e20e435488e91cb249d466d85070a163a64678810f0e2612d246dc52b24d91dfe653819d080a4f743fc4557895e483a1f6d2a10f021dfc3cb85e70c061fd450687c924564bac1f687c50e9a015c50486d50dc212a4285927d0aae23944738135244e22ec35481b7272e130c9d181a31d1e11049da82a5264a14ec97682151bd11dfe3c081e10fea1fa4595830b18f605545108d950c0633ec3e4877f0bba1e7494c8ca9033a10143fc85070a164d74679477f8fd21fd40f08b2b061631ec1d68cfb0c061f2491587c50e9a1b849378135272e1dfa428c46d12311dfe3a687e90fea2cac0aa8cfb14423654654819d080a1efc3fc91491082210c2838cdd0d5220e497a93e086170c2c9618ea889cb150435485350c02286c3c885dd0f421e7c46d885109b21bb422086530aa64d743bf8cf109ca200a9ead2fb09b14a86754922d8fea28163cb86030d2e1f145038a0525413aa63f487f50fde341c674922d0bba1a5a185c1e10fd21fd49618b2b06161fbc3f487f51cc6341a185c7e90fea1fbc68387810fde1fa43fa8d070c06179c2d08cfb1d52337428a84430c2e270447381350d524e8c3a6830a9d531fd43f48cfb0a8232a40ce81550fde341c3018a211b2a179c2d086150c1614ec75493d50f924f8c67984a90a16185c14b88e511ce01b42e286a90f2248ac3e286e127c14f8e23393c0a7c31d343ad939f0ca611049efc6ab093d3aa625c83b91d514f7628a850b19b633c494685dd040545262f385a10a2a185c47288e7244e1aa49d18b230cce3282890cf75224208e48a44197832e07129edc87f0e194ed676593b4a7b31bf49a753d78cea310a506c797141e283495953d5876a4f4e5f693d18fd22fca9e7c3a707662c329e6c4df0ab301342ac53cb913a217a5ecc3fb17b14f260ac83ff03852dd62018b74a78f14d439b53c587f6100c65852638bea498a9e1c23f1b7d3b9675a8ee4872f1d8c1cb53c181be1c5c48c53bf88c2142424353bd882a47da9ddc06704610d563ec83550e194ee633a86730ab54b6e2c6857d0d664b6a9dbc5df036906f60aa86f703793aa604886b325da0cf475453b598de1efc64d53b382aa05645884cc3995e330c65c53b1959a2adc2218abea75f0ec41d38bd0a75b034c08f4c3398661362914d22902154d6e9ad81c087a30eec1e84c37833a30da094c09102514b6622192d918694eae90b87130a52172c2e684fd0b1a1f6261ac50918694ea62c085e2a74f0ecc43042a18ca61b8c25782a10da54e9637a84dca19f1c549a7489fa19e227a9b1c44126c538c62058e30a5b34b649cf53a388864e7a9d0c4a927054e7e2cd85eb0aa54e763cb92b2a73717f40a381b6a717031c254938a88231de42088f70a73319d422a53978c064c529cac7610eb6194a9c9c52911214e469328816839f11840e7538f8e2e14029c5c1c3016a4e0a797c7a31e5e0f849c4c6d1096d482628692088adb031c25485ef0c1606741fd8793038215a4420856d11b54e168e584c120194e0e28684eea3f7145c25491faa703) (ReplayFast.packedGroup 6 0xebc37b54078afe4fbaa02c58d09394be630192f8a80707e40fa8394a1bb500c86e82472241500e0fd8253224150060eb81cca4ab495410e505b880605549c54f099e12120482d405b8de6016a9ffc51524f91d4e46086c70ea60a929fec3ff07f631a29fdc41f24614fe67cf80f31e214906077830e9f2717bc7c940bfa48202fa9b3c48126cd24de3088936932b067c4cb899524194fde2218cd8815302a40cf80eea7eb07d40fb830ea1d301d47684e2da1d24ba47169150a1d343dc88b82af21d11bde039859d0dee199a9f9c01506ad4b3e3c692cea7e3093c12190daa59f1e248f052a38dd64b3a42ac1dd0c491f260c681810b25061e0c3804504fa0444910457588c216a42ba88d90f1a197c7bd43798f2e17d442a87c50f924a8a056c7970c06067c30981db06f215dc2be857f0fb202b40e64acd83b203547724aa78dae40424afc95f154d2b2e78687210f05257e566895f15952b369f88acca50721542fa879d0f8a19cc8f8928323ed4fc63f88acaa7df17dc9f7441d883a2cb29f7c1db0c4137be17883090e712cb60b491f482ef055c1d68176959f180c6f7495f92ba1fac567495d92be25749ce4ab38dda194a540c9d913ba4c7c62f48dd8a8e15242eb85d911b929965328a8100f201cc5594a6594ca2cb291bc66f08b51b7e25d847f089118962d986248a3b13a428e46d98e7e04ac36f46638cc61b624a4c6bb05291b6616586d9246e25229f6ce090507284c52b87f114a5081614182048b13162455453eb99ae1444676448588c212129f4c01b002602629f3c2d50b0d4f9607b8f9e957713a455d533b8036004c04a4faf8312061c0d742b5856a4cec16782b91f5d4f8e8c89111046a44f23a3c7410e8e0dca9f0c013053608529eec5e103a94abe9578854a79b1c4c907924e9ef7169c7bd53b58bce146493a53b3833e0752206c40d1cb14cb60f08572827704ac09d50a9a65a042283fd0a920fd11ee20b81a708f647dc2c8830103a9174605b85d0838b06740ac840503894e9630084ad0a424e929d4c053006203cc03d539b8cb607b49bdc449114e215a9afc27d1f63062404a4bf59f622fd2837d06f054920ce11e8832a6ab1b3c1524be382b22f8a991c613033e287283fd07d20fe095c84241d1833e07427d8cfb126460af415f9010a6473ec47f982c926a93ec616582cd05823fa25fad32317ea3ec4167935497eb0b145fa5323a1fa3efc1619116a15342a41268249217542a6854825121414c5e3b88386a603180c02d52f9a57e1f121f6cbc5244e0fb297ac7790fc14b6e39c87370cd61ad21e7c8e5079d47d60ed91f4941328241b852cb833a0fec0e0446f81d611ba937c7790e36106c3ef456788120fec67943cf838607042b383ce8aab2f14913855485a7031c9138bc51dda0fdc3ef86fd05a545269078e8e9d0345243f9926e96eb06947404b6b96ea2daa72cc5991cb100d60fa80348b7f14442df48938a22224a244c59d09114a9e28492a699174b0c64552b3813a0002955c73909a61cca3b2c59f0a36031c3b252a5a57e48aa950c51325164dea434c86907bd4a560a293148ecb11843b2528b8a263bb2939c6f50a5e1372937cd030fda358a7b8c4151ee12fd61638fb495032a0403a8bf4a4db3e3407f904aa45b2a1403a8bf89feb0cd47fa51499a0a1f94681446f895a11ba7fad30b024523e603c88f8827301c409c81749ddb2f1491380c702df070c0e0857102dd3aa60aa81c29d3305340db4c6da73e31b42614e698f7e27826d9c6d51b6536063578d809c9316d498081949b0715fc1cf4a9395261efc54b4d818d56194a545c4b1016528762a3929494330c6c0844a0d83060a22504d28b06d9281655089338a26334a48cc51b0a1e2a9226bc6f10a5e135a47fc60f036d236e0fc8eec9063144c679482b8d66126a3fbc4ad25491f6e25692aa8eff3b2437687328df30394418460f8c02177c26f4555818e0b4a279c16b073904ce0a0813285a70b4c2b884f289cb180437c82e10cfa137a233ce49061904f620a8718806704f430180330fd21fd42d08615037613940f48d9514422abc233879d034a1a5c3e28ce90daa1bcc37586e10bce146402b8617016e239c45d84c9098e129c254844119e63734307877f19f5119e3fa87e909ca00cc557813d0aaa33cc3ed8ce90a32119a3edc6030de212b429084dc88cf1fd43f484e50aaa33cc0198aaf1b2a06ec30a81e9027a168467485e70c2e239c35484670bba17843ed8e7919ba33a4316874d27364e8c67d47db8bba179c51086d50f761bcc3758e6900ae4a6467d80b726ba23ac3bfc4430a4a3372233c5a10bce185c47388bb0bce180c3e287c30daa1bcc3a68057016e132426384a70882373467d808719ba16d429284671e861c7424d455589ca1fd43f48ca9033a00cc557813d0c0616842288ce90de2155434b4765908a489c91988e5264613ba307c60f26ba114a2ddd39706c60f8a2dcc5210aaf1c5c39b45558c5a139e2ee84dd0a5e17842ee93cd036d139609e86110f2e13940d28dd911fe4aca272c13d0f2e1fd427289e913d64aca272c4e709ca04f43fa85a1140a179c28c861711ca489c3df8e8f0c061de44f089df1fea31ca273c13d0fea139c4f589e92739139e27285a1033a139c228c5130bce185c4729227178a1142273d22d0279))) (q (q (ReplayFast.packedGroup 6 0x170e2e1889f018e18d22e1c5c3113f252c4a3939c8b873b2c2d286350a221184223834f0f2e227c422923323f613bc2e1911f0afa1da45de85bf02aa2bf244fd3c9113d27262d98bbc803f007c01280ef27e905962cc84430a1211840b249bb8bfe30b21e7c0c70eca4a2c1e749b99e8e3cc411a8f22936f333c1b747f98a161fe24c8d2f71189263e38386d292f74fc4799484780f2211a4bcc443254d23b60ab8f7a82cf059c223489f937226dc9ce484b8a4a3d0a0efc66d0ece190c35a416783be059c37bc34f077d1b9e0f183be83bf1bdc02b87eb0fea212c0b383bb03be398c02b87a9107e2efc3738ecb185631041a180791da22da20efc1df177110de44f84368def1bdc1dd8afe8def212c0b3805713ba276441f83a10f0231442ce88ed16ca05547318c2707f6216c37b8843151a20e40bc8079187a162c9ce8bb891db212c02b88cf00122ee2467c1db1cb9212e4258056837b01cc0ce81bc90974b0c2ba483b989a1fc462541678772059a2bac5750fce1fac62e4167888e0d3c0b3457598be1fc4630440196ca1fc45b34167888e0e8420081670bee015c3f887eb18422c04630876d02ae16a47a69257242e2a3c61f8c4d00ea3dec30384610a2215d441d85412426314c3b0c487088238320b3c401183e2bfc0ab876118a2015c2a0859d18ba1f9c62f844702ce0e842fb8f4d24ae485c5468c3d18963dec3038461106a235c3b492888ec3100462e89dd13b2111c0b385ab00ae1f9ca05932b18be1d743868a808803111c1d080570ec2157c5df84010fd6233c6118b0318aa31040ab8f4d152243447bd8075189220dc41d84430a2e1aa4909939f0f0e122a200c44700ae1d8462f8c1f15fe100447685f50f8a1784425862c91db111c5df8c3d0abe314402b81670de24e6462284431e9a2a348e2807508663db413e919c8ec3111c2fa816723e21e5c2be87dd0c3a1c7c3e246e796022c0c4bc897b06f11a1e303851100ea15d2223c0570dce111c34346e78fe61fc462b468798b21fd462e445f8bce185a0b3c45f02ce015c223cbb9088e27644ee939c888f1fd40efc9d513a64e720b3c45f074217d41de83b902ce111c57f8c1f16ca055c20f8c5f0c121dc45df855f03be30f46288a8d0b4e15047bd883511ae076c23092d31895111e02b87eb088e4a4c31ac98f13224e72223cb69068717d40ed931082cf117c1dc85f50376059c4768797082a3de41a189d1139e4e721a1c797077a015c91583430e9a111a1a1c1bb0bea0d0c9ce444792f626ec42d8bbf0d2e21044e389c90d524e8a1a1c01f03ea00940fb83330e2a485c7a6924082cf182c0dd845f07720ef402b85f507ee08cc1d089d913b627744eb8aff183e059c6148c5f0f2e1054613885b1082210c354883911023de462885410b3a05e491587c5255e1d343b08783241e1da435b86e7070a0e1c4018c450686015434385eb043a154c42b84470c6930a61dc81bb0bea1f2c476c42111da0da498a445f877a117a44ed3ef16cd117e1d0845f0772015c3f987e70fe22bfc62f8c57183e0ccc9428715083e4b7c6138b650c52210c41c889d11221ce462886b30b3a30f40bc80751e9a2a3244ec53d0a6e2a347bd8c3c88bf0e845808c5d0b52015c3fa87eb18b23184942841b083e30a46108b6702b21db43148ed1108601b441c845f18a6224429e85371139117e31488431072182c2a0880308be3d3483b889d951e3dec61f482180a6120403d88fd0d4d033e067889d1041425e1238683090219849b881eca12b1b54796509384761a0c02c93729f3b2ff43f58bf89e5b42ec7d18f9d05723eaa78ac68324a93c3e83d90bb1e5a322415386771be63c3c15b8f149be7011c6f94f2d9e5a41ea558c4bd02022ac283dd09320f60b2484b5093856e0acc8404f2da15e3cb4a11909e9e5b42bc796909521130d940d74f2d854e322479690bb215e2bec84c872b2136196c240867704b61e2c0d7804b042a0d7c12e909326de4222857cf2d15f60adca1190c1056e0a9c64490bb0e5619dc0d7804b21a6085486590c506be0d94119825d0cca120485790bf211e4dbe1bd86831b1e4dbc3524f2d9e5a508e1b581ae9e5b054479650d3854e012c85d8677042a0d9413a90bf21a61e2c84f82b72195434e84d82b7218942fe84a82b7216542ee85d909d056e431a85dc2cf0576425a697cd2f217e1e348694d2f8f121e1c85d4c89991234bc16182ad212d34be7d182ab1f3932268488f9f056e428a520c6470df524762a880410db1224ea11942515821fc46a18603284e2e6c5df834f1a222cec03a81552852081c65d8835260223449138bc5112634bc294861d0af634bc33987f11a86509c5cd8a4314821d6c48e8e63191150a6a138b9b0fe2350c3fa8ed11a7a01d45df8d10a84f509c0ed9422a84f067c3f884ed1a8550963fa8f4d1a79508e3fa8d3c991334bc644850301864f22a10c1e30c49148e2d88523255a3d0a0b7c8c3108205baa0fc7c118315076845907d04723c42a0dc0750a22041a98bc7711102200c98b845f042e1a62a0cc3d50d69505e1fd83a70eaa1efa712ce671cc20dec71254159cda1ee473f54138f32309276ac60511623b544015411863a042a0f3c1e70c49022e0458194a81f0b1c7b3434b886e0d2c42d540d80ea3dec21a810aa81705445d9540982aa) (ReplayFast.packedGroup 6 0x1c2c0d884fb03ba04d44bf83b502e5079e0de808f038a079c505843b003210f401085b10a6e2154228c0950939079e50b8a231b2a1f8c5098bbf143d06f64cb819d011e254c50b8923037a284c2d08e0908a227620deca17038a26b404789531246031c4ed85a9076a06f2047ca471b2a07144918a1703ce265c0478a031c1211842d08de70f2e281c22f88e5244e2f143df88b127b22782047c1e7132e26b450b808f0a7625fc01983b51c12379c503850b21723b2c1df41e7a52638220e2ca17124610ec0e28953148a25fc0f38a130b424bb4501850f1b2a38246f38a070bce40746f38a070f2e10ec9768a0308c2489c5e288b10dfa4d3c4f092930f7e265a0f3c53d03cd29160e2895312462914523cf4d1425291621d92ed1406285c2d4850f1bfa281c2f38a29132e1fa430b8a2311ca489c9618e68945338246dd8d94941736ec7048a1293e717a46dd8a1e93bb13ec1b58df8932b16ac70941c5942e248c00c8021038a361441585f7140627744cb899503b606d24eec51108c6276e1a7897e905710ec21e882a838b07144ed8a12905716c429b882a93b7285c491834f0bee25fc92b8a030a22276c50392d103b6118c4cb49db924617dc92b8a030a2211841a7897f0eca265c4ebd3ef0afa027a3b2c19d02aa3b4a0e2c92313ae024c5018e0b143e1e5c23085130c2210fc2a386031b76178c4cb8199018e1d9488f81c50ef227824ebc9db087610f44bf89d700da01d450186b3094215f47478e0893b717a42f38a1f13b3364450349d792fe248c2898a1724ea23a441c8679258627824e9c98b00ea28d24e8c0c5056b377c15a49cf8a12273a2b4c1550ad1273e2f785410886166473a89c791722334261899f8f5e154a4c1d213277d117e285845e88cb01d4232495b8c1a17dc0d28a1c9247282c49189c71489248e505892314961fac52349238bee183449189831416291c3f88a491bb236ec7a6925713e6267c4ad90e9145127362988dd09397069421049239246282c4e3c7f5148d27162d7855c937b184c0d38a1c928f18346ec42078b5e081a491c34f148922be30981691d59227e2ec85d30b251c1685486168e071e7444f462f8e0618bc382489d913a3a046af489f9ede1f1244ecd611a0e1fbc680483b8bf6248c2ad843b0ca5170e0aa85c28ffb401c3c690288c6b1bbc3fe45c58bea18720e1c607095217140e1457581ea3bc22b0cfe71f660aa47e9446588c2110c25493bf250e13ba223d2791e751006792823f21b50d0e3ad9412840f052c2b041c3917213220bdc15d2801059e0ae8c5a818b03141a184470c6a05ec0b38bbf188105ee0b3857508ca10040e180c502ce111c02b87eb189e4e4c62a81db02f62da403a81551da2081c61588370d7e234435488930e9a4e8a232c1c3018a059c22386350bea11940628167088e16cc30e80570fd64de231ac1670aeb15d402b4401888e070c0b385f70c464de41a180c4838703140b38447069e10040e1846586862c0a200c4470bee141c288817b0c45070e0e1817b00ae03140b384470aea1fac9318a9082f703140b3844703ca05ec02b41c3818a059c22384630802076c0e1446380ea16940aa819b0f1a24c2200c07508c203142d28463118a22cc2438447036203140b3840108860d0c62a446388c203140b381c3088e17dc310857f039a030c27784a9080303140b3844725a231241a1c7eb00ad070e02b87eb16d1031622380c503b60314223816700ae15d42fa9310827316fc40185c11e6903160b3844718be2d940628c510be2224492b853d0a5214c461e8a8d1896311444f82d300ad04de2d38bba818b111c0b380570aea0d3c57f80c521a23112062c44702ce015c2ba8bbf187a2274546807502aa16642fa8c5f0806275c4ed85eb0886145c1698c4b0a5218742bd81c31082210c42286a9116620e44138e590aa6122c0bc8139281a04dc32c83af018a121c23284631769070e0e180c321bd0b4e230905a82cf1c5402b8343088e4eac41d89cb24ae059c311861d0afa16cc4e6889d138a18d461e851100ea076c20080c712620b4c21a936a913b3d342234635888e0d0c02b89cb24ae1fc461f81670c3a16cc4e683b30c464eac41d893103b62d9a0b3c4470686015c4e59257275620ec283853d0a6227144e381670c3622bc3f88c3f0c6a27341d98931113922be223889f00ae0d0c22393ab1076495c61e84610b4e01d44578441088631442ae8135137a4fbc20048af80ea169c02b8343088e4eac41d8461090e22bc5e291fb03b610020b3c0570686111c9d5883b0a62271c254853d138a141c4e5925703624964310857d0afe16547b889cd02ce31746288c3d184e110c23080750ada121c20088af039a2f14061938282cf111c0d889c700ae0d0c0b387f10766251a4e6c05706862bfc3f88b00939717dc2234947928e314c2218c3e938f015c1a18c450fe2311a4e2c05706862a343f88a8e9297235c46693a29263031c288846102aa24c47bd4947a16e433422a866f1a5d227e1a78afe8c6b0d3c22345c38b4e01d40cd434380ae111c7a684470686170c5468b65113e18d461e489f977e111a31ac447069e2bfc0aa8635184e216c42188391ef60e947658c1e8c6b111c4ee89d9082a4a0a2e1c5c3088e17d490b89cb139a4e722e1c5c3088e2efc4e389c52739)) (q (ReplayFast.packedGroup 6 0x114611f823d137110ee124908c87070e0c21d88f304ae095479b443b87063cc4897825922710e0e1c1843b047e09047ae443b87063d1c1239188870708f412282431e9d0a465c58b850e9e2e22141c6bd078e0a420f3c41f0e3603b41aa41dd841226fa0d8c59b0a82181c230894a82bb14449704009836200240ae81dd03ce287c509846512b5079e0ee81b1050606c4004815d12b61e8c2b141dd9c1206c61c181dd001206c450941dd80121e744ad815d03ba1fd40f341dd83ba00221c1c947001107763088dd8801307740ae8009124627ac21d89f70fe227f45df8f4d070510ee00489eb0fea05721c1c34f13de2534288846312f907760ae800903ba10ec4fb83830bee4c8c4f584d70f2e114226bc15d001207744f587eb13fd07760ee843b0706184c6ec828283bb0e0ca0381dc88cb1e8c26b41dd8706077420b91f483bb0e0c0d381dd02ba119450f84d78fc6288a232c15d0706069c0ee856288a31fc44fe443b94520e0a1e7c55b06d615721c1c15d070626843fa8996870700244c9860d070637644d24383932e1fc40ae41dd8c1a10fc2a385f51ba907562fa805a838b095c1288f20820f23bc414810682e7196c293415d801227e40ae937f02e6294a0d8cdd90c2236520b3c0071bb105760ae860d001227e46ec895b0f46297c52e87e7142d057600489f9038a268c0d3815d0186104c0ea859102ce297450b83830fce297a0b3c00913f207144d186131bb105760e289a30c26059c491800913f206c44c48a5312d2144c0ee83cf02b910de0399410879f104c8fb41dd8dfa184c6ec8a5d0bd249d44728bc509e228f430089bd0f4605720e2c167124600244fc8027004206ec077896914a606ec0f48dcb1bb238220d8cdd914b9059e4b4800913f2248c21d81671346031c1a78a530a263734527927d11ca489c2aa928b036227949e48a1683631bf42088a5f0806285a0b3c00913f205cc52981dd02cd05ce00489f902e64a1452f41738fda285a0aec7e514bd024e496878e811f17840da4009811e06c43fa8093036205cc047815d079e2614004843b0a761fac52c877910b22684768806d0506127c3c186030f2e1c743e240098362023c0ae8173079e079c0b9815d079e024c04781c507f600244d041c582e605741e78093038a00260048282838b05cc0e285ad149a023c4c2896303620ecc4918027004226840f480ef018e502481983b913610716047898512c606c41d98923004e00843f58a590c221de44578ead134207a407783fb018e40cc1c7903682bb024c0d88173011e151c21e85b526b224dc0f34093836205cc0478923038a10dc2da9359012635b44f189b112c60c740ae89a1282e1fac14183e514b2180c97589d482bb184c0ae9231083e4b5a21bc3cf13c626149e7843712c614ec21d843d0fe2295c3f58a591b7626847478ed10afa4bca21bc3f90fe2295c3f58a591b764cc44d089d5033a031c1f2831b086d0f3e2c5843b003210f401085b1105614dc22841e78fd629620e2c1b10fea023a0d8c08f038a248c0b98a5303ce26240d88a4f087610fc7048d950c061e5c3088dbb09ae28744d18a3d03320fec0aa87f883cf06c45278a530bca165c2da8d6d12d2144c30b88e5244e38246ca8ddb1b7627943df89a2838b417c0b941b18362294c2f89256836306c421d8dcc836310ec21f89890b4638246ca85fb09ae28f422f8dbb11ca268c913885a83370e947bd4173811e248c00c843f0a8e009c01081730c1a07147a685f703620d3c04b89d701de066c4e693310f2e03142f1819903ce0f3c1d984650a1213bc4a18075063602dc77b8eff0e5a4cda277c5090952169c306843f0bee151c3cb85e30332118421d83fb0eca216c9d38841026a22ec35484fb12ba17ac2218c6c83cf25044bb89810a220c6c1fd80c7016e4d6a0cdc34f0b4226546fa801900420d3c04b843b03ce25a44d183cf0a2201d40aa80c70a623c240cd41e787661fc400c8021069e025c21d896f14a2274c49889a503b64b4478c8443147d06c62fb843b087e06c429884d8836306c41a785bf131106c649181b1079e0ecc232850903cd11964ab89311339079e0f384610eca1fac4d343cf88c228f44b489a30a121d920d8c5a70bee248c0ed8e5d27de188c0d8857f0a0e073406183cf147a25a42328a4e879f118438584ef09520f3a385c3b3118a20e43f5897511da279a2dfc7eb131916864c487f11315167e37980c48ac71fac3f88a60879f1fac52141e78fd625d20e2c173038a3d344aa41c5946205cc04789230fd61fc451c8a35139a02b49988a251336031428683fb033a031c05b831b26b507060b493b2837b05442b14173811e06f40b987f50fd60a0c6dd8a58837b023c49181c1037a248c04786070c9a1944322863d0fea1fac1418a2d134229642d28461033a3b2c74789e30afa1da40ac91f31086200c2a08a4d0ec620ea0e0c1c50fea1fac1418a2d134229643cb85a508c214441fd819d018e070488f87690ef2378c2df41c594a6268c518851307f60f3a0deca53134625a45188d951c12167c0ce8de7147a117c47292271d9647cc4f241739452294a047c92308760064322863d0042285c0e289ad011e254c0de81e71406026435a85110d3e01dc5e08f751ee622dc459865f11d205cc5098d9513e6245a0b9c43b0a62) (q (ReplayFast.packedGroup 6 0xb0c8c54a51a3063fe416391b2949f4d543e24a4b8eb2194a4aac5eb12a91d662fd87990eb21f0a51fc43d147e0022524c71700120e42523c607266929168ae8a45202a0ab48bb4a4585860aac7f14a438d5a4a624b7c5dd26ba4a624b4c9691cde368415b8e4292d325a472682c31b3925a615682ab1b5d0abe4b482af14860ab44b74a43855e45cc1618fde855f0b1416382af1fa928fe29584fe947b425485e4a39a12a4272345c68b0d6928d62c28583073127062218515138128c618a810501f249b214cc2990189064e00e8015025e064a514c79f0e821f820d9c36d1ce206cc00e8b7481c7038c7aa4a258c6e19049864a238bba1f542824a1f943e093c12a90fa943f46241259108832f13f427f86fd0186065c3e94107820e49f250ec7f117390fe69fe8b7107f22de2503c9ef15d6281a505d1690f0e4592503c3af07462c3a045c3bd011510660b484191861280e9ca92992455244e6fc921f122527fe09a861693fb198401e844893e7429c78d80ff1f4d27be4f78aef15d62bd24f7c9ef17920eb45f749ef874a2bac5e749e7957234640638b9293cb19dc16b8df309a60b5c443923904ea128a4f1ce2725ba165c2ce8b4693b7431c3d790ca93b33dac3d78f6693af07d40fb830c8e1b1e7c3d0870d2619256e4ad8f3293ab1fbc67b466fa772156c3994193832649ac0c7455b8cde19b42ad49d38b1a1f7a4e6c01501310cee19d80c4865b0cb437f49bd80b23c524adc95b228126e63f98b6e9363173431049ad85b2269e97280c4934b19dc98749a385b638b406249a18fea332a4cecf49048e46524adc25321b523d647a895b1dbd266e1dd8194932b062404e44578926115a191c0f50645264e5e68c0b08162d624c4c2c71d7926167708eeb0f163a924bfc2d5018925de3dc8ee68a8f07dc2a485470d8e19dc3294957853a031247ac4bd12ad22b62ec9380907f084406244258f7235d21c6c1831c05087e02382771f6107ee456881d0181047610480c482234f0c11f927080af04447208e4b1b360b0c0fd8e0f023a00441078047041620fc02b8d6b04b208fc21784251cae388c7238e4f071a3b1a08ec1111c82392c6cd82c303f6383c0f985db0b9204744c5835f06ca391c0da842f00ae082447a821f1ad603fc12a8a7d03ca07645f68b5500662fba10fc5db0bae151c2a5821e91eb391c72281111c82160c2c28e2307361a9611e837b179109c60879220843f01840168095021e02ca08ec145131504460fd8e0f043e08244c981fb1c1e087c16b8e5b1c96366c0888d6b0bb617642eb85c904e2397c3e387b90d4a262c1af8e4507c62f841e18e4f12ee2a1c6fb811d1caa137425f8c028d4b07ec7078e47022235ac0f9824304b6388c72b868f0ce22612138c1fb1c1e176c2e48bd6843f07ec70785db0b922f5c08881fb1c1e15142c085771cbe262c4bf823304ba09c413a8e231c8e395c32c878b043e2bec44384a309a6392c72d8d9b059e031210fce570d0635ac02a81fb1c1e394c24086a511ea49a410f837b06be39124bfc1fb1c1e012c72f8d6b0b0215dc91c8365042a394c72386711cae12843c5825b12fd04464c581fb1c1e262402e8273022238dc6fb49899326391c0fd8e0f0bb617642e4898b06d6397c4c48df30b0e19dc1af8e571c961f1c72d83e30f161ee466580c507ca340a4c4c1fb1c1e262c1b58e5f1326011c0f985db0bb2175c2a385450a96172416b80b31c961f1c72d802d0f7201844c48e231cb6366c72381fb1c1e175c2c185850b92394c26f84c106be0e6c722837b190d264e0fd8e0f131f0d944c5498995f6221c24984dc83f707ec1978988931b01249eb498b8bb617240db49858e561c9446e489d8d1226121c4c89d0711216624088589313392c6cd82c9018926162a485470cd648d20fdce411c960af40fd82d90189260602980f900f525fe2408bf892fb19b40a9497781e603fc6e782f11c8115e62bb857892eb08e4380451d81f612ec28e47018d0a370c9e5870092df0aac808496992d225bc7e782b91fd125be16782bb22a125a67f9915b056e465a4b1c36b056925764918ce892b7130476b4957897e3b6a4a6c183248524b62a29126913b227449687e9129925562cc925e92a72ea43f98bac871324b468283891a0525363f18cfe9297335c66c803316fd251e69287f31a3d250e3008c328faf16343eb84fc928311fc55849378886355a496c89d0fda1fac3f38d5c9247224c6a0491d99ee33e43f18cfa922f2b5c3f38ad891e700cc3fa87ef171523be69c8d3b0fe2338a476c60109b9232e6728ce30fde339a012c01b004a009c92142938d7a0a4a44dc6bd014a0a4e6df889b0525147636f847f247a232c28e48eba026446416691e291633a7c7f645618ac222c487a82ad21cd22c615f82b3229d22be3a793a288971204225413d8f4604f242cc03727350a0e155828282ef16a40bb483b8cca24720b2c5eb02c905762d3815c90571e844c746df8cc21b7a3fcc11726bd16fe01385be816302c49c4471b9af20022385c5cb1e5d185e2d493a689cf173427345e98bce23aa0e9c5eb03a516fe012921a8b4317d497e458b880638c22b1c1d9035d0a161428189050d0e76116839c8a4f2fd4277c2e10189135e30085fd1885119605280be88a344243c3910c88775074228843b20f1) (ReplayFast.packedGroup 6 0x375638682fd1445374677d8f671e663d5c7b0823d086a13045f34dcf9df63d9c2608f609b973bec081802e9b8b10d47034daf9b5e3bec07a8f06855f0abc2934a5785ba295a157c2790ce21acc35682ae9b7f503c77d4daf81f203fc7c5497981fe4042157c2af0da318b41a9c36b25f10abe10588fb0e6e07cc10480c5055e294421a83530a5217dc1a78e0d00121b44367878919ca2c9c67b8cd919de2aac05b859d0bd601d44bc46d183e60dac90e9243262a006c15246cfa02a0b1c8f2435386a64fb41c4853f0d9e1b443868da18fb2163417e8504841f10b41074d9d844e22126cdc6b90e01361612c823f228120ee4ec8f6b1e1620ec7a946d98aa21ebc36c4d7f86ce18b26bcc7410fb1303e78589d91ed63d842a88c0e9adb01d45fd41cb839607a2608cb7118221fcc60b4d6b9d8a3acc2a88dec95a72f7456b87f515a52f763f88bdc9ac32ab455587ef1551357e3d7883a9aaf46d48b0838b209934f629b8388845708ac69e4c1398263d9412a91b09827096412b8f5696e31fc43fa8c1291fb1b5c56d424b84963c9412c9114849709341258f648803100412582351e6504fe09f809483d7370c6bf81ea900b10f45b847a585f2450a22cc47508b119a624088fc87e307dc3d2935487bf4a6440243538a7e0e249f693cc808719a4021823900aa11fc9bd83f083530174055802d099606a41a9879d05fa0f7a6aac67b149134de02e8d369aa73de457d4a4b8cee07cc52586fa9a87124447d48fd806e196c4c088fd007d34f6099802c889319dc16b8df2817f00f405f844883f700f416384c103f627f269bc113013113e6023805d09f209ec04c4d359f5e0272699c65709824d9a698c52901dd34266718cf50886335a5ebc41f0e2a2f5a683c55114c9288e3898a2295df17d48994a6f94c62c7403b8aee87fb0ff45374cbb9a0e33a41fd8cba9a0f100c2048c9c99f706749a6413780ea169c4598839026d338684a90c6999f0afc8404cb59ff2440c15991609843431c6109080991f3fe4636d103059a46ca520c63b14810e763bd839c98c3446480982b322e922264448a7d00f22a82444c07500e62f9209bc889026d0ce61048339050d317e1b08a8c80b7016c0624bab8fe22eaa61bcc3715a531767a480f32091316e35e8c5980aa0876342821d27961bfa506c185141930ce0098c3293234b644c88c3496171fd45a44b099612110c5854c578e9a438a619c4b118653146628884495f301d403b8af895db01d403b8aec8e17177c38544b594be12d228ec0370a39009600980248897196c22549fd898227f236fc0370dbd16fe00d85be98ab182498b470b8bae1c2a3b2c50d0ec9314e32e909294d301b486e45c38a22170a2bac7f114d10e4678193f901f215d2150c7a507220a82380c4e90e0131469198862933705844cd4c4f8ee63a12626c41f0e19312e29e891698931f9c5d74c478fce2d2a2dcc5b905e21f6a622c7ed199931063f98d3e90c712a44314acb8dfa1cda38dcacb0e5a1c6a06dc41f0e2a036c5eb4c3f887a10fc5b84c3d801214ac52f48638a12218a61bc31d182530b603983af02f123e628a88f889ff13fc0044c2b89b630a637a80c4984f0024985451f8e2e147a611c6071ced083e21a91aa82930524107836c8aaf1ca43978526887314a42ab41738d0210e40b94c21859a3e8a60fcc1f0fce1fb469d4c1f9a7a1fcc6a14c15a3aa444c11d913e9817221c26d451f8a3e24d25eec7f315a1022e0a4808a88bf239c22f487ba0ba43042a890ca882f105c43d4a2394461f625ebc7df0fba16449ee4417882e16445e14bcd85ba03125e0c65b137929765e090b285b70b6c52e4bc1886a428a5ddd183231e0df4898432b865603120eac1d50189042e03a8511021521964328bbb0fd627546aa4bbb9aa61fb46ac412d850e04b41444bb9846a444a3abc757116d1dd625986d287331dd41cc40b5a3f602d461b4bb58a5643b25d4c51700012e762ee85df07bd26ee2e585dd0f851c6629089bb21ae25ba386c70d0e312e5607f90a095671b8c5594b758fe6323a5b8c50500111cd6297873493ab2dbc3f689d496df33dc3f48cfa853b0a7416e4b3585122f7414349d599f61fd46ac46238c461fcc4ea46239aae1fd467c40ad815a3382231c5f703b6188a06ec51108c502b65b78d3701ba2e5459a8d31015a34d43f88d3296df1fac69940dd81ba34c459ac7f51a65037669980dd069e2cd206ec0dd250a1fac69b40dd8766055465a87f110b634d442188390fd634dc3cb87f51a622efc6848e851ef615f406e895e96d32da45b79115059e3ef25b7c2cb059a403a5b4d027224a0b248ee4b6791f60f3a428c70f10a12d96316838896b308ec89b4b479b8a2d1c60d87ed18252d1e3f387f318292c06580941e96074f4c5f74b018fea1fac60a4aff8b9e0f8a57ecafd15fe0af415f901495ff4d1c8cd4afda23643fc1618fc295d70aa48bb4ab180aa1a0c97f49f58cb21e1c4de49f193ea27b428a89f09523045439c4a8f8af615f434c4a8d8f3a0f8a410c037104128fe21f8a3e9503172c2e780b2903346447f682b722a90c9e40c832694c3098c34793ba94bf10f421f84fd001129760628e2d14ba297c15582c521e1297e87e82b921c9297671692e905963b0a52bc2af018929465288a571fce0b148014a57859e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc293827904c609ec44391311e92464402a80fb0dbe4124452830924d22eec10c464d8c9a245e48b87f10fd62b6a4dac0a301e634ca490c4c1017d241e82489bd226123ce11c8f48917b31747f442af917a01043888715055e4a8c1c442af8c320aba474c0fb2091164e6a68cef0fe6351a0c5cd0b1a1a1fbc687417f831605fc2c948bd83e607dc4d1489f8036004c04d48938d12372a104c20910f71b44293424d849a08d41209114849b436c1269140900b07cc6aa46db83d233820e6d0c5211e394481a416382c60732104c0410e2a08241c485310a5a224460585268413010438a82088db32b4c6b04689820a03fc80642098a4e01041c48f4d0bee0d3c92b88fb041202741ef873b09f2295c6d782ff0db113e61808a5687bf1a2433886b48413149c0208a57071217dc92b88fb069e3d3436683df060213e439d82ff0db208246d746d9871219342168c4b2012471c8e287eb0982224a326caaf155a1f8c5554209808e025c00d8209054913e6180925711f61c8c13d8279112236bc4af82ff0e2e083c5528aa31b1a2a821efc3890d9a17dc30681f3034a0f7c39d8529001202c4388820d08a50f7e2fb81a50d9a18340f986890ce20f7c22987170161124686d903d222a27d488d43d987b21d241ab43df8c9a2922134c7150711073e12d82451e9244c40bec047117905960b5839a818310fc17e8804817b307c0e740418e661cdc0b2919723321ae429380410a62148429786db001219c48cc81f304661ab413d8263120e3d24898838900aa02f2020c5270e661cdc0b29197018209e41b290671afe01047a68537069e23ec04e919109f60d9c7a48a650aa2466a020c67104f20d9402092bf0f9101061b2906709224644330804106ce0d648cd86d92301030639986710e6e465c8c180c11e9a14dc1a788fb232205f435a809d0cfe1a3c7a49131048627bc1bb8d8f10ae229c7f484c113fa2bc403a8a7e82fb1cdc060853711f646442948009069e3d348c187330ce2465c8cc86b903e608cc356827b04c60f7c7a4913100aa3fa4260826902fa0872134cce71a7e0ecc59c417d8fce1f8c66c8aab00ea2c9a060d18301821b4439986710e6e465c1c493ed04d21ad427c868f226205f47a482430d5730443558bec82fb19c40f9858702fa4bc2355cc1117e21fbc5f742698ce207cc3558491110a1f649a787730fca466c1b582690ecd1f963c487af1a06305c1d18c9689f31ccc33881f30e1a1f2c39b91990d6a4aa429f868d0d1e3754511913122a213e47a4824318b503063998671232e07cc35680c1266e0f7c30ccd9514b2284c3f58a52818309ec7a482632262015411991990d720e2405ec7cb0439000e05e8003018114ce0f285328ab3180431692f90f8a156460e416594ae1cdc0b28521001214bc29887330a4e1b6c13d86188db719c436886db0f9350641c446db8c02177495f84df0096054422d46198ce218040f982630d5a0f7c30c83890c223b243ec85910b06163490784af09be178c02789b5241901ee018807a8d9f106c901468b8af615f42dbc699249d05960b28732890b0d9495f41658a4e059413d8737008e126469b8c3f0b0e19c452b81f302fb126435a92a90d1a121408c853d265a06bc6f8817d02a20e242db889f07a9121604e834f028a14fc97c8dd50711073e6738ce90fca338a0b2c73702ca14f429d81cf0a4e19c435a848506ca4be495f83d5071112160b287370a76149c33881cf0d6a1a3c47d85070a7a14ac078869b090a1a2c6e8836b086a09543168be702a20f146fd41cf8d660594078852704c609e447d81cf0d171a2c7ab41cf8e6e141c0b2853d0a5630f429388fb0ce2295c0f986db0d5a0f7c09a84350d360e2476487d90afa483c3b9815326361b3c3c48cf719ca33bc0e78cd88d9f1b3c4ab46db8e6e141c0b2853d0a56149c47d82790d361212345cff914a246d4703913700624f0c9c880c0890b03c40d792f9257e07840ec83890fb24d3c2be8b5b090a252c21a8dde890b278c1c4868b0db6121467e8dc51a711b6e67f8dc51a7512163f88ce319ea1214676468b8c4649f42a088e511d22f14479868b086a1fcc7038d3e8d172c9c6728cef18ee055c2308ed48c331c34157c3df0711059615785270ce2295c0f987370c320d94490816508ea124429b86db0d164be46b08bdd186e1fd456b468b9b5e0be434546db9df63d9c7b48dbf1ec227f435c84c10cc21b6a345c00901fe3f1c11f82fd0e1a40242168b0282cb19c41b2869b11f61ad4954853f0d1a183427d83670c5a2bcc4af868b15562a845518aa5155a1d3c0b2468b9ad6183435a868d255210b46f5887b0f92186c1c7c3bf071e1a2a579caf31df63d9c7b08c0f13b2130418e8ce695e703fc6d6900b1f463e5480a87c91a0d248633881f30a52149435a92a90c8a1a346ea8d7f0711186633881f31bb60024058861908ea124429b86ab124236bc17c8dd101fe3f1c7fc823f086a0bf43868b029243377c21a8d6115e62b3c94c8d751aee24826efcff9236607ec8d64af394fa2a8c12a8e068c3319c447d86b50a7e1a3c6e8861915e609545b3c43514f92bce89b8e07047e29fa30cc8fb01fe3f1c7fc900b1f4608fc21a861b0c322f945f3888916ce110c1a78af29bb719c40f985290a4a1ad495486450d1a37546ecc6d10711) (ReplayFast.packedGroup 6 0x6dc3e181c906ce0d8421081e902c24912441ccd70a1233b23e4c60301be4c2c3e488828b6f483c2db4911a2a2466462d8f48914b483c52c40bd817a26b241dc6ad140502f619980bc8ff33c343c147f7a22a403c15991708cbb443c8b582b32011171e83d8fa2880310042e389aa88030dfc9078a4285b3464c5dc913e849b09348989339232902f605e82d90cb901ee03d84012261197605e89a68b8f26bc3fa89b2838f14645f340bd8cba0bc405e86ab176e0dfa0c3c98d0b8d02f619a80150e5a1cac17888e90412305402e8187114a20ec0c487f90fee4afc0f480490fba071c0db8601017a12f489e91cd04764442475c1b7033e07a23fbc1890c0607a40e381b68fb723ac820465d865e031432e9043207a0acc7c5465d866a0054396872b132a1fdc4a287db228a477c88c91d900b219746298f150a36145c5b886f117fd1f6e3ed913f222645bc8ea80590d7a197478a87eb04391f6e2748911180e1f6c43b8bff0a2e2fda488c4e90fda1fd428d862f1222202c93286a71b8645024a2c94515061fcc3f68a870e362a223fbcbed14fa1fdc89f911322de475402c865d1e2a1fa48ec86bd04391fde28c851317ce1fdc5f44995866a0054396872b11d2082460a8ad309d226541ef883b031207a404e8bd723fe2b243f68ac295a745148ef823b2231265600a872b0e5a305410488e9066a0f7c5528877132a20ea553cc13232a460c12d8f488497092c87b8f4904a6465253fc36b0c5920867a49049230646448ca878d104124061318499008e3dda07cc0f9120122f66d788bc89ab13549e14a599d921f62529c0f5206924a68078f8b265e2f0207cc0f9201a03cc82840f9820203ec7c540a781f2029a02fc05f1251290e355878306fd26764ce8241047e3d92479c8f3047e08f47ab48f39e92090c8c1407b880223cc87b405580aa01ea4e8c9d10f8928967e38ff904863bea452c8a51f8d24262e6890893a3173460e45cf8b9e30ea4bdd12d22c2090c7a0495b9f8e3ccc080913e928f33a467187e919c924d65558aaf0fd22aa22dcc5b9126a163494446579e823d9c15d8efa8ab33dbc98942af9c5e3a5c1bd8e86808301044bd91368083010411c93f12205010679282371ead005600a8041055e0b8c16f40418ab2005615786d100820cbc199923909b61c9c00a455985be01041578333066a0ba417286570e6214bc2ac86ab11d234d410446578c021cbc26e85dd0f8a1f741c445938db2195c28d85110b2635243f88cec8caf24dc669851319ad082632b8209236208dc88a4937928e1fd43f88d2092033d8c77d80f71e0d23f68ef838b20a51f9649b8f68819f1fd469640418082033c3f2826887bf0f7c45280f711d7414c11d903c914b3ed411d900e90774204847823b21891f9631686030f8a1e6440286af85d20b7a104c6af0cad033e06786d100820ccc10447c9a56a290a104c0cf00820cbc104434986924454792825b22050d261a4824f04a23d921a4d1b104a63d5a104c6030f8a1e6c99b93010c5a2b3c06284ed25f20b7c4758349054a0b8c00d833505ca229471b88fd0fa20824474837e84131cbc1bf895d1b9e082411c91168d5f091411d910286ff2c04581408f8b9a023a067c0cf002b0e24020832f018a0cd4357801505da0bac5eb837f0fb91abe19a832f05ce0b945eb81710fba02bc2e692bf0b234e1c0da437fa57e051436d4015a50a1b3c020832f066648e406283350d564fb43578bd70db6005439786710b0e051495f87d90f9215f4a024015a472164402080151be619ec0a281af03120dfc12291dd0fca47822c8d12d22863f1c480913c86ff45847fc91b3120246b200ad239002a08540a2867b257e0dfc3ec83591871005600a804b257e1f642be85910ee606541ab836706fd1abe0f982f10fba4afc0258145028230bc36d437f8d5e20ec1bf824723ba47848398d5f234d0dfe8a1914720c2357c89a40cf8082033c1bf413f80ba011409f48e991d2256a4dad0551f160b3481e48fda21e471c37fc2cd20110dfe16f82e705ca0b8c1978333066a03145b488a50d061aac11d9117223240f47da910f0d7201643e886ff12224994110837706fe44044da80bd016e23f24dac1710fba008c1ec49a3816e2a9a452c8a5228525d636782eb144a08c2474c8e90476091c79249379e820e2c78348e9a22a3d9411c91408d5f47347b082472279195e8a090db04a244da0e7c46d0a7d05c694293550fb9033e19a872f05be07dc17382e505c60cbc062817123c6475c8089055238e450c07b80a309d201643e880cf0c5d05c652f8657039e02f41aa931f0db21abc0b848a59f8e0b3486d42df85be274236fd1d70caf444c166900c87bf3f1c07b9040839f082425f935120263ed477d8f8b1f8e1ae40e74209a70a12fc25d900a839f13a44ba417182e2062c28d85111a5501060e782af008217d43e287990c5a201429341cf855e0d3c1ef873b0a6214dc29e8209232a465c020852711f6464436f88a523360d9c8c1878d0cae073c6068c0108862fe232bd1970cae295a452c7870f5e229449b8d3e8caf08cc32b82fb060244c48248fe900b226d478a8f490f1a09dc8c148a58f0e1ebc69246df91f638321efc0410e2a0abc02082090e4622448c98f4d0bee0d3c92b864d0dbe0f7c04e89a31e920c0447446dfa32e)) (q (ReplayFast.packedGroup 6 0x30fc90787d90bba1e7c61f86ab049a1ca46c082d90a02164a0bfc015000a04fc060820b0d8e07dc24880ab07be1aac01388ad0c22093403d866b0e52483c09287d90f3e22146c0868d02fe227a248d28509950f7e0628015000a04fc060820b0d561b641268319046a1ca41c9d04901ee464a060c1f70ff203046d8420b827e005400283110cee082a188c2e7187e07dc172931e84170ccc00a8005027e07dc395871b0a4a1aaa0e4d3430caa19cc57e83df120e0afc24841a99fd203f4806413f802a001409f820b062206a439c85350d8e0b5433b86fb07260054002813f04160c440d487390a6a1b1c16a86770df60724400c2890ea30d9c1b292a483931b1c16a867710021bea0d4c3890416001400a86f1039208cc09f83110e720b5406281f709c618643a8804726ca09dc0d4883b016e224e4a3895d0fd61fb469c483b9f8e24a4805475189c60b5445e80ab09960bf43ce81a516690726188813f0416001400a82d50cee085402381c906fd0c4619a80150e5a0014173820b089203e4271420b802a082c18841eb80364af20e6c1cd226243dc8cc904903d64642365ca53214519fe8c882bf22210f7e7e389f51f150c461888388839f1a6424781ce86230f7c09f883b0e72005400282870de61b1c1888393823213da188c6f3018a1b1c3d38689072613dc436828509ea0c440f443938de6186437586c7054a004c00d906f05fa2304062828726861a243d3824d0f5207dc30184f724861d4c142854f0f764a6423a848f15fa19fc34c87870cb21b2c1c988f711c61d4439f92ee90a721b427ac4f5016120ee09f83df0fb709341bf43df802a04fc1ef80048a4b001417389950fb50f7e19982e70e5a1bcc363837f11d230541ef852509c504fe09f801504171bc41c4413f9076001400a813f27ce0b5433586c70df61ca452f8853024602ac265820b05aa0854025939690a70054002813f10764f9c394862f09c724d427187eb0fea2b5241dc72b0029200610a801300964e5c26547838f760f641b746c3820603d48284525822e13de2768e1d015e0a92188c311118104fe00a866b000a13dc00a83890de6031439586190a4a00141bf8853027e1a241c542359fd23f1c11a8fb487171bcc378866b0c061adc08781e1071602c440086f30d8e07dc15287530036004c3cc8d8101350e2e43b88510d6904fe1bf8853002a0e2437980c50c32001434486030d6e04fc0c192bf272e1d4a09fc1f7267607a41c584cb027e0c4620983108d6f180c4858e1d0f761d4a344ce191cda0afc6d6462f8c5e1adc8c986891ec51ade08081031e9118be7f486891df5149600a866b000a1cac03d837f09ef1ab40fb8389002a18643638a0289c72b643f68ad0839326740e491308717180c196c8eb035d07264ce81c8861b404c7ea838b1f1507266c28f32817b3e548058551202902a633b81f300531b8450140058392005405e867703e602a43e5830d046623cc0028c3d0ff2138c39c8113022a14d401486e5020f483c04787d88053041c01480c50df60ab435b832c89c708cc3e5867703e609ec45280290d6e1b940628107055a0cb6896917518b23d02083d0131f8e3f5462d8efa80532444898400591e60c3405487cb0392005405e802927da1b642718739000a19dc0f986f50dca483c2db87d909ee2214234853e800b072400a80bd01521f2c18688f300521b6427187390a0e4fb406182330c2219dc0f9852500da011c02e920d000a14bc3008e05129a22d2002c0c50db21bec35b86c50d8624b490e8a45000a0c6c46580b7264233f40838cf6800b44c48cc91950d0a0cb400245258052072400a80bd01520c3447993ed0cee07cc3e586d909c61c34144883b0189138e119827b0e52224c488895a8053005405e81c901520c3447987cb0cee07cc37886e10de636c43cb8783269e354c3b98f0d264a00a40048a5f0a4a1ca420a83570012138c0628603245604b41b3836b116a05b44a2890f055a45d48b690650c5e457a487d1992322419c8c0862f8c5e00f409d882d121d25167f4900f1ff24cbc21a8a1691e70724187430d802a02f405488f30cee07249f681f3061e251418686e5241e1f640f992bf00960504985430d817a0724054801511e60c3c4a286ab0cee031410a8047061a1b3c1df81e11d6925160f980150cee23cc9f6870d0d561b644a286e5241e1f642f085cd257e06d40a281ca928b19dc06282150632011c8988f491fd226740808729232523ce37086f326661e0a054c1c9017a0c3c05488f30f9300541c486190dc21bc4105c0d703e6001c1058ee50f922a42479c01507121bcc0628677042a0dfc0258047061a0e0e1b392a4861b23cc4bd8a25055a44c2054c0bd0712072418780a90c3207cc186838304f6011c02e8603241a490c2768a0d03950e0e0e4830d002a02f41c4830f01521bcc06283830e520a2441dc3bd039632221c1c01507121b8430c867703e620ec39c40a9802a0e2437986e10c3219dc0f9821506fe00440258047257e48ac05483670e520e0a0e4c33503911f5e27e87d708da493a0e4c333017a072400a872d0e560b5c33b82150096004452f81f31bde4c7c1c486e10153180c50181b70bbe4d7405441c9802a02f4396844901f20b5c33b821500961cb452f81f30db20c4c370871b0c06280c0d792bf272e) (ReplayFast.packedGroup 6 0x140fa80151b621bac370817e805301ec00283070606056c11382f903ea00540b9828b0cd61ca452f870d00520e220b9c233000a07d400a867704c605cc1c493ed0e1905ce00a8677000a07d46d886f10de61b8430c84e3112603143298a4b016e1cf457d8fd5201e402c809932f03de1af40b9415b800a01ec17c8285000a01ec17c81ab01be002418181f5002a056c3868677248d056e002807b05f206ac183815b0f920a2a0adc00502b601ea0d5c2611359056e11182f914c226b209fc637049503e674c8942811306941f0407b80f6001417781f501f2099c61f806112ea0e24002807b05de07d407c8267187e01844ba801508920b8c175808903561cb419786f1018a224c05b900d0cba318428685190a2e1f4409f88771a9504fe68f8d230fd6335a07cc00500f602240fa80150e5a03e40d5407b802a00140fa8089035601ec45e8061027e4fb41c482690c224b0c45682310c6e1a5438687d905ee17742f089ad016605f4023802d1eee056c2da81fc827f005400281f5011206ac03d86f10de604fc062837f11260c6405b8fe88357138c09f86d880f7001411181ab04d20e24942823504d609849f681f5002a26b436382f7261a18ec03d4235811222f436c41ab800a089c0fa80150dd61b8409f817f8c32280a09fc715187e1fe2083c13f268a1204083413f82fe3d22044c335011102860e48ce2811304fc61f80a1000a07d400a80890ff24b0c0d582350e1a0bdc4d682150022011c11892c10497190437d42358c6e19dc11889ad003612420d5c089002a00140fa813f187e1bbc372870d241e0bdc3ec89ad090a04fc00280150dde30fc0fa80890dca483c3ec88850d1e1ce438682f7054e02840788401154e046452e81ab214502261c4813f011208d439c80c50142005413789ad0d121e9c1bf82b3049509be3a8813f01420224137873907120aa44d680c50f4e1a2400a837f154e0ace08c86b68553005433b8215008e2a9c1bf426f811208d6062813f187e028400a87290246161c4d686890f4e0e2c1c44089811200520d5c32510d6246c0d582571aad028619880a0839b08d477d40c1a3362bac88d40a1839a031409f8005018209b439c852b0a7614d412f8a3f01e207d400a92e50d8e02c4050867527321bec3ac8227252d028600a800504be031497286c704da4d0c1358233041e0aa401e826f0df619cc57e878705b223dc40a88a70712124405082b308963d2415f8f24856700f41598937088602ea159d3f7119509be00280c504be1e9c34492e5002a1bac13742a99fd23e2c77d8669202509be0fa860310da1d4c1139298841f19fc80541cd800a005437286ef0de604fc51f81f50712483c6ce87d88393220c28a850b19a505fe7a082a91e49041e888817f2321030608380c5027e001400a80c104c209bc97287390d8e14d408c81c90df618ec339838904464a1492541c9802a031497286c709ed030600a813f020e031451f823301e2048c96087290a760a2c47d86771042073436386fb0182005436388fb000a089c17b8a4b041e07248e891cd235a47143c687d11a09073641081cd05660c343c68435064e0b620e4cd0903920ca666e87e919b10b6632d86a70d4212043408f6885670acc8054107827e28fc00281f5002a1bbc37282d904de1ce408c810701110b6600a813f000a1bd4153823301e2048c394853b051623ec16a882105b210d4186d1b51ff201f48b042d9846603c44d6812304c614ec47d8821065221bc435880b101e246c18687e503560acc32d8481007e4ea482b42b3a3a201f48b641ab91fa45c209fc269000a0bec09f8015000a1a4c51f86c103550a1612f89ac80f719cc9254005800a1c5403d424d8a1a146467642359e820acc792418b83161b0c1c9420b80c6126a0e7c2ad201907368b882ad201d02a630093d480f701ec002871700121c4405482688393224c22189d51a1106ae33b81f3140501ee00a80050e4201ec18089ac81131bcc1c4407b871201ec00a80050e3e022438880a98152005203dc015000a1c7c044807b071106a60cf89ca82ff0aa48b64089887a10fc27f407b802a1bc437580050e3a1c8403d871f0d821c5c388817f03ee02c452485490dd607dc94c86f3018a1bc414381a9011201fc3d3860303ee1d4c0d584528353224c06284e3016e062e0d48f8a82ff001409fc0150e4226b203dc015000a1c7439087da800b001400a807b05aa19dc105813f0d8e07dc060859309221bec61f801b0026008c90782150fb2033c2e6879f0d9e1ce434592ab07b214d429783cf04661b6445e8277012e20ec5048a0d0d9501ee09f8005002a01ec05585930dde124203dc07b04660054002813f0182082c36381f7187e033c39c828702fe14d429d8119011203c490c818b054e07320c5c0c50df6062c9a1417f8416005400281f70d8e04fc61f80cf050e1ce40bf86ef0dea483c3ec81cf110905fe0fb86c7187e033c11980c1018a1244057934302fe062e33981c90f0e2bf20bfc0cf050e1ce437d852f03d60a1470240cf8cd6229203dc01502fe1bbc09f80050b2630fc0fb86c7241e1f6410580c10dea1e7c1ef85dd23921aac126807b046a1ca46c0935105b24f8c25e818b119623bc28780ce8b2703049f6852583ee0bf498f43df802a05fc3778005027e030410586c703ee))) (q (q (ReplayFast.packedGroup 6 0x15448f24009801217ea115c0090455084600482108df3002437c40838012020a0b2c00902c90c2e004830a8837002420d40cf8012033a292c0090a4916de00485b68faf00243eb47f980121fe2345c0090d152516004931e87e300241f841638012058a49ac00918990a8600482a0925f00249ed492d801225ba494c009156524960048a028833002420c4921801230c2386c0090e1918d600486349233002494b491580124c1a488c0092729243e0049148827b002409e437980120de2485c0091599241e0048d80920700247fa48fd80123b9247cc009261123de004932691e700249ce46c980121b22478c0091d9105ae004816a91df002478648eb80124a62474c009241d22160048884914f002492148a580124832374c0090dd1194e0048652805b0024016424f80ce0a2211cc2cb04723d7c11b8f388473093c11c913a913f09147d6482584a208ec7e246df8dbe09445ac46dfa1b6091488146518dbe194416582cf1f75010e8d791b5235a440c7ab8043226d1f6e16582cf1f651d4687982c91fc11bce17285c68ca3448c16490228c932094610463da2b23f7416191708c334cc41f280c4887f1cb416f42e183ee07cc9a489a685bb05547548751108610d494d41679d7603120a1c5cd2605021e00481f7257500ae16490ee8043002448f81af0286483200cd24b088e4fcc10a400980124fb43c0801900130084004401980324fb2013c19f03b6247a00cc0090032008629488a4803318646dd8167003200ac0138021010e19243ed86f30da20b82043c0870de60cbc16e408780121c5c52f8507087e39e45da800502ce364400c86510c7a031445382150666295c36a88e9028a4a943a68087176e0f7c1fb889f07ca27e43fa89f6810f138c6ca8893016e29340438a2c91d307a464448a7804e19fc39688a691c710cc00248a7818a0b7c3ed8bf4914b1c5c52f489f9426265c4f08a0f17c627aa44bcca11936110c64e488381be047a438d2271d51163e2c7839a8d6f29a489089031e4d028635b80a090df48ec4cd483b90763e0c167903e90770b2c1648f8e904b209416582c91f5520967cc82cf210d20861558f910aa23f62407c2c3056e418c2a8915490170adc8a947e59f3e3e8c15e8f988b8f41ec99485c68fb70ba41738c3e80f701ec54447c98b964eda06fc0df184d1dfe17e8a568eb3198449045fb8bf64b9a3abd31d05c11d469148ea88457500c11544f382da08cc03992b2845708ac2794719834239c2388c03316e51c162968d248913182c67d866687bb17ac24441bf82aa38fc1ee81be8deb05440d746cb907a05548a546c38f6a3dfa09cc0c702710a766b68a86832b0a740ca421184220b8214ec01d13990846108829d0ca51b069ff920b12a9022e1238fca810716bc478808b01051ade48c8a048aeb07e493c436f83f218fc0f9864f0ece0dba1b9c37326fa0dc2256cc7b0fd231da1cccb270fd22caa1a8c3510731104628c84ac8447104411144918a1215d2142c50d0921099e14282668d431a8434b4457925e115a1a5c3e50695114e284845285170eb41454319875e0c620bec26102f91a9e1ad81ae836721c40d946a19b221c6234ac2471561119615d84648d27279457d4687848226f2340c0ed001230ba33fd2e509962fd228ac515154119a667987e919dd065e25381968c8b1fc466645e7971a00cc68245b98a26337a1a5c3fb062e0ebc1a545a5a0d2468c2a891a487bf0f7c93780088a430c6ca0b44ad8bce02dc382441ba522313438a83330efd088e20d822286171c5418584ad0a421f5c37685b888cf055c3b6868684471de41118467112d0c2e38989d30615164e64f858b8f7e31ca1c9ccdb155a0e4c594457588861664230899088a7110c2f584528aab2af43f88abe8a1f1fc459b450b8fe22e62261c4a908c2142446b88b9098513fe1d78079090912460638eed104602dc50c44858b4e1d5c9df445388c2249209bc4a9139d043609b882500ea0432225c60b02b21db491287be827311842d2860b02b21db409c808c887b1fc4572440187fa2d343f88b4e87fb1fac62343df88361c321ecd2c316e50f3e50e8b9e8753031c1c583a885532dac15443a99046042a1c9cd0319e203745c5438b8aaa1f4477643439c4215ec28f41659d3636a40b2433180c2026a193cf0f1f550c960ce8c9a863305b448a83a918ed0c368528fa501fe3c5a16ccb5526ee2f5216acf13172a3e82154c2a91b6e31ea159caaf04cf099c53842a98b1637245b6428b8eda4ae2142c40307f909be2ba8a6684cf102454b424ba33e3fac0808f4a846b03f40818eee846304047c341ef922a27ba0d5cd270a2e35020bfcd271a9e144456c41739556336428b8ce482b7056c0398077165d056e55a807914cd03069168af480f72be45fe402980523f6c07d8f84805303cc0809044802b0b5491c4005800a01ec176800500f60c1c014822d0d9e0e2430c800503ea030400a4029802a01ec00282f9135a19dc181802903ea4eec322870d071201ec00282f9135a00a400a867700ce3b1c9dd864503ea0c0c38687510052005437982a8820f179c47c40c186864a5a014c07b000a0be40d58005044e01ec181830705f207d400a802904da097c0ad838927da1f7c386857d0b1a19d433986ef094203149a28107018224dc3c38cd882b7) (ReplayFast.packedGroup 6 0x1fac7a68027069e01d45cb85170886255446988d52426197c243857102f210c421a8f6105f646421dbc7eb0bee495c0138b8e8753246447587c486df016c3f58cbd196e0b4c65643438bee18742bb80410c1a1e740d288d110da02c42dd43198186076a17dc32b01390b0631a832f04210ad62e68afe849717c427d906d11f62fd43ab41ef900a0b6a0edc5290e2e0d120e6c7f1158d01060208a410a664344326404180824b420bfc7e319b102360f78a07011a27ba020c1db0081023618c8b2680873fe48d781011ead01061a18a41011a14c4a1080410fe21f8c2968b8d19e62cac06e8cdc808314c4a108041066602340788a41112214b402181cd049634140bf831b07d6464a125c0f10fce33bc5938cd9018e144403a838b0752000441181eb26da506c1619050839b31245c4408d811a43446a68a411aa21fac678408d811a14c4a108a4121a2092c0e690d10fd61c12125c0f10a5a0e4a046c08d21a22eb45208bb10fd62e2a046c9c921a214c4520808d169e11d407883fd0725023606384610a2211d430380f102aa03742d385c300ea24c4279808d1ac6000460b88b303d64db4199848720a23774825865b100610bc3b7877111160eda0e6c52d1a5101ae035802c808730a4615832b110e13ba020c531177a16c42d58041110e30ac29885f3147e01065de85ab0b6217cc2988463039a069402083bf145a103c5ce80f8808314c423181cd056a0a7c0fb8bbd0af616c4299809d0afe0104021814d0282287403582fb05c638e496d40438b5614c48688375137e1cec1748730808343442988bbd0a6615ec28f8a4308c6073415a829f0b6202742d580ef05f20b9c17e801100860e4c44482c106ea16ac2d88943173a0d8c57e83c50f620102021cbbd0afe15f42988463039a15ec28f82b5053e14cc077896f00220bf417382f90602434452085b1013a16ac25c8a070e7248dc021864d084e10cc12542b58a62290c23181cd177a16c4299809d0b5615fc2bd85f321a2284c1b792e5034a06dc61980f9143a17741f082eb05e201aa0e6d0d10a66290c5de85b10af6147c5188a41013a16ac2f98531186619fc15a84cb0e5637a40e68889148a3e749ba84830202403a522c64d00e6100215ac4dd11820ad2521cc29065e13ba520cbbd0b6216ac2be85f30a621c543ec85dd0bc203e251fc99109b613644de85df1d3122264448a6e946328c41c983e516f62a746658b19197e03746574a3187d60fa464f8ca516ee2a5c64d80dd1625285e04e91ad1eae46dc683906a94270efc4ecc40f07b525de71d8e3d0f7238ba361c5d90bae284c4bb8eb88b1327643d886c2882733a428b8cdc8207017404340fd8b1203f47c08103206103f607e93e4820b04140178a1708263c12252c077175108d60828001082608d478242318a521c5c2528344820b08c40824a1d829a05040164239a6961b7c50e8239048e096c86c4a2d869a0efa50ec23926963c8c1228f1c858328b41608a1d1e410b0616082c51e4928b67a88f2b057a3d9a512cbe50a2e2f9a50ec2cb1e911f9650e87e50586333a50ec7e521460b2483e44a58e2e14a42fb8a1d1d32177c2524a1d81d607dc50c85f7114d28660a0814d010d226623682298d5a08a2319c4cb12fd0d1628185010af64ab214ac91b11320d141a3800b0c660a5250bc235146200ba509cee31dc2178a507c57d1b0508d65188234941b3294651803316ed28166f482e5202d280e8618fa70592420a4fcc7f31a2d27de497838893eb120423e8f5a849309247a7441381fa03dc77b423181f6104a082d26d020a08c24e9c6110711033e38e80ce84a7287c4e9825321e927ae0c4811903d127960228d73267d27863ec838893ab1de41cf49d384b2287a2c4d0a71f4e03d481c45158b12146428a49cf91d23dc20e8c2e705ca07424e6c7ed0fea32624e5c4430bd104a629d812888bf165c523845e8433494410c40898f3a0222209ca3124da03cc7f740698cc201a20d3c1a708264b524dec677042a30a2410d18f20120ab48b546958cb6120434a4337a3de0e22062c33701890a9e153882080330a9c00c49b7854e290233fc2a70cfd1d5e3ab80c48013002406249b3a4e603121b9c373018904fe153813e84470a9c11143ef854e0fba0b8c2a702e113de15384f687e30a9c1f84339867203120a4c14901891d4e153875289970a9c26541dd83ba031231ac635018926be1538df293570a9c4db49a7a66203124cec2a726a9265e9d280c489cb139406245a18b4203122c3c2a70b0d00d601a80c4888f0a9c2234995a42a03124c8c2a72471230615388c08dd31ba406242d785ae0312168c2d101890a6e14d80c4842b0a9c10a46e58dca0312197c32f01891bee15386fa854b0a9c15246ef8dde03124c6c8bb10e91d7e86b875f1bf121d625385dd10e925ee3ca8488842308440624975959e315c6f2480f86c20d7c407475583d242d2314c3fb0eaa18a24b7c40f2421256e2fa87c6929b45f42408f44928f3e7c1628faa916322c47f282ab1fa122c616182b7229917ee2fd82c305563bd2410c4cb149d17ee77b82b71e7903060ad80c08b4b17ec2d282c3058a407c81685511f2d203e522880f1c0202f415690650aa245b22d2c5a5059e22c2407c80f104222c21e8c39509c20d7c1e845fb9c0202f41639075239e)) (q (ReplayFast.packedGroup 6 0x2142bb858113160d941b5835f06de1284139865d058a1c2416782bb1d663b1474b8eb900ae13043c582e318020914717470993160d941b5835f010a0dbc75e866511a60b8c02b436f8ce20dba332c98b06ca3a941af8e911c760dec2c1858507360dac2c085770942261477082730f362f3a162c98b06d617642e487c7010a0d7c1b2865d0b0616146e38dad1b46369c6da8dc111a61ee402b82e30736365c1bd8c870976325c6dc878b0e5e36f2042c98b010a1d7c49d8dad1b820b146cf40858b0615dc4c5836506d623642c0849b09421c2402b804b0a96021413080870cca24ec45f8546927724ec4c48e6c92770b0c1678e7a91b3262c02586710d660852469c2b9056e3702232c03d098211944fe48bf8e3e1a6244cc8710982222e76e87b91d6521c66d687b91b8d044e2ed85d70a96020408980b300591d6605287588d0f1c2402b46659b8e36d46d38d9f1b2e36f46c586650f161a1a384c7091b5a0aac6cf4709856e0ab4736465d8a5e175c2e484d88a5b14b415b87088563197487582c9056120d641a868890df4afc3019397036e176c3a9463d8c7a0adc156919490332d0c57080331689197632e82b70561202e40c82ad058645b212dc25b1015203e40789ac908f20641558fd88b7b3f742de900e9077208412d8fea8c9736c44a2864b0df50ac632e8fd705623eda23dc47b099602ac5eb48379c2e38542f148359b3e0af46c944518a3e16ec16484510f121e348944825857a3ee20e7d16f039e464a3a8cc610ea20adc1588fc0900f0fa454b425b85860aac7eb41c584b60712402c6fb0bfa49821a4c02b0692201412882b10e11201640282b70a5a096c77948058e12096c78f43b596ae2b7c1da8b968a5b14b47fc48039f820b2c80947fda23a406c16491c68fef16545b4825104b63bcc1a482cf1e551f9e8d982bb1ff1120e24189f5237504c609883568fbf19dc3edc77104291f5e0a283748fa742147d482c921891f3e36f87cf05920adc384824521a91f3e2968825113d063e224875f031d1e6e75282451c751e1685e90b3059e3e823b8c04b035d1dbe4ce85e280d716142c0854b00d51d7e33b804b04291d5e3ab8fdd059e45fa3abc2b9056e409a3a2d16523620adc80046078fbe1f742be89b08b2b1654647402b8fee00ac15b86068e13439c7e982c922c11c167df82371f991a5681591e3059244aa303c2b11f7916ee2dd90290f1240022ddc7870ff915962dd85648be73d943c38f6a824f049c3c283e08b8726dc8e0443f887e26b22e0c6c70cee1bea2bcc5f50af217122dec2ab1fe100a615b80288a3b400c8028f891ffa3be428e8ffe8b772da43c685958fb6400c164910a8acb2da4997878d18d914c62988fd30572400a298c53105721e3481345318f1a3f72296cfd305623eca28fd2cf23621e1c8db402b80563f72279c83b136913be164903b01e63c82261c8d1272e0d8c96a44638c82118a243ca490e650bee3e182fb0c59118e32383a888a70ebc423440f88620012201c3bb10dd04e6288813887fb00dc34a4129867a04a2010c1e3004107e60fc87450ca50f8630384c282e31c540b843b78fae25121b7c57513550c669cc8afb0a4d05e63e88da482df234c4c188d3117e23345e284430bd648240798862821b19dc33887308013182402085f71e9a495c3f5810d080605e40aa83b700122ad455e85a702de2b1418c885b253a2a6c2de85c126021e0436a895f08a6110c3e784c286331fac086840302f20edc004816f1e9a17dc92b8ab500822af456284610b4e05543048845109248cc61a87cf11b215043c0895e83b73144754416f9e9a25940208abd0bee495c55a8529272618744af857b0e124a8c49689250f861c3c3a6834512aa030c43888cc80130edc086817902aa100c3f585f724ae076c51780090a524e4c18c861d1a363aa42bd857d0b2a15044218709107230b45fc92a3124a0b4c38786ad18fe0e9462a40098fd617dc92b81db145e010468683b7021a05e40aa84030c123454063850d1dda416c14284a91d5205bc41a85650ade16842cf836f109230b43c8819d12762fe43e98e7d06561bf468d87330ebe1ab400441db821a05e420187eb0082169c03a81db07c234b4063851105b90f8602087eb03b628ec0bc85a7076e04340aa84030bee14a430e857b0e120c64754884310723dec61683a518024a8c642892505a71c3c44c41db82f201d42d383b7021a100c3f585f724ae010428b82d305ba030c0ed815525461e0422a8d4508860f8441a8837244e1aa442d895516a232f21f0c5a71ef630b4218843518120ccc8c843b7821a05e420187eb0fce17dc92b8f4d00822b5c6928d3f0b4e01d428b82d305ba0c646a642fb8f3224620bcc34f0f96100408684030fd617dc92b834f1e9a01045338b2f166e145c0bc831b050a2cf429482312726187492e8b450af6110c8d091cb22f647a415c82f123d61c8428141798fd63d341a78a670bee495c5978041166e261c08685a100b6167c2ee879b162e18b405a8b3d0a524d74488410d8fd6009c1a78ae302f21e0408687eb004e2e8a0bcc7eb0fce009c5d6410d8fd61f9c0138bad076e1fac2fb8f4d004e05e4539831b05f6145c22180b712ea201c08642fb80822e5a0bcc7eb1e9a009c539859f0c5a1d342fb92570082153492e83b70b4e) (q (ReplayFast.packedGroup 6 0x221c26f85db0bb20214171805707c60a3c4c5836b0f8e059405280690d763acc745888b112901a612e836b05c6015c4c7803d098201a474b81110f5e3b120b2c545006a221c0ff4085810a262c2eb85c90a8a00d444384df0bb617640b282d100ae0f8c1b587c703f607fe6da8dad1b4621c41e38cc283f717642ed82d107c6015c2c18585131e0e6c2eb85c90a8a00d444384df0f8e07ec0ff8eb312763a720ffc5830b0a0e6c01e84c100d20abc64341fb8bb2176c16883e30a8a00d4443898f00ae17243e38465113207ec44580310b92176c1688057090211fc03486c30e5e3ada0b2c0851316160c2c2898f0736175c2e48545006a221c26f85db0bb205940ff824106d60dec3e38243059e3acc6ba84c118fa321c240836f0d85090e2a28035110e36d44388c8708863202042c98b0b0616144c7839b0bae17242a28035110e137c2ec827306d61f1c121858704820b1414182cf0f720212121c98f04e6090c1b58545006a221c2ed85d905a2015c1f18465088a110c14980691b4621c41e38cb88527160c2c2839b006a3a5c7438e2f06f62f2c63883af028a2c22034c0a5247e204c40e891b1012252403483c70f723a52121c36b00da04d42c185850736151401a88871b6a3acc7458edd1c6a3a743cd87b906f61a6c0888c81097e17e2120cda7059e3a5a0ffce87059e368a0b2ce2f059e365a01ac1650069029e121889a806b00d40ff89910a8a029c57d41ff806a013c2a2867d03e616042bb81ff04821a4c13a8273023a15242c08583051e015c17382e900d61a641518652851f234c75e82bb1b590a0e6e382cf1dd509062c1803503fe151457d867d03e6175c2a485810b921acc144849309ba24a4524869883ff151401a8afb04c616042bb8261052d059601a854515f6176c1b2935682270d7c4c540bf98f20eb459440a78bae17244d940859b8e368c6de87091b2d00d623a865d13160d941b58085023a19940538035022602fc7399415022213046cf411199ce300c1d78145167102fe23a865d13160d941b5835f010a047433280a7006a044c36a883f03e6176c2a485c9022202fc12b8255047a1b0c4bb868f0ca607ec0b2895711b907ee2128d8882cb0f341828a34817f04440538035010a04744c5836b0cba02fc44c8be6817f044423a865d13160d941b58085023a1994053803502261b5421784291d663abc3308bcd113221c405f80a305fa375a088c4750cba262c1b2836b010a047433280a7006a044c23a8165085e3acc6d684c10221059636a8ce717e2095c12a81651b6a3b646bd849911e9059625d84c11b7236f424c8d6482273a5c7338e9d1d561ee46d384c119ce0446601831d03f5029e042898b06be0dac1b285d90b921ea43e3897f00ae029c74b8e831b4e0f1c05283f3111e246c14740a793160d7c042811d06ca029c2c18585073609c2053c5d9131602141b585c90f8e25fc0f985490dd2012c2c085770d1e090201ac98b06be0d942c18585006a28d41cd80a705ee015a053c5830b0a262c1b2835f006a0e6c1bb8665010a04741b5804b03e60a3408880a71d2e3aac7528e830e7e0f1c1498347113a496c75388670505044673f8e6d1cc20f1c14a938c814f262c1af828d0b0616141b280350736021408e836b009611d40f985810aee029c75e81110942126c089838d02f9044614685830b0a0e6c51a85db0bae152c44e8303016605940ff40a786ee012c0f98545085e044474a8e91014e3a3412b83c4814f0a342c18585073628d42ed85d70a96227474983030d7a02cc0b280a6822310bc1e3829524f500d601a811100ad00d63328085107e04744c5835f06ca012c4bf8ebd1cf63a94748842f006a1a9471d40358a92152c01a42938b0215dc250849b0226018471b8dfe822307cc4c5804b06ca0dac1af8085023a199408885d9051a2f342c085830aee0a4c24d92671a790a4e0f985490d1e18d2053cd6f1ba6095405341ff9d6636b46ba8ec11bae00f4052825503fe206c4c042418942126c089814502f90446088824104e3051404642418bb2176c14683e30a8a3a5c7338eab1d423a0c71583c704822f6c5f0874f17bd04461468bcd113a044414685db0b920c3c0a28271036904463ac81111cda36b47178d7505263b023accda71cce38ac6b88ea70527029411f829282231d640888da28eb317642ed828d07c60f1c3c5842f1c4a1d623c5cbd518c638941bd82551ad104467308d6f1c523a4c07f842f02211d665e38c63075e05145824665810a20fc08e898b06be0dac1b2865d08ea07cc2ed85d90b0616142e482d105ae015c1f187c70cca1d641cd84651d7a3a947488dc11c760f1c1bd8c65178e23d412184991b0d1d6634782ef11b911962328eb30eb236b2232c5830b0a0e6c3c588bf0f7224ec2328da311b2365a49dce8b1c6a23661e3837b18d522fe76e84651b8d1e2e6d384651d3919964c5836b0bb2172404282d70f8e176c1af82d107c6015c08e83650cba11d445f878b0cc922fe2c085770942262c04285db05a2012c0f985d70a96018401682ed01651e2e162879b08ca371c6d18da71b7a21c41e3878b19951e6e2c1858507363b7474e8e8b1c6a3b643dc870986f61e2c64b42c59d663b1474b8eb91b5a38bc260878b048a3002042c98b06be0dac1b285810aee02141b784a10892) (ReplayFast.packedGroup 6 0xba417382e3236a413489b80590e023c5435c91b10e5646ca0cac0410009052e7e390131b36404200cc3a1040e006416f4021855245e200cc32f06660854025801107de26440f9814b0032081c0618335011a00840bd8b6304363664199832f066a030c1038019029626441f78215009607cc008808d004205ec95f81950e4a09c695489e0843702343978e49032b00140468dcd081e1d5c4a58195059e0adc4a641958a6233945558d0319fa33dc36b89ca8297052c19987db065d052e1038649065d04be3fe812f059e0b2c7db412f8dfe443a00cc019040e0cbc199808d025e26441b58304825f0104061833506660e2416f812f0e2a0b943ee412f8b9a1d0c3b3814b0b5e086c4e29369068e0d5c097819480330104061832f0666111c138874900320d1e3d1838884e3081c197833304e2111c16f899106be0c1630088fe84e30104061838905ca0ba42ba832f06661f843b9877705420062103c333011a030c13886730cea19dc10387d684e309c436387210622030c19782d1810a1bea153ca2514f909c6199808d0e5a0cbc0a282710c024c540db8a3f0e3109c6199808d069e1cb4390872b01860cd419789b704e2264433b8dcd0b8600649de838884e300ac6f4878d081e232c36c851919f9030e1978333018607cc0fb88db04e20c9a100d301054d030e061830504020cbc19982d105ca069426142d1864e1d7c9cb4201860a1c6c16880c304010c7619382e523563fec164910484031cb419783330c060c743af832705ca23041538201004602bc3c185790bc620dc00282c924090c9e2968cb4863b180c0db85d50352067c4378b6b22c50c1631680c306a6165419742d181860cbc19983050de217fc1688326860b0c140618347004e4a4c3098335065e0ccc1b7872b0e5a1bac3708377135e027499d831d240e0a9425b82e505ce2f0c2c2886c86ef0ddc24f8991063a0b9417393b30afe4a7a1bbc0010a2a224a1b7c32f066a180c2ca8a7f06590d560508000868f0c1406188f3066a0ccc1a382a908420d545df875486ab02744448f58868f0cd498087210e5a38740f4834304620d141788088860b030c19a832f060a180c0bd88f7068e0d54301929486ab0aa421084e3112602dc7fd43478c0623dc0bd80c3065e1bc435f82a9084246ac8dc82cf1ff50c9e2ca899109b50c76296800485af004c10a42d18e5a0a542ca87c50c5a19ec10a879d00262672061c333011a0b440618bef060a0ccc5f6833311e64f42061c333065e0cd4168808d14f20c5416b83ab155633dc479860302f634145c4840b060a33f42f28597254219a495186a10e2e118c6728925016e146420884ab08da030c473898d0a090b5e19982d1011a31dc4798c7b05ae0c162d981e3251d0b5e3f48c7485a30ccc47982d107460ec464c8009081d0b4616883a7183200243e042d1979e1fac5e942c5913e3ef2000c09d1112000215dd3eb0a3624ca0e3c1c717d90ae684a8326855f0444557423981ee40ba0bdd23105e205ea0b8c72f066a0ccc961871505be0b9417382e302e236c43ee835509e62f5c05782af0a6e181c9f486e70aca08e45ae8c09018e2a12157c5cd0d5606d495f81e9030a060c11c42978bce340214ac295052e0aec1679160852f3f4c15c87e6852b459c80182b723650a4e1a78a30851f0dac95f428d844205540ab8a6c850720d434482c305923842139d18d086646d2137ccaf15da2a7203ec3e70f260fec0ce822110b6210444683d3108a48cc42188390fe205542f893ab0082495c5628abd156a17bc2548453186a12245428dab066601f4735424394ea09063f88a728443298c137811114d624fc47941118f96044427141ff8bde271a0d8c5990a8217bc92483e1119a267a088c00902220d3c53141118f9619342fa86090012009c0208bbf129e2aac5388aa315421dac2d481550f024a8c4af8463124a044409a81ff0a522a940d8874d254907fe304876b0b52009c5388155022204d40208aa30bd615045df8aa10f9607ec55283430952124454b82b30f9a12220fdc5f502274bec9ae41118a822efc55080411546253c2fa8e59119a235492488d70cbe2a94294892d26ba05d43e284a708f21b540e940a58ec6244a035c6cd0e6501a603489510fea259a034c96712a201a43f8896c80d3258449e806906f225ca034c7eb12a1015e01a8545110e015c03485450bae172426f80ad00d617642c187270fb221942ec85450b921f1448e80091ab61fc46ac406b91ea36d46e084bb1b71015e2c18585131e0b5c4c5875f04ba0d7c1cd804b089207cc2ec8111014a015c03582f105ea044a0b2c919071101a64c580690e4207cc034844900960b5c3af825d014a01ac178858300d20b5c3af825d0b0a07cc0258111014a015c4c7835f07361764089c7e10226176c2a5858512420aa2089c5810b0616142bb83d71d5d01ae2ed85d700d5029612e82750b02160c05241118b060b5c1af875f04ba09d42ed85d90b020f8c052c5470e421a62034c11300d101ae059806a810b01041c4406980d23a442e485db1d7a021402b81b705c638ec4c78ea505a20dac141837b05d20b9c7748de10d0a01641108857249a4d4c17283c31d9d021675e8e91131e3a942a28035110e3b6c2eb85c909be176c2ec828d078e0f8c218889680d3175c2e48545006a))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc02b84f301f604bc32880590302071c08886511f5e165400280f7049a0aec3828649092e1ed40c184db25f2339a097c32f066a07d402b80fb1f5e0b8c199872f018608ec1bf40fb85ca0cbc09781f505c60ba40b2833301f6194439780c304a205e41bf4251852e192207dc32f000a0b9c27982e502ca0cd407d811182222abc5db86d881f703ec07b82459e020b2c779423b96d2165436f824504a2438416782c483eb067c0fa82e705be0cbc0cf81f505e20b9c00282b101da0bb40bd8165066a1cac390872d00561d446f481c70f9e1f4411b92c306dd08de19983be82cb0cbc11b8165033e07d65eb92c700750596197823b046e1cb4390833500b205940f480051406171c17286c709ee0c7c9428559069a00ea0b2c1f504761c840a292bf04de1f7401d816107760d441ce816484df0cbc1728005081e0c9c1dd8021007610541e141f5865e08ec11b8721066a18fc0fa81f700520c4c20786f3109a0c9a02cc5010b96177c02c87c8846f0b9c002823705e20ac211dc32f07360b7a11bc4270009082e7da90091f8e4034809872d0e5e1f445b4823b17e508261978209025e1f44401869484130cbc39690250fa228120b8caaf19d2104c286852319e5030e3968171065d00ee06180270075081e1df808d01e5052e023809d012a14dc2d8820a805f02741c68355005e0f941f5826e8077008401d838880b34e1c0db405783d21922021c1e90b8d00ee18e82d1065e00ec16f8207064d00ee18e82d100ae010402180210032195419a832f06660ba417382e3046200ec3958673040e114402c8209046e052c88382c91ffd08de6a683eb19dd082655583eb15ad052e020850d12ba0024672405985c646bc104805880771654328812f09e600ec1be82cd1f8e3ed411b814a859b03dc16684bf157644621bec6952286445c2748237132500ee211837d059e03dc01d869486fb108c1be82cb0d2a1c14274899286fb3eb47e0837d17d50c76199832f003219dc1688057021a0ba41d842d180ae0ccc04c41818d5e1cc204cd421077d015e19986f70a6e1cbc39680190c7618dc19a832f06661df418e860d052a0b9c17185951322015c0798047013202742d9805e80870cbc19983f705ca010c0c082d107630a5418ec34f01190b461fb804305a2060600c832f0cee081c18e40438666010c1df40c380420e22021c18100434a8c00cc029004200646bf80c28033008419781f300321c9c02183b1277a24d41e2834f000a15cc1e9ca0d07d22e2c681803319fd0f161a7800507870f941f58573198e2dec0198cca8763060402143a78e22325a010c0190052010c1978171004206061a78388804300a4197801902e20b7c172812f008605ec15480c30c5a0d74381401980860d3c00c82e503ee1c34014802116ca0e241b480c2804300a400c82e503ee1c3497c8388803300a4197833305be26441f782150032012c14a83670c5a00841c483330e2a1cc493f857d0b1a12749544021865e00a416f8019052a0d640f9804310aa16cc30e85cb0b9a0ad40108715030100862108020874717749ae8884871b0c7c15d880715590c7e1f283eb153a32fc2898cc685a30e249808420831f22140c0c82b014323a43ec40298666063c39687210e56010c19a832f05a200a43788a79000a060418f8de9030e1fe47478db123f2005c2be858d05e2310c281849b01420f944f8418789c6224c19485b50706061c31543838a1a14641268d470fd6352a194c4e30a32145c28a8d1f0fd6348a18fc75f070507f61948cd6830300143788721066a0cbc199831106fe138c44981fd042a0d9c1ac80131bca060431941fd865e02dc17182e705ca1cb4395833503fa1adc1c68515092a09320fec2e303123e643e9823b1f35060696a82e5151900a6168818f008605142b98faf257e063400280290e5a1c843958335065e0e2436c93bd06221f643ee8de90b1a1ddc3a382f10946140c1d182bb1252022e1f283eb13f500a639587210e5a0ccc0c782d1008605142b98faf000a06040c6831f066a0cbc0f9899100ae085410d849f00221bec0fe86c70d8a0e2435586d9277a192c1db82f1074600bc014808b20410e8e15d893707ca145c2888cb285a30d3c021418f80860d3c02180c3040e1cb4395832f0666001416886fb0d8e0c9c3a2899107de063c1d3849f090605ec6e6894b0b860fac1d88d2485a3081c061832f06661cb43908601147e0c9c188838880870ccc04683bf01860404396872100860cd4197833307460f0c18886c705a10f0e193874513220fbc24f83a7090622241f58bfb166201cc55b43b18b760adc50543a79df20adc79f43a3800a010444886fb0b861b1c193899107de1d7c24f8a168203010c1978333052a0b9c171859513220fbc079c0f3020244dc8d88e071eae21648d640f3a00644ec82791c31ebe46f407983fc82030b3c77c8fc52002425c7fe4043866a0cbc199872b0e4a1cbc14a81f705ca0b9c386859513220fbc28e8101059e010c3264101a37e3d7c080864c87370b940028427025d0e362138efd2032091c7e4437787de3bea1b7cd0110622aba1a9c2e505ce4eca1a3c0bd14c90d064a084bd1ed63c2c2a880ac860b00bc8e590711a0e476a10dc9910c0206dc51f872d0c1d071e19a833317da29f4289851b038e2fa41a08be480b3) (ReplayFast.packedGroup 6 0x66199832f066a00044c880190e561c843968677089200a424f8021005600ec37d86c70d8a02b4017938f09fa0bb403d40ad8032000433b8029065e00ac01d86fb0d8e276401091fd022500be4ec802f119e059203dc0190056000433b832f00761bec362813f06661f7c10a801113221cb43958449093e00a43af83350af611cc4cd938f05e203b408681e880770064000867700520cbc199875f0e421cac0f986e1254a24941b383610ef608b42c78698805700640008333065e1d7c10d402186660cbc00080190e5a1cac224867700521d7c19a8021032a001401585b3133500ae3a68991093e00144ee830500560d048e68f610f0e0302015c991068e0dda010c32f0666000400c8677042a004c00889910e5a1cac01481f307be1d7c3908335043600144ee88cf0bee06dc30e85df0af6008427e802b01de1b8490e90590c9a405407b91da8033006403d82e505d2051495f80ad0fba00ea056c0010032051495f834f219e376200cc07b05c600040798019015a02f4061c5f7262902f61b28ecc8033000419a807b01e60ccc19780c305c60b9c4c880190ce2081a056c07b00020ccc19782e305ca02b41ca836706ca283c07992c3066a08c40618b2d0bee4afc4ad80bd01f6002492b83931112162207dc5f70c3a495c39780570be603ea056c0f3258601ec0008333065e0cd406182e305ca0d841af835909c22cb42fb92bf036e256c0d182a50c72040405e80ad0012187492b872f00ae4b3c07dc5891ac502f603d80f304620cbc19a905f146102b603d832f00020cd407980410bee06dc0d182a50c724afc4ad8333132227741728101055e02f405689a319f102f605e8deb016e32ec1da40f380f60b8c1728001066a03cc07d81e921120e541af81ae825f18e415240f3866a0cbc19980f303d20efc046878481e7000400c86710c7200ec03d82e305ce0ba4199832f13220cd411b8417011a0a9499d80f281f705a41a9407b866a0cbc03d871505ea0bcc01d80fb029604bc0e086da825f052c07d807b0e2a00ec39287170e4e0bcc199832f000226440f983350da20f6c09984db005e127c023812f03d20ae20a5c07b0e2a00ec39382f305de0004086c5f70c3a13841ac8a0e81f70d3c03d871500760bcc177832f000200141ed83bb07a21b440bd817907a5030e4c88587029501ee199832f01860cd407d92c3000a17dc1a79257013a195c039c8890012015e03d8057157201cc59940fb81f6000400c86710cf6030c199832f13220cd4086834f24ae052c1df808d0a3e03047ab410d8186001207dc0c30bee0012061c001065e043436880fb018605e42e680010da20cd40c3818103d24a441c4418180020cbc19987db0ce219ec36880fb0301061e00086d101f6044a0c0c181030b329c65187ef194906061f48d031472425469783c706b242c2061c0010da203ec0868113018505e61f5817387ca05c64d08cc682270cbc0a2817b035e0f0c1e940c3821a0cd4089832d066a000400c8213065e0ccc1b28141018602340f48a3c8227043400081f3066a0cbc099832d029a04bc0f48f2c821b0d3c82f8001066a0cbc19980270bee05cc0b880fb0e62043410a86b51462012c08941738f8a0a3c31641718a520cd4013832f01f60a4a0b2c9d9146103ee4ec80fb0075030e199832f000205140f980c3025f067c20c40fb882a488a061c08d077e0a5204cc2671d120aca03cc79d13390166449838309c5015e03d8af900f20882015c9250df500862be857b1ef9000601085f700560b9400092890afa030c30e400180420d3c010802b04620cd4013832f0666000411082af00122a2453b834b0c9a2a7c980872d06850006010802b04620b9c17285f7066a009c020832f066600040048923016e015c28b850d24ae346202bc09924ae279c04e8af91df6109c77e4001804200ac11882e305ce0b9417485f7066a009c020832f0666015c92b8001013a222439684f300b202dc122820a813313cc3968f8c80af008401582310bee0cd4020833324ae015a02cccdf018e2e0202bc507013a0a9c02184a50a22337a021ccd10a1a334a015c0210bee0cd40138041065e0ccc16f872b0e421cb41a79257005637a404e804300b24b0c02b8171054e05cc1a4869f14262c745bf86cb1935015e197833300420b7c396834f00b24b0c02183350bee495c04e8de90e56009c0208009124606ac02b851706922ccc5c98a1300e63b446584059877e02341934057980a145c5fe404380420cbc1a78335066617dc92b809d05be1cb46f4872b00560104110804300ae0c9c1a483b31509015e004834f066a0884013832f0666026450992c3153e2a241a58a7680870a9c0b9869f1541008619a832f02ca07d402b85c700422aa4538803315550086197833502ca07d402b82df0e5a37a42e38043038e1cac0158721004204bc17582f10f9e01647d78185031a0aec25192bf0b1a2782010c72d0e560cd401086f1258629e40c3405783ea059419a832f05d20b9417382e300ae1cac396805902f207a40028a030fa603ec15d847503023e047cd8c531f310606164823882f30cd417482e703ea015c39680590d8e0b940fb8165065e03ec09786eb121e1bc427b8893052e093405b8208825f0e243ee8111828a4afa07dc3350221015e17182e705ca0ba40fa8165066a)) (q (ReplayFast.packedGroup 6 0x245608a7712e2055405c8529272624b44af8ad9109e17ac1d9874d089e04d40fd89108173009c0048a7702aa17dc92b8ab90b4e010456086d515921e044af8ad90147142425484610a8217ac22181268127009c9d5801f8e2a1fe400c801e80ab2b144ac8aa500122b243fc81cc807b1ae410e403180561cdc39989070a7d002e2fb9257266e0d3c01393ab0082000c00583930f561ecc018803d15562c9c5c48cef19b205744068568807b4eac013834f0bee495c0058003266e0e4c020803100321ebc01e8a71154a2a84284846100aa210c46284770dfa1b3c9428a9280ab0104246895500aa257a01ed3ab004e0d3c2fb92570016000c99b8393008200c400c87af007a2b745908b1d23f6230c3548955164601562d5805382a2092a01ed3ab004e0d3c2fb92570016000c99b83930f5e00f45c1818d25864a1434d8c730126164a01ec003004e4cdc9d5834f0bee495c0058393008200c436b87af0f661eac286803d16fe01d42d4818d25861a6c5b6928112561e3a01ec0412756009c1a785f724ae00c406e8569033a059c64d403199be2a8c6728b8119a2037458f400b8032002c3f887150e660d3c3679285006218ec35886710cda00de1df924a80634a143678733005622b42fb9257266e0d3c02080310fb215f447487732552188401f800104f2295c3088957054606ac0b581ad06e100c64788885013a0efc9d7868f1eae460c89b823f0381002e38a85f724ae4cdc1a78027275601043e580030d9e063400c802b0e6e00c4005803d0f5e014c21a8055006e15f430d85ab0fb2276c47881de80ab1ac433683bf236d00de2fb9257069e0104001803f23ce244c8db8455077e09b413c828123a608cc8a3911b0b12198401b8204807f4cdc01f4053a66e428c30d919b0cda00fe01c87431af100f656b8d4d018e2eb201cc97d04961d9a018c715004e1b3c94283f9003200c421a877f231d00c636785f724ae0d3c0188039013a0efc7ab4039803200ac0c686b1128a0bf416d827904f63d5a018c019005606342fb9257069e1f2c060815b0d62251418182fd05b609e4139916118b644da005d05720921ae421a904d077e09b411982812082316478340038006478c38a820100160014018834f044200240138a7702aa17dc00191e315b2245c1d9862d26021f1404c8a9f0f32471c314831505fe07ba018c00b04020abc001871523c5002e00c91970016415407a90108017000c8f1801909f1000e00c8acb00063d9c00c919712f200648cb80390402002c8d98b6700063d9c00c91970072000437e80310e66098c26a91428063002c8d98019086a465a005c0031ece00648cb8039000200f413c825f23ba450c1fe93c3239e215c42e8815105a20440f6901109720d940188055017641d423a800b08ba221a01ed0c70032465c01c80010dfa080475e8ebf14fa001430d81e3085a471c39985370ce20e3a001c01914ae00648cb8039000200f4808803f22861a1402980b920aa29ec07a80a310ae205400140b9840201740de403f800240440238019232e00e410082611eee240423a849323ba473c32d803f11be21cc19182f920a9014e01e90110032465c0298857102a02e482a80f50146000a05cc019007a014c934886b232e46cc01c82fd238e10a41904053a32e1a148d980391066370c8e382fd20a900f600c80010b0e4b22001c0010172000c01e84b926ca473a01cc019232e00040f9820114ae014c7b380392366095c11e91dd2286161c0be83cd0d1e0bdc0b08351042100e600080531ece011c0eb9055232e404407a8233040203341b2835920ea46a409581f1007203d403480a3245e205c41787ff027601440b68094837b087c86340cd86ce08cc1008365132216940de895e80a7075c82a9197202203d452b823300021bf4100805304aa096411f8031236647748a186710d1e0bdc9f08365019a085418b83f100223b1c97a82ae819b41d40eb90552022028c00081f30dfa0a644ab865306b2471c1008069235207c409587fb103e03340dd8099145221fa0ebc2071ece00648cb81d714ad081e11980010402011c910834f0009080686381e5000907de4e782a483db01b48ee8233042e1a0c1fe81ed0512473c42f88fb11be11d41b386a30cb247920facf4d0009075e11f87a482d305a48f241cb80ba043c49c40bd86d626b4363867303721bec020828305c218040a983890e8602f20dcc6f106d626b43d387bd05061eec3a9829f0d8e0b8443681b90396075c9e0846d1221075e4d6823109ee4a540f441cb86c6069a0e3c70d0cee19c40c6418f80561ccc16d8671031d070614e8af68003000429341ab8c2223042f182230261044e1298112831b00648f7406b80d6295a0c3c5f504010606396889082f727a41f48a1a82d723043b74169a3360b1c80a4165973a23020b1d157056e3fba0a5c63d0b7904f6112813c827f04fc86390ab05863eaa09fc13f059e251a09fd0a3058e3e8a09ece1f051104ce410825b107504561268ce28053078401441139eba38cc791410d96c22d4a080c1d9033e058c54081b481f70e6459240f792a61fd45d540f38afa19bc47440ed822a072a05ec6730c2204f43a940ad82d6275203dc019090d00ee0b5839e805f0cec441402b83e607dc16d40299556075c0f18a7100662aa2010c80b108d) (q (ReplayFast.packedGroup 6 0x5f400f8057133200e44798b908073007c0958042803f010c09b8f4d00ae4eac093804100aa010c00780c7003e27b46558cad069e12a42868b150fe205540b08cae803f003c02b93ab024e0104021801f007215b43f88d0c8073010c02b93ab024e031c9658845104e48cc4218881033a0fec0208d0f1a4a0d3c142850d09e24e8459884370dfa15c42b7861717f604d495f832b00860fec0ce80571a4a0d3c5988617026a0ecc5198041269e1f6464080710afa1ddc1c28635067e1ccc1b986b10071007e02b93ab0376007c577405780aa04240218a37196204ec09885f7069e01045998d1101124f140ce8d270fe23b446948f4d0126157c95180571a3a118c49285eb02b6049c294892d05a6168464183e50a41056e14285690f221682044c13b02ce04c202ac043026e0424942834f166606940ad80431a4e0ecc3f88d290f3a213c0b682310a521c5c546808900aa0d141ae82f10ac105b60208109250a34440ad81671e9a2ae405b804306361fc46949301024e0d0c142872d084e3fa20b3c10902d9056e0bf815b021206040b38d2883031fc4021417f8212059c693417d804e04da0b6c0271725056e02181d5026d04ee0218615026d04260218009026e010e084804303f9042666c8043026228043f788f319b5010e0208cd10276049c1a78b1d004e2dfc7a68aa102b6336c02187910f3a326c0ce85690bd6157c66a4043804e2dfc1a78b1d0082334409d81271e9a2a840218a0102aa12a4063815b19b6058466e838b1172208c2fb87c5109e168436a80b7098e04242648441062a17ac0dc84fb19a9058699b879711de0fd20adc13b024e009c5bf8f4d1542031c0208043069e2c746688cd90952055450085ef0fc633740ad83f50ee61ddc0b083ed0ad222e43d68f930c6a002a0b0c34f163a33640208cd1004e2dfc3f18cdd02aa04ec09384a91e9a2a8406380430bde056c1fa877918de0eb43b485830bee18340cc819d0bc6326c38580b107c60fdc19f820282b704ec093804119a2009c5bf834f163a1e443d183250ad104ee9d58cdd027605fc66d413ba75633741a78b1d004e2dfc09d8c9b033a1e5441e840910824eac66e804119a20d3c58e802716fe055430585f70a524e4c66c861d19aa1dac2bd81971cf904ee0d2879d11a21c5c294834510d20d8c061413782621fd43f687f3000a04dc6938d25134e0f946564137a50a04c43fa87ed1a4d04c666b89370262348c51588f28263335c3f58d1e82571fc45c7412799a6049c68b87f11a29049e68a81271a26334c51387eb06f23462093ccd313f2334c0938a2711e5049e3f68d188243055c0cd411584d60efa086c7a30f3a0e22080c1a5026103d64db8673100a470206ac471045e1a62068c53503d23812066c1150a3216e2035c6e500d502ee07a80bb1e9a03345b989b916d9033606680bb01ea03440198c770fe60e9a068cf4d18ea03d464987f11921033637a80f51e9a03447a680bb265a03d406680d50202324c3fa8c968203043408085ed075e055485981af026a1ec4227410d96ea3232080c7f3161903564dc8b72805f079401740bb81ea02ec31f864f11b6054c2ba40bb804e001401380f50176034663c8c750fde31da05dc0bb0ac603d406887f50fe6325a068c1d901aa4cb401380f519260fac4f28a1d01a2265205dc1d9019a02ec090811f02020cec2ab872d0fed040605d81d9023e1dc40e881008177158c06a80ba81eb03d40868f4d18e9043607a812723f20432093c0f5021a049c0f29262824f001430c8c66821b3d3464a87eb192103d607a810d18c647e4256410d81ea1fd43f68c9923f231a207ac10d01ea1fb4256410d8c2a180c0029133134e3a3c1f289df11dd03d64e68c7a819b03345e88bc913522f3c3f588f317a503365e487f1179d032e1a78041167103260aa8f7a8183238c20791848177034450e40b983724e5a051c01910f50266316896325f101f67fb82c72301015646881a518bd014e16c8bd9021900fe0138d30801f024c326803f0daa024c2fb9257069e088401380412756014c007895f0b3a4b0c9428715051a015403e8abf156e028c56b407d92be17dc92b802700821fc45398abd156a04dc54d40718f3e313a034d1c10e861d04742400f80a64eac01f80930bee0d3c0c085ab11224ee4170871f0e1a01541fb854d0bee495c1108027008201a4961928500fa2afc55b896b14ea2b5c54a8a9d0b4e11840ed83b3033a112c76880c9019621842a18071001d01f6013824100fa1fc454d4053a75600fc36a80930bee495c1a78221004e01044a78aa3155a2aac5528a71154217bc2d484a902aa028c284895f0b564ee438683f7250a2a5c3338e0d267a210201fc099007e2aac2fb925715420104551834f044216a40138a7102aa4eac5528093155a002c3da80a312be16ac00c8052807f02642fb9257008202e42d58019031a1c542ad803f122502e604980410aaa024c01382430132002c9d58093069e088405c8ad7158e0ecc1a7822112be17dc92b80930082026400580b9156e2b5c21993b102aa167427f848509222a1c03880a30032063418c918704f2198c87c40b987d60f9c3f881671535026632680938bee0d3c1108027012644cc98082af0132002453b8a9f033a2b644ff92f881270d3c110802700821b843758093055e) (ReplayFast.packedGroup 6 0x23ec030848101fe402a032c00f0c5e1c7c02988bd05c20be4055872900f21fe400285370bea04b40284063800e21b2029c8bd0c5e3d246ba8d771df6014c15f82ad00063c947a086c701560a940ca88530b8101867a4808b2329014e7a482c71df50116799913101fe3f1a01dd05f00a100de01b8c45198900de3f58878805f00dc017805d035e01141708145143a034c04a402f805e06bc01b8045011e00ec170806700a6049429d814513ca0cc403180610dca1ca438f86ef00c90186170852706d60d7c41f80610e4609c2030c9f70e65014e0078067005e014c0d78037008a00ec1708145013a0254235806101fa126403583890d5641fc1b5835f107e24bc2db4067835e1f943af813e80a706bc1b287e5006e06bc022814106ca26b408182e100a6018c03085270d8e00ec01786ef00ce049407e800e80cf1ca438f80658b6e0e22029c037035e01140a08365135a040c7d78095013614ec09240318dde00c201bc11f00a600dc03286a70ab10196086803780a600dc0d7806506ca0232032c57300a600dc04782e1035e029c0a08365029a0da429389ad0fca021c05582f90602019406b800f061a019c05780ad077d02be1548c250ef618d2053c6a700a5019e3f0839f0551014e02980a7074206bc0a68067006e0bf452b89bd1359029e0d7814d028200dc17086f9014e06bc1d0814d0282019c01b808f005e0b8417e8a571912220c0078005085e03344f980af0a7d043601b82fd0219047e0d7814d028200dc1708680814f0e8403380371e223e7c17e830306123224848908b014e42b2086c1af135a0d7c08640af835e05440a68c2927ae02bc1af836b007600bc170811f0e9618d49ef92670711047e2be858d2589043615a9312815f019c01b808d85fa26b2033c053006e00ec01782e1035e019c4d6835f011a0e540578307143a3ac42e692f50711019e0d78037007600bc1708a1900ce02bc1af852708761f94377870d168d014e02982e105aa003c01b81af01a62872029c2d500a6003a057c03700ce0e54029800f05aa02362b9808c80a700dc00e801105c2037a01dc4ed015e049a01bc11f006d00be48f802f0bee0d3c17081af008a229402e803b069e09fc29e809c8077049430f85b1013900be48f81a305c206bc0178a1c806f0e44007402f923e02bc0d285e1021a26b429381a1069e009c1708011005e003c1c882f906020bf4186803b0c7619cc335890d00a64bd401b403b85c2247c05781a1002200bc007810d135a06942fb839105fa0c34180802705f2068c0d786210a4a15f4154813106b600ea086c10d123e0b843b888a5069e017431385b1013a14f4092410d835e1dc448f80af06ca0b84452835f034200bc00782d50722019c1a785f70c4248ec04640af834a068c0d7867f0ee21d7c10a812f14ad022e2409190801f003c057808b021902be00780ae826f04741df40af800a04dc086813b0c3202ba09dc10d26c204da057c0af152e003c3fa8a98826f003c27141319d6a08aa086c00f0db103e60a381ae81cb35f400f40af801e138c05789a70db102be36c800515560f9454d808ba3f2138a042c8910b66060c0c485c51c35020e14083be80e7417c00f4051869e01ca01ac035003210e201ac051006a08c439589ac80a314a401a871d068a039407581f30bee18742bd84fd0bbe00f650e81b6806b0064958400180021bc401a80848003006401a80010bc201042e785270a5e19f4027845b072e0e2201ac01905c200f44c8852705c200f44c880010cea1b8c01a89ac807b022c371852701161c1c37180010bc2177c36980f9015e1cd411988a90f9601040278887278e06840cf88a500a208942378083146207a400190c9007a423a041c15f010503e604586470c8218e4150408b81161bb433e8526811700042f088e91d0900d6057871503ed0006000808b01f200d4003844c81f3000404586f1008204dc390813a81170004378804101f200141c487a3011605ea07cc00109a619d40ad80f902621c84086833d0de2133c371804102c21e7c3d1888506220edc474812b000a0e3495f815308d208a434c82652495058600086f1010904c6378804105c204c207cc72b01f1056e000867509a604340ad88870d6607cc3788041026207cc35986f1008209744d7872102c222141c44161951e24120adc151257d04c639c816107110006000815b0a5e221c020810d09a200d400384cd0bc6059c0f9867d02621c9c13a825d02da0e24345940a82db00040ad84d1006a001c26684e70bc5059e3b1862c826304c439981610f020e220b0c7d50e19056e086815b067a295c48480010cfa07cc02086970e6e0e2417f870c82b72424000867d03e60434020869702b609d430081b70e620d7c1b589f682b7295c39d873706021b6413d8104821b264408684d3000104364c8810d003204da09dc9d3089a22b41c441378f4e149c141844c821b00644c8813701f326b417089090de217642e985cd24c21774020810d071205ac3cf85bf02a2241c07c413792121bc40208269255504c647886ad11d60e2201ac545006a221a095c43f1bd1049e2cf8ace821318b4899874d0d822dba049c5dd10ea1f1405b859e8113244417d4057a6c6122a02ac509095215042cc8443184607fa021c87d070e0e042b583ca80732ba4145401f8086)))) (q (q (ReplayFast.packedGroup 6 0xcc308800500d601bc03286e300da026c1e987db0ee204f445280f51a5d01b60bc800480d70e2438a873900721c3401880710ca623a406a8e850bba178404792bf028a287407680d101661bec14d4043871200e494292c300e200cc925876700d217f41b68101036d00e61c49285258601c40198039249619cc3368336807319c433b833680630e2438a88ad250a00cc308819f01b6107c04f929103ce2f5c4eb87730eee17342ee87a101c2039c49a80f3006205ac0e38a1d06ea063a014c0330712001401480190072109c20f80c0807300140458039003200a41c48a110e2a036c04f929103ce24d43b985dd0f4200c62728030807301dc03540298032022c0218ca3010a01f463a8405071201c40ce8cff000a1ed41f48cfd006601fc04080290072003c03686ab037e025407c81451412064c1ab406d9d6a01c408e924b00d206cc2fe837503ba0632034c07102a225f4034818c8073284404181af19da00bc09486f5026a12a401c40298116010c651808500fa31d42028cff000a1ec41f48cfd0f7e210c47088391102021c01480950f1e19e4145869b00da091c10b83390d55021e045804319fe001407881e9028a0e240388ca307d2284495f82c10eee3a1203fc04300fa31d40458cff000a1ed465183e9010a33f450880330712265c6148ced0a4e295c005883f023a003c38686ab018e0eac17e904e80870e24961808b015200140468c9301ee056420784271aba1db43df884311020e141e3833f071201c452a807711c600cc00c8715230a4284732914f04e60bf48238043001e07a4063814502923524504830b014d010e52a8d5d0712020c0f08d49169213ac2d4844a8073007c0e481d319e900ce1c49285071200cc01c92c327f60efa01cc005007202a41f2803301220e241958715083e027c94881e713ae1dcc3d0870d083600c201cc03900660e249fd8086807300640218a1b1a0633fc1dc8c79077a025401c8033071201fc106852708f64b9203fc043143600cc49a838880730244007807f07120cac08e85270dca1bbc61480cf0e1a020419c83f7276a085c01c4043806601fc1c480050086284465183e9015a4b0c1df81370656149c4d686e50dde033c38682f7067102b69fd8388808700143db803307121fbc652809b27f602542d18a150c0a0244007807f07420e2400292c3077e04dc63b832b02ae149c97186e50dde30a4067801f0e1a020419c930507ee12ac10b8cef11ca12a40214033815a06140568091074200cc0f48095010a05541c481af026a02bc67f88a111560fdc9668c78815f06bc09a80050f6e1ec422786f50c4633d2019c0ad006602160428b8a806702b41c480050ae605141e98071257e3a143bb80af0066284416040af942a0b02056c389000a023407b80a907ca06740568573028a01c495f8e850eee02bc52d82c0815f00cc52a82c0815b03dc002842701220e840f481af0dea04d44f1886116162d2a054c08d02e102160428b88814f1b24751409d828a064474285cd0bc218c204acb29164a1fbc593409187124b0c1c4801905c201fc04880950712001400c808b00fe036c1e9809d0a4e171c9d684ca813b00141e99088813732941f48d02812b022c002838900320b8403f808d02e6024600c932d026e0efc06285270dca1bbc067870d05ee0a1a045d2850711020e00c871326324a3429587370cd60e8a040c8cb010234ec3f88d3881031fd4620407f81020e2496180db0e2a00641708faf01060efc39c827700fe27ac21f81af143a1f9414d40819f5e0e2438a8389012202041c4801925864a14170811501060efc0c6873904ee10fc36380950a5e022c31d87e5006102560f5853f0cfe30a2040c7132586045404183bf04fa09dc17093050e6626b40f586c7250a19fc03886ef01020b02048c389258607a41c483bf04fa09dc1708527135a11ec3778934811b00143f887f307ce3312045c739091e16da043c38925860efa042c7ef170d020623685b680fb4b0c1c4407787ca0fac663406f8c8e1b9403d406b99fe0fa465140678c660b5c4bf40658c8e1b1c03d40618fc632a2029c0850c49012e08981c5143e09247944045803204fa01dc6f1000214d40a188c6805b2d7c1f38b52802b2874453400b8a6a002c0f985330c02005405484d909b6228c02584af137a1bc419e8365143a00b40678388805b093c09140158002180400a85cf036e013c00581f302820cec06f8122802b0004614400b83e6011c00588f9137a07cc00588f90b9e046c08c802e8017002c30081b5023206dc02381f3028200ec0408091005a228c258801511d900ee30081b702a2050400581b5023207cc6198887122a136c3af897e801718040db81b5021e045c02381f314ae2a2c0a089151379000e00c81f5032a018400788bd0076295c18080ab0a4e000c029862f0e6600146a186710a6e277400582f9003e0144022807700ea01bc13c86ad14a2019c0b4921d054a0f0403240678f5e1e241a78b4a80cb0b84329873d03f201f41bd821924ed018600788bd0076295c0558187000900ee007805300ce22f43178061135a1e9c36380ab09ea0a944368061001e22f44d682f901561b1c15280530df6269400292850075018600780650b820182033ce6d01fe36b2032c00f00ca0186029862f0e52052c0028537003e) (ReplayFast.packedGroup 6 0x329c0228001004e010401a8b77193a327c06e8037001e2244650404580e60002018c001008a00c46538ca50c06001c013803500a22ddc64f80dd00a500c600380010bee009c020803500122df44ae8cc100a200c4029c00f007e1a72028c00b01c901160228000808f17f44934045808a0024322404580c23292003c00700022c4c0048b1b000a2c5c3f88b18808703c40f4400f8a7a003a01fc1e5001d00f62f68054806f110c0d8402f8b3205ba016c02d16a900ae29e803e804318b4001c0030b3d007e23a8454803b16b400f401b926210ac16e4015803e14e4007400b8a6e007a001c0a3000200bc001801d00161b1c152801300360d3c5df80968017002c001802f001e006401b89ad0296011c00a802b0002187444885b10b66007c45a888708fa00840c54015802a00644d68003008e1a1c4b482e1006e1f0c1b58001114e06bc30d805f0dc2006400182e112221a4470f4015807a00644d686770006011c10a82610d0e25a417080370bc223ac00084ed002a186c02e805f0d220c3a01ec003005e00dc00d803d0bc200040db834f177e153a01ec01b003226b4001804705c200dc3e1836b114d00ae0e7816305860aac7ed400b8e5200640018587135a0a0c335802f0de200040298bbf006a07ac05880630cfd001e1a780008007000c00c8a570a4e00ac01b87c50c5a1e6403c867b0752004c10a86ad00f5000e00086f1177e1bac0529399003e010c001802f001e006401b89ad0016001c3e18079015608d43949341090200f42778ef6800f006402189ad000e02f4437404380a2010c0f98037008a24641138019100101460288bbf000101463af800703e600bc00c886f11e60142021c1f30dc21bac017800f003200dc394871d0ff2010c10a875f020a004400980451232241c952836100a20bf403381a702ca4d740774051800617ec0288000808b190c3ad82fa80871b843568088807b000c15e82c31de5002e107800b104a3fb2017c03d00320b84021802f09da1dc40d088f91105010e00c87e4807b0794000403b8082000201cc3e5000500de2fa8000806700240004031818e47ec49881db119210a4414810a805301d40aa815d07ba33aa012c50b172d002e16182c921f1000600580010c06008e02d9301003b234400c80b880030004005800580320b844794001801600cc30192a3000228442318925000a007423693c0803b002c01880331ace1e0443280050076224c2f580011422242c5c38cc91a0233b4254800b0f0221942a0932d12f603ea002c00b006200cc6b38603254600045088463124a190c3c0886519fa166c68087950ed61504007801d19da001400d80130046068c45381b5026a05140f480fb083231d4203846702ae05dc00f8907138601ec44986d50bd602dc36e40058066000400e8ced001600c46b38603254628442318d01054a003c3ca800b000a1e04432854101321b54378889300b217ac05b812b03862bec1e48019101e22c200ec00b0c06007401481a30b220092014c00b0066359c301878110ca15040008d010c121e549518a1108c62494387846d0d42224c2f5801d170e0674014803701d6005201bc00b006200cc6b38603254600045088463054a1e0443285411a0218243ca89250e1e11b435088930bd600745c3819d005233240a68019006e2bec02381b7065a04cc40781a90606100a01bc031003219fa014c00f001621dc2828329094e47b4049401d801600c40198603254600045088463124a11b4387819f01c60a9401e819f0c064a8c231892508da1c3c008801d01d202640db8505096a1cb40dc89ba8003002c01880330f0221949518603007200a43f48463124a000433486a1112600dc00586032546118c492890b10a20a5c06c88fc8003002c01880330c064a8c01c802908c624943f48001001e242c14b925311fa0a9400c864314924802000c00b006200cc30192a3007200a423189250c861e0443280011126174405b801f120e36cc03d4001801600c430180008073002c01880331ace1e0443292a30c06285423189250c8600e46778043001e144c93e88e71176011444980018de200044e840458a26179425480b7098a132422186d5003e241c03d40439a0a1e5450a800b0f022194485803b1712224c0ce845e8073002c01880330c064a8c50a8463124a1e0443286a108da224c9e080378e1e165c2f2800f0a3212ac05b88e71176024c425801f0212110c36a85e8806700c400283e5006d00c6005859f014500a651087e91421002e00c80330712002c2ba806911b5002e01c83890e2a002c01480310d8a1b1c1db89ad0e520192018c70d00e21c5432988e908da3a1451185dd06060edc39485b680530e2400580390e1a01c438a83370052194c474868d0efe288a014c7a10eea12cc6d0400b80620e24942800500d6002c03683d30089002e00583890c8201c4160400b80d60cdc0218039071201c4329890707aa1ab400f808f02221aac0188389258600a401981e9001602ec04092bf020e04d40a889c1103101ae021803907124a1401880710e2a0194394806b0ca6241c06783d50d1e019c2e685e1061e023c95f8145029a05040f481cb120501ae394803107124a1496180290066001437286e300da161c040809b07a602743f780bf256e33c2032c03900620e2438a88ad250a)) (q (ReplayFast.packedGroup 5 0x103200ac0010bee0144009800d0066001c0088027002e00545d68ba51762150423383d8802f00ec01240158fe21e4c01e8ba2801b00042fb8051069e001c0138add0b4e004c03a801108c2144400687610002009c2fb80510022001c1a78add0b4e00345c4801300ea22dc32f867916da4b0c5c687e30f022e2a006c03b1702004c5c285eb088600bc2a9874d00420a42005c443005e3962003c03b000217dc028801108c2004c003800b02ba037409a800f0eca3392005c03b000e004400085f700a20d3c0098b1f001a2cac00a8b29000602d4005401580020d3c003800d16561f8c593400d8026004400085f700a2001c1a78b2702724b0c58340078076004400980c7000217dc028834f002a001c0028019002e003496588452466218c28780ca803300ec230813907fe05649c58b36802f2c443f88b0e800f00ec00980010bee014400880150066031c1a78b3b23f6232442492cb000e100200ac0c70a2201d42d3801a802300042fb8051069e00d400980170022000c002802100164be43a6819d0ace04d400a80331682185c6a74015807604d45908cdf02a200a2008c03b002e00042fb8051069e00d4009801519e22c8466f80750b4e055428b801919de004400e884110861aa44598839115e03240ba8ceb0f1a015a00ec0352586162a008c0110033000401a801519e233cc3f18cee802b000401a8033002a35443f88d4e802b005c00085f700a20d3c01a801300321fc459f80750029006600080170bee01441a78035167a00440098001006a216c42188390242322a00bc001004e00d45c18033174200141e740159da20042009c0530001001e011800680234a14003400f8186001a005d301000d00262fb80150cea134c22c804d003e053c01f92bf262a012400b80130022009c005871f0032155c01586e5117a028400185ab176600243ae8634801300241138338801300641a78009121a012c11683be801300d40038615005a003c00483e71835003e0078bf3016a2fa200ac0190a4e002e000834f007619f40278459002a002c00a867d009e135c01d8afb08b2007430e401580762bec00a8031033e011a018c03b15f6010c37a401580762bec33e804f08b2000400a8890801b0034003400f97ce01045f64007801e00dc00085f7008a001c01887f1000a014c0288035027232fa01bc007006e003c01887f1000a31aa022c001004e0114018800516f5011600787f1000f0004003802716f1001e0078007006e31a41d28001006a32f4039893100a500de9618030801f00c4652800f000210745bb8053000e00d403980dd193d003e6318ca50eda001c0ab8031000a) (q (ReplayFast.packedGroup 2 0xd3c013800315ce2b8c002843c8007003400085f700a2000c4488151007616ac2fb800f0aba4cac00484570071000e0068033000e004400085f700a2009c0098003001604d400781b703320052005c01700ea00640058ba280331fc41d9840d1749000e01d801300ea000c00292f9175e2e6c5d381350766) (ReplayFast.packedGroup 0 0x3401980070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33366 : (runProg 6 (evenMask 217) (s33366,get4 s33366 0) p33366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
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
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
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
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h94 h96 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R Z6996 u70 70),(R u1 Z3 1)⟩,⟨(R Z905 u26 26),(R Z4554 u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1579,(R Z5394 u124 124),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6256 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z174,Z3575,(R (R Z7298 u16 16) u94 94),Z174⟩,⟨Z1035,Z4793,Z1035,Z1035⟩,⟨Z1853,Z5678,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6488,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3810,(R Z7435 u94 94),Z366⟩,⟨(R u87 Z1190 87),Z4964,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R Z5782 u96 96),Z2046,Z2046⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6727 u70 70),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z597,Z4092,(R Z7634 u94 94),Z597⟩,⟨Z1381,(R Z5269 u96 96),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z6007,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3054,(R (R Z6885 u16 16) u70 70),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7022 u70 70),(R u65 Z27 65)⟩,⟨(R Z962 u23 23),(R Z4586 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1621 u96 96),Z5452,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2484 u128 128),Z6344,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z194,Z3618,(R Z7333 u16 16),Z194⟩,⟨(R u87 Z1083 87),(R Z4859 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,(R Z5711 u96 96),Z1887,Z1887⟩,⟨(R Z2650 u56 56),Z6550,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z401 u70 70),Z3847,Z7474,(R Z401 u70 70)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5014 u96 96),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2078 120),Z5809,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2870 120),Z6781,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4236,Z7667,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,Z5297,Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R Z6056 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3145 109),(R (R Z6922 u16 16) u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7086 u94 94),(R u1 Z44 1)⟩,⟨Z996,Z4646,Z996,Z996⟩,⟨Z1731,Z5480,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3680,(R (R Z7363 u16 16) u94 94),(R Z273 u14 14)⟩,⟨Z1108,Z4882,Z1108,Z1108⟩,⟨Z1962,Z5737,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6590 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3976,(R Z7534 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1266,Z5041,Z1266,Z1266⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5836 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R Z6809 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4331 u96 96),Z7757,(R Z748 u16 16)⟩,⟨Z1466,(R Z5324 u124 124),Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R Z6086 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6943 u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7206 u94 94),(R u65 Z117 65)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5508,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6450,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3735,Z7407,(R u87 Z340 87)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4931,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),(R Z5762 u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2762 120),Z6674,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4031,(R Z7588 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1342 90),Z5207,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2205,Z5868,Z2205,Z2205⟩,⟨(R u90 Z2990 90),(R Z6849 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4476 u96 96),(R Z7789 u94 94),(R u78 Z814 78)⟩,⟨(R Z1516 u94 94),Z5371,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),Z6154,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,(R Z6968 u70 70),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R (R Z7001 u70 70) u94 94),(R u1 Z9 1)⟩,⟨(R u90 Z920 90),(R Z4562 u96 96),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1588,(R Z5400 u124 124),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6284 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z179,Z3585,(R Z7307 u16 16),Z179⟩,⟨Z1040,Z4798,Z1040,Z1040⟩,⟨Z1862,Z5686,Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6504,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3816,Z7448,(R Z377 u16 16)⟩,⟨(R u87 Z1194 87),Z4993,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z5790,Z2050,Z2050⟩,⟨(R u120 Z2816 120),Z6742,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z608,(R Z4112 u124 124),Z7647,Z608⟩,⟨Z1387,(R (R Z5274 u96 96) u124 124),Z1387,Z1387⟩,⟨(R u107 Z2236 107),Z6022,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3065 64),(R Z6891 u70 70),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3399,(R Z7029 u70 70),(R u65 Z31 65)⟩,⟨Z971,Z4596,Z971,Z971⟩,⟨Z1630,Z5462,Z1630,Z1630⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,(R Z7338 u16 16),(R u65 Z231 65)⟩,⟨Z1096,(R Z4863 u96 96),Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R Z5716 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u56 56),Z6560,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z405 u70 70),Z3861,Z7481,(R Z405 u70 70)⟩,⟨(R Z1227 u56 56),(R Z5019 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2083 120),Z5816,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2878 120),Z6788,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4266,(R Z7701 u94 94),(R u109 Z663 109)⟩,⟨Z1421,(R Z5304 u124 124),Z1421,Z1421⟩,⟨(R u43 Z2252 43),(R Z6064 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3158,(R (R Z6927 u16 16) u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R Z7109 u94 94),(R u65 Z65 65)⟩,⟨Z1000,Z4668,Z1000,Z1000⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z315,Z3688,(R (R Z7367 u16 16) u94 94),Z315⟩,⟨Z1112,Z4888,Z1112,Z1112⟩,⟨Z1967,Z5746,Z1967,Z1967⟩,⟨(R u113 Z2718 113),Z6604,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3991,Z7552,(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),Z5049,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5845,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6820 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z753,Z4340,(R Z7774 u94 94),Z753⟩,⟨Z1472,(R Z5353 u96 96),Z1472,Z1472⟩,⟨(R u109 Z2314 109),(R Z6096 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6951 u70 70),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z7234,(R u65 Z128 65)⟩,⟨Z1022,Z4749,Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R Z5660 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6456,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z344,Z3760,(R Z7414 u94 94),Z344⟩,⟨(R u87 Z1178 87),Z4937,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,(R Z5767 u96 96),Z2006,Z2006⟩,⟨Z2769,Z6690,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z557 107),(R Z4040 u124 124),Z7595,(R u107 Z557 107)⟩,⟨(R u90 Z1349 90),Z5221,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2216 43),Z5974,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R Z6853 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z828 u96 96),(R Z4514 u96 96),Z7797,(R Z828 u96 96)⟩,⟨Z1528,(R Z5375 u96 96),Z1528,Z1528⟩,⟨(R u45 Z2332 45),Z6188,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3270 64),(R (R Z6973 u70 70) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R (R Z7005 u70 70) u94 94),(R u65 Z19 65)⟩,⟨(R u90 Z927 90),(R Z4570 u96 96),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1611,(R Z5409 u124 124),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6302,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z186,Z3599,(R Z7320 u16 16),Z186⟩,⟨(R Z1064 u23 23),Z4812,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1875,(R Z5699 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2612 113),Z6518,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z3821,(R Z7454 u94 94),Z385⟩,⟨(R u87 Z1199 87),Z5000,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2056,Z5795,Z2056,Z2056⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6767 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z613,Z4196,(R Z7653 u94 94),Z613⟩,⟨Z1397,Z5283,Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R (R Z6040 u16 16) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R Z6904 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R Z7056 u16 16),(R u1 Z36 1)⟩,⟨Z986,(R Z4612 u124 124),Z986,Z986⟩,⟨(R u64 Z1638 64),(R Z5466 u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2496 49),(R Z6368 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R Z7349 u16 16),(R u65 Z239 65)⟩,⟨Z1100,Z4868,Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z5724,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2667 120),(R Z6572 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R Z7503 u94 94),(R u65 Z449 65)⟩,⟨(R u87 Z1233 87),Z5027,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2089 120),Z5823,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6796,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4296,(R Z7736 u94 94),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1431,Z5312,Z1431,Z1431⟩,⟨(R u107 Z2273 107),(R Z6070 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3171 64),(R Z6934 u70 70),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z7139 u94 94),Z88⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨Z1769,(R Z5496 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2520 113),Z6420,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z328,Z3710,(R Z7386 u16 16),Z328⟩,⟨Z1122,(R Z4895 u124 124),Z1122,Z1122⟩,⟨Z1980,(R Z5753 u96 96),Z1980,Z1980⟩,⟨(R u113 Z2726 113),Z6616,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4011 u96 96),(R Z7569 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1284 90),Z5193,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,Z5852,Z2175,Z2175⟩,⟨(R Z2968 u26 26),Z6825,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z774,Z4348,(R Z7779 u94 94),Z774⟩,⟨Z1477,Z5361,Z1477,Z1477⟩,⟨(R u109 Z2319 109),Z6124,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3220 64),(R Z6960 u70 70),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z156,Z3550,(R Z7259 u94 94),Z156⟩,⟨Z1026,(R Z4774 u96 96),Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R Z5664 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6464,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3767,Z7419,Z353⟩,⟨(R u87 Z1182 87),Z4944,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,(R Z5772 u96 96),Z2020,Z2020⟩,⟨(R u120 Z2774 120),(R (R Z6715 u16 16) u70 70),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z579,Z4046,(R Z7600 u94 94),Z579⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5255 u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2223 43),Z5990,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z6863,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4522,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5380 u96 96),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3277 64),(R Z6977 u70 70),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R Z7011 u70 70),(R u65 Z23 65)⟩,⟨(R Z957 u23 23),(R Z4581 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1615 87),(R Z5416 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2476,(R Z6314 u94 94),Z2476,Z2476⟩⟩,⟨⟨Z190,Z3604,(R Z7325 u16 16),Z190⟩,⟨(R u87 Z1070 87),Z4854,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,(R Z5706 u124 124),Z1882,Z1882⟩,⟨Z2626,(R Z6536 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z397,Z3830,(R Z7458 u94 94),Z397⟩,⟨Z1213,Z5010,Z1213,Z1213⟩,⟨Z2064,Z5801,Z2064,Z2064⟩,⟨(R u87 Z2828 87),(R Z6772 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z618,Z4218,(R Z7657 u94 94),Z618⟩,⟨Z1409,Z5290,Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R Z6048 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),(R (R Z6917 u16 16) u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R Z7062 u16 16),(R u1 Z40 1)⟩,⟨Z992,Z4620,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5471 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6384,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3671,(R Z7356 u16 16),(R Z268 u14 14)⟩,⟨Z1104,Z4875,Z1104,Z1104⟩,⟨Z1943,Z5730,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z6582 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z474,Z3885,Z7526,Z474⟩,⟨(R u120 Z1240 120),Z5034,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2093,(R Z5829 u124 124),Z2093,Z2093⟩,⟨(R (R u120 Z2891 120) u128 128),Z6802,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4324,Z7744,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R u90 Z1441 90),Z5318,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2298 45),(R Z6078 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3176,(R Z6939 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R Z7143 u94 94),(R u1 Z100 1)⟩,⟨Z1008,Z4708,Z1008,Z1008⟩,⟨Z1780,Z5501,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z333,Z3719,Z7401,Z333⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4902 u124 124),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R Z5758 u96 96) u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2756 u56 56),Z6634,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4022,Z7573,(R u43 Z531 43)⟩,⟨(R u90 Z1335 90),Z5201,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,(R Z5861 u124 124),Z2201,Z2201⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R u78 Z805 78),(R Z4358 u124 124),(R Z7784 u94 94),(R u78 Z805 78)⟩,⟨Z1510,Z5366,Z1510,Z1510⟩,⟨(R u109 Z2323 109),(R Z6136 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u128 128),(R Z6964 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3557,(R Z7293 u16 16),Z161⟩,⟨Z1030,Z4784,Z1030,Z1030⟩,⟨Z1844,(R Z5670 u96 96),Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3795,Z7427,Z359⟩,⟨(R u87 Z1186 87),Z4951,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R Z5777 u96 96),Z2032,Z2032⟩,⟨Z2779,(R Z6721 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),Z4062,Z7608,(R Z590 u16 16)⟩,⟨Z1361,(R Z5265 u124 124),Z1361,Z1361⟩,⟨(R u107 Z2227 107),Z6000,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),Z6871,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4544 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,(R Z5387 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R Z6244 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R (R Z6992 u70 70) u94 94),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z6997 u70 70),(R u1 Z4 1)⟩,⟨Z906,(R Z4556 u96 96),Z906,Z906⟩,⟨Z1582,Z5395,Z1582,Z1582⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z175,Z3578,(R Z7301 u16 16),Z175⟩,⟨Z1036,Z4794,Z1036,Z1036⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z3811,(R Z7444 u94 94),Z369⟩,⟨(R u87 Z1191 87),Z4965,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(R (R Z5786 u96 96) u124 124),Z2047,Z2047⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6732 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z602,Z4096,(R Z7643 u94 94),Z602⟩,⟨Z1382,(R Z5270 u96 96),Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z6008,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3056,(R Z6886 u70 70),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3392,(R Z7023 u70 70),(R u65 Z28 65)⟩,⟨(R u87 Z967 87),(R Z4588 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1626,Z5453,Z1626,Z1626⟩,⟨(R Z2485 u128 128),Z6350,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R (R Z7334 u16 16) u94 94),(R u1 Z195 1)⟩,⟨(R u87 Z1084 87),(R Z4860 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1888,(R Z5712 u96 96),Z1888,Z1888⟩,⟨(R Z2651 u56 56),Z6552,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z402 u70 70),Z3848,Z7475,(R Z402 u70 70)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5015 u96 96),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2080,Z5810,Z2080,Z2080⟩,⟨(R u120 Z2872 120),Z6783,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4244 u124 124),Z7669,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,(R Z5300 u124 124),Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z6058 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R Z7098 u94 94),(R u1 Z45 1)⟩,⟨Z997,Z4648,Z997,Z997⟩,⟨Z1742,Z5482,Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3682,(R (R Z7364 u16 16) u94 94),Z300⟩,⟨Z1109,Z4884,Z1109,Z1109⟩,⟨Z1964,Z5741,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z6592 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3984,(R Z7535 u94 94),(R u78 Z496 78)⟩,⟨Z1267,Z5042,Z1267,Z1267⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5837,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2924 113),Z6812,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4332 u96 96),Z7759,(R Z749 u16 16)⟩,⟨Z1467,Z5325,Z1467,Z1467⟩,⟨(R u45 Z2310 45),(R Z6088 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6944 u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7215,(R u65 Z118 65)⟩,⟨Z1019,(R Z4741 u96 96),Z1019,Z1019⟩,⟨(R u43 Z1792 43),(R Z5653 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z6452,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,Z3756,Z7408,Z341⟩,⟨(R u87 Z1175 87),(R Z4934 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(R Z5763 u96 96),Z1996,Z1996⟩,⟨(R u120 Z2763 120),Z6676,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4032,Z7589,(R u107 Z551 107)⟩,⟨(R u90 Z1343 90),(R Z5212 u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2206,(R Z5872 u124 124),Z2206,Z2206⟩,⟨(R u90 Z2991 90),(R Z6850 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z816 78),Z4496,(R Z7791 u94 94),(R u78 Z816 78)⟩,⟨(R Z1517 u94 94),Z5372,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3265 64),(R Z6969 u70 70),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R (R Z7002 u70 70) u94 94),(R u1 Z12 1)⟩,⟨(R u90 Z923 90),(R Z4564 u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1591,Z5402,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6288 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z181,Z3587,(R Z7308 u16 16),Z181⟩,⟨Z1041,(R Z4803 u96 96),Z1041,Z1041⟩,⟨Z1863,(R Z5690 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6506,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3817,Z7449,(R Z378 u16 16)⟩,⟨(R u87 Z1195 87),Z4994,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,Z5791,Z2051,Z2051⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6755 u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z609,Z4116,Z7648,Z609⟩,⟨Z1388,(R Z5275 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R Z6030 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3067,(R (R Z6892 u70 70) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R Z7031 u70 70),(R u65 Z32 65)⟩,⟨(R u87 Z979 87),Z4602,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1632 64),Z5463,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7339 u16 16),(R u65 Z232 65)⟩,⟨Z1097,(R (R Z4865 u96 96) u124 124),Z1097,Z1097⟩,⟨(R u45 Z1905 45),Z5717,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2660 120),Z6562,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,Z7483,(R u1 Z414 1)⟩,⟨(R u87 Z1228 87),(R Z5020 u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u120 Z2085 120),Z5818,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2879 120),Z6789,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4274 u96 96),(R Z7733 u94 94),(R u109 Z664 109)⟩,⟨Z1422,Z5305,Z1422,Z1422⟩,⟨(R u107 Z2269 107),(R (R Z6065 u70 70) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3160 64),(R (R Z6928 u16 16) u70 70),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7112,(R u65 Z69 65)⟩,⟨Z1001,Z4672,Z1001,Z1001⟩,⟨Z1755,(R Z5491 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6414 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z318,Z3691,(R (R Z7368 u16 16) u94 94),Z318⟩,⟨Z1113,(R Z4891 u124 124),Z1113,Z1113⟩,⟨Z1969,(R Z5750 u124 124),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6608,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3992,Z7558,(R u90 Z501 90)⟩,⟨(R Z1279 u26 26),(R Z5054 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5846,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z6821,Z2942,Z2942⟩⟩,⟨⟨Z758,Z4342,(R Z7776 u94 94),Z758⟩,⟨Z1473,Z5355,Z1473,Z1473⟩,⟨(R u109 Z2315 109),(R Z6108 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,(R Z6953 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3545,(R Z7248 u94 94),Z139⟩,⟨Z1023,Z4750,Z1023,Z1023⟩,⟨(R u107 Z1819 107),Z5661,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6457 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3761,Z7415,(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),Z4940,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2015,(R Z5768 u96 96),Z2015,Z2015⟩,⟨(R u120 Z2771 120),Z6694,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4041,(R Z7597 u94 94),(R u107 Z558 107)⟩,⟨(R u90 Z1353 90),Z5247,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2217 43),Z5978,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3005 43),(R Z6854 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4516 u96 96),Z7819,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1534,(R Z5376 u96 96),Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z6196,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3271 64),(R Z6974 u70 70),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R (R Z7006 u70 70) u94 94),(R u65 Z20 65)⟩,⟨(R u90 Z929 90),(R Z4572 u96 96),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u87 Z1612 87),Z5410,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6304,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z187,Z3601,(R Z7321 u16 16),Z187⟩,⟨(R Z1065 u23 23),(R Z4839 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1876,Z5700,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6522,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3822,(R Z7455 u94 94),Z386⟩,⟨(R u87 Z1200 87),(R Z5002 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u120 Z2821 120),(R Z6769 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z614,Z4212,(R Z7654 u94 94),Z614⟩,⟨Z1399,Z5284,Z1399,Z1399⟩,⟨(R u107 Z2241 107),(R Z6042 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),(R Z6905 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R Z7058 u16 16),(R u1 Z37 1)⟩,⟨Z989,Z4614,Z989,Z989⟩,⟨(R u64 Z1640 64),(R Z5467 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2499 49),Z6372,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3654,(R (R Z7353 u16 16) u94 94),(R Z244 u70 70)⟩,⟨Z1101,Z4870,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5725,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2673 120),(R Z6574 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z455,Z3875,Z7507,Z455⟩,⟨(R u120 (R u87 Z1234 87) 120),Z5028,(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2090,(R Z5825 u124 124),Z2090,Z2090⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6797 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4302 u124 124),(R Z7737 u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1432,Z5315,Z1432,Z1432⟩,⟨(R u107 Z2275 107),(R Z6072 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3172 64),(R Z6936 u70 70),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7140 u94 94),(R u1 Z89 1)⟩,⟨Z1005,(R Z4700 u124 124),Z1005,Z1005⟩,⟨Z1774,Z5497,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6422,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3712,(R Z7390 u16 16),(R u87 Z329 87)⟩,⟨Z1125,Z4896,Z1125,Z1125⟩,⟨Z1981,(R Z5754 u96 96),Z1981,Z1981⟩,⟨Z2731,Z6620,Z2731,Z2731⟩⟩,⟨⟨Z512,(R Z4012 u96 96),Z7570,Z512⟩,⟨(R u90 Z1286 90),Z5197,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2176,(R Z5854 u124 124),Z2176,Z2176⟩,⟨(R Z2970 u26 26),(R Z6830 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z775,Z4350,(R Z7780 u94 94),Z775⟩,⟨Z1490,Z5362,Z1490,Z1490⟩,⟨(R u109 Z2320 109),Z6126,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R Z6961 u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z158,Z3551,(R Z7260 u94 94),Z158⟩,⟨Z1027,(R Z4781 u124 124),Z1027,Z1027⟩,⟨Z1833,(R Z5665 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6466,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3769,Z7420,Z354⟩,⟨(R u87 Z1183 87),Z4946,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R Z5773 u96 96),Z2021,Z2021⟩,⟨(R u120 Z2775 120),(R Z6716 u70 70),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4047,(R Z7601 u94 94),(R Z586 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5256,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2224 43),Z5992,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3037 107),Z6864,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4528,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5381 u96 96),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2357 109),(R Z6236 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3280 64),(R Z6978 u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z7012 u70 70),(R u65 Z24 65)⟩,⟨(R Z958 u23 23),(R Z4582 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1616 87),Z5417,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,(R Z6316 u94 94),Z2479,Z2479⟩⟩,⟨⟨Z191,Z3609,(R Z7327 u16 16),Z191⟩,⟨(R u87 Z1071 87),(R Z4856 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1884,(R Z5708 u96 96),Z1884,Z1884⟩,⟨Z2628,Z6540,Z2628,Z2628⟩⟩,⟨⟨Z398,Z3842,(R Z7459 u94 94),Z398⟩,⟨Z1215,Z5011,Z1215,Z1215⟩,⟨Z2067,(R Z5804 u124 124),Z2067,Z2067⟩,⟨(R u87 Z2833 87),(R Z6773 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4220,(R Z7658 u94 94),(R u45 Z633 45)⟩,⟨Z1410,Z5291,Z1410,Z1410⟩,⟨(R u43 Z2245 43),(R Z6050 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3139 109),(R (R Z6918 u16 16) u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,Z7070,(R u1 Z41 1)⟩,⟨Z993,(R Z4638 u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5472 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3672,(R Z7357 u16 16),(R Z269 u14 14)⟩,⟨Z1105,Z4876,Z1105,Z1105⟩,⟨Z1955,Z5731,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z6584 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3886,Z7527,(R (R Z480 u14 14) u26 26)⟩,⟨(R u120 Z1243 120),Z5035,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2094 120),Z5830,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6803,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z724,Z4328,Z7748,Z724⟩,⟨(R u90 Z1442 90),Z5319,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2299 45),(R Z6080 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3189,(R Z6940 u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,Z7152,(R u1 Z102 1)⟩,⟨Z1009,(R Z4722 u124 124),Z1009,Z1009⟩,⟨Z1781,Z5502,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3721,(R Z7402 u94 94),(R u87 Z334 87)⟩,⟨(R Z1143 u94 94),Z4903,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1992 u70 70),(R Z5759 u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2757 u56 56),Z6638,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4024,Z7574,(R u107 Z542 107)⟩,⟨(R u90 Z1336 90),Z5203,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2202,Z5862,Z2202,Z2202⟩,⟨(R u90 Z2979 90),Z6842,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4359 u124 124),(R Z7785 u94 94),(R u78 Z807 78)⟩,⟨(R Z1513 u94 94),Z5367,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z6140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),(R Z6965 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3559,(R Z7294 u16 16),Z164⟩,⟨Z1031,Z4788,Z1031,Z1031⟩,⟨Z1847,(R Z5671 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6478,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3797,Z7429,Z360⟩,⟨(R u87 Z1187 87),(R Z4956 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R Z5778 u96 96),Z2038,Z2038⟩,⟨Z2785,(R (R Z6722 u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z591 u16 16),Z4064,Z7612,(R Z591 u16 16)⟩,⟨Z1362,Z5266,Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z6002,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),Z6872,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨Z1575,Z5388,Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R Z6248 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z6993 u70 70),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R Z6998 u70 70),(R u1 Z5 1)⟩,⟨(R Z907 u26 26),(R Z4558 u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1584,Z5396,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6260 u16 16) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z177,Z3581,(R Z7302 u16 16),Z177⟩,⟨Z1037,(R Z4796 u124 124),Z1037,Z1037⟩,⟨Z1858,(R Z5684 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z3813,Z7445,Z372⟩,⟨(R u87 Z1192 87),Z4991,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R (R Z5787 u96 96) u124 124),Z2048,Z2048⟩,⟨(R (R Z2812 u23 23) u56 56),Z6736,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z603,Z4104,Z7644,Z603⟩,⟨Z1383,(R Z5271 u96 96),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3057 64),(R Z6888 u70 70),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3394,(R Z7024 u70 70),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z4592,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1627,(R Z5454 u96 96),Z1627,Z1627⟩,⟨(R Z2486 u128 128),Z6354,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3632,(R Z7335 u16 16),(R u1 Z200 1)⟩,⟨Z1093,(R Z4861 u96 96),Z1093,Z1093⟩,⟨Z1889,(R (R Z5714 u96 96) u124 124),Z1889,Z1889⟩,⟨Z2652,Z6554,Z2652,Z2652⟩⟩,⟨⟨(R Z403 u70 70),Z3854,Z7479,(R Z403 u70 70)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5016 u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2081 120),(R Z5814 u124 124),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2873 120),(R Z6784 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4248,Z7683,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,Z5301,Z1419,Z1419⟩,⟨(R u43 Z2250 43),(R Z6060 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3150 109),(R (R Z6924 u16 16) u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z7101,(R u65 Z63 65)⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨Z1746,(R Z5485 u124 124),Z1746,Z1746⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z302,Z3683,(R (R Z7365 u16 16) u94 94),Z302⟩,⟨Z1110,(R Z4886 u124 124),Z1110,Z1110⟩,⟨Z1965,(R Z5744 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R Z6594 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3986,(R Z7536 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(R Z5044 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5840 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z6814,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,Z4334,(R Z7769 u94 94),Z750⟩,⟨Z1468,Z5326,Z1468,Z1468⟩,⟨(R u45 Z2312 45),(R Z6092 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6949 u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R Z7218 u94 94),(R u65 Z125 65)⟩,⟨Z1020,Z4745,Z1020,Z1020⟩,⟨(R u43 Z1793 43),Z5655,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z6453,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3758,Z7411,(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),Z4935,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1997,(R (R Z5765 u96 96) u124 124),Z1997,Z1997⟩,⟨(R u120 Z2764 120),Z6680,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4038 u124 124),Z7592,(R u107 Z554 107)⟩,⟨(R u90 Z1347 90),(R Z5219 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2212 43),(R Z5954 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2992 90),(R Z6851 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4504 u124 124),(R Z7792 u94 94),(R u78 Z818 78)⟩,⟨Z1521,(R Z5373 u96 96),Z1521,Z1521⟩,⟨(R u45 Z2330 45),(R Z6172 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3267 64),(R Z6971 u70 70),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R (R Z7003 u70 70) u94 94),(R u1 Z16 1)⟩,⟨(R u90 Z924 90),(R Z4566 u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1594 u23 23),(R Z5405 u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6296,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z183,Z3591,(R Z7310 u16 16),Z183⟩,⟨Z1042,(R Z4810 u124 124),Z1042,Z1042⟩,⟨Z1866,Z5693,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6514,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3818,Z7451,(R Z379 u16 16)⟩,⟨(R u87 Z1196 87),Z4997,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2053,(R Z5793 u124 124),Z2053,Z2053⟩,⟨(R u120 Z2818 120),Z6758,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z610,Z4120,Z7649,Z610⟩,⟨Z1391,(R Z5276 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R Z6032 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3070 64),(R Z6895 u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R Z7032 u70 70),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),Z4604,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1634 64),(R Z5464 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2494 49),Z6364,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7340 u16 16),(R u65 Z233 65)⟩,⟨Z1098,(R Z4866 u96 96),Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R Z5722 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2661 120),Z6564,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R Z7492 u94 94),(R u65 Z440 65)⟩,⟨(R u87 Z1230 87),Z5023,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2086,(R Z5820 u124 124),Z2086,Z2086⟩,⟨(R u120 Z2882 120),Z6790,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4276 u96 96),(R Z7734 u94 94),(R u78 Z698 78)⟩,⟨Z1423,(R Z5310 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2270 107),(R (R Z6066 u70 70) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3162 64),(R Z6932 u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7128 u94 94),(R u65 Z70 65)⟩,⟨Z1002,Z4676,Z1002,Z1002⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6416 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3707,(R Z7377 u16 16),(R Z321 u23 23)⟩,⟨Z1114,Z4892,Z1114,Z1114⟩,⟨Z1970,(R Z5751 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6612,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4008,Z7567,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1281 90),(R Z5055 u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,(R Z5850 u124 124),Z2155,Z2155⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩,⟨⟨Z772,Z4344,(R Z7777 u94 94),Z772⟩,⟨Z1474,Z5356,Z1474,Z1474⟩,⟨(R u109 Z2316 109),Z6116,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3213 64),(R Z6955 u70 70),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7251,Z141⟩,⟨Z1024,Z4772,Z1024,Z1024⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6458 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3763,Z7417,(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),Z4941,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R Z5769 u96 96),Z2017,Z2017⟩,⟨(R u120 Z2772 120),Z6696,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,Z4043,(R Z7598 u94 94),Z565⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5248 u96 96),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2218 43),Z5984,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),Z6856,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4518,Z7833,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5377 u96 96),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2335 45),(R Z6198 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3274 64),(R Z6975 u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R (R Z7007 u70 70) u94 94),(R u65 Z21 65)⟩,⟨Z932,(R (R Z4578 u96 96) u124 124),Z932,Z932⟩,⟨(R u87 Z1613 87),Z5411,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,Z6310,Z2435,Z2435⟩⟩,⟨⟨Z188,Z3602,(R Z7322 u16 16),Z188⟩,⟨Z1067,Z4847,Z1067,Z1067⟩,⟨Z1877,Z5701,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6526,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z388,Z3823,(R Z7456 u94 94),Z388⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨Z2060,(R Z5799 u124 124),Z2060,Z2060⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z6770 u16 16) u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z615,(R Z4214 u96 96),(R Z7655 u94 94),Z615⟩,⟨Z1407,Z5286,Z1407,Z1407⟩,⟨Z2242,(R Z6044 u70 70),Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R (R Z6908 u70 70) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R (R Z7059 u16 16) u94 94),(R u1 Z38 1)⟩,⟨Z990,Z4616,Z990,Z990⟩,⟨(R u64 Z1643 64),(R Z5468 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),Z6374,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z251,Z3656,(R Z7354 u16 16),Z251⟩,⟨Z1102,(R Z4873 u124 124),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z5726,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),(R Z6576 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,Z3880,(R Z7513 u94 94),Z459⟩,⟨(R u120 (R u87 Z1237 87) 120),Z5030,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u120 Z2091 120),Z5826,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2889 120),Z6800,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4312,(R Z7738 u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1433,Z5316,Z1433,Z1433⟩,⟨(R u107 Z2277 107),(R Z6074 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3173 64),(R (R Z6937 u70 70) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7141 u94 94),(R u1 Z91 1)⟩,⟨Z1006,Z4702,Z1006,Z1006⟩,⟨Z1778,Z5498,Z1778,Z1778⟩,⟨Z2522,Z6426,Z2522,Z2522⟩⟩,⟨⟨Z331,Z3715,Z7398,Z331⟩,⟨Z1128,Z4897,Z1128,Z1128⟩,⟨Z1986,(R Z5755 u96 96),Z1986,Z1986⟩,⟨Z2734,Z6624,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z519 43),Z4016,Z7571,(R u43 Z519 43)⟩,⟨(R u90 Z1287 90),(R Z5198 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨(R Z2971 u26 26),Z6833,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z776,Z4352,(R Z7782 u94 94),Z776⟩,⟨Z1503,(R Z5363 u96 96),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z6132,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3252,(R (R Z6962 u70 70) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z159,Z3553,(R Z7261 u94 94),Z159⟩,⟨Z1028,Z4782,Z1028,Z1028⟩,⟨Z1837,(R Z5667 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z356,Z3793,Z7424,Z356⟩,⟨(R u87 Z1184 87),(R Z4949 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2026,(R Z5774 u96 96),Z2026,Z2026⟩,⟨(R u120 Z2776 120),(R Z6718 u70 70),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4048,(R Z7602 u94 94),(R Z587 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5257,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2225 43),(R Z5994 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),Z6869,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5384,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2358 109),(R Z6240 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3283 64),(R Z6980 u70 70),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R Z7016 u70 70),(R u65 Z25 65)⟩,⟨(R Z959 u23 23),(R Z4583 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1617,(R Z5444 u96 96),Z1617,Z1617⟩,⟨(R Z2482 u128 128),Z6320,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z192,Z3613,(R Z7328 u16 16),Z192⟩,⟨(R u87 Z1072 87),Z4857,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1885,(R Z5709 u96 96),Z1885,Z1885⟩,⟨Z2642,Z6542,Z2642,Z2642⟩⟩,⟨⟨Z399,Z3843,Z7464,Z399⟩,⟨Z1218,(R Z5012 u96 96),Z1218,Z1218⟩,⟨(R Z2072 u56 56),Z5806,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2867 120),Z6779,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4224,Z7660,(R u45 Z634 45)⟩,⟨Z1411,(R Z5295 u124 124),Z1411,Z1411⟩,⟨(R u43 Z2246 43),(R Z6052 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3141 109),(R (R Z6919 u16 16) u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R Z7073 u94 94),(R u1 Z42 1)⟩,⟨Z994,(R Z4640 u124 124),Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5478 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6394,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3674,(R Z7358 u16 16),(R Z271 u14 14)⟩,⟨Z1106,(R Z4880 u124 124),Z1106,Z1106⟩,⟨Z1956,(R Z5735 u124 124),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z6586 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3895,(R Z7532 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u120 Z1246 120),(R Z5039 u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2095 120),Z5831,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2893,Z6806,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R Z4329 u96 96),Z7750,(R Z746 u16 16)⟩,⟨(R u90 Z1453 90),Z5320,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2301 45),(R Z6082 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3201,(R Z6941 u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z7179 u16 16) u94 94),(R u65 Z115 65)⟩,⟨Z1016,(R Z4724 u124 124),Z1016,Z1016⟩,⟨Z1782,(R Z5506 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6440,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z335,Z3724,Z7405,Z335⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4927 u96 96),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1993 u70 70),(R Z5760 u96 96),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2759,Z6646,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z545 107),Z4026,Z7576,(R u107 Z545 107)⟩,⟨(R u90 Z1337 90),(R Z5205 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2203,(R Z5866 u124 124),Z2203,Z2203⟩,⟨(R u90 Z2982 90),Z6843,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z810,(R Z4360 u124 124),(R Z7787 u94 94),Z810⟩,⟨(R Z1514 u94 94),Z5368,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),Z6145,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),(R Z6966 u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z172,Z3572,(R Z7295 u16 16),Z172⟩,⟨Z1032,(R Z4789 u96 96),Z1032,Z1032⟩,⟨Z1849,Z5672,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6484,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z363,Z3799,Z7430,Z363⟩,⟨(R u87 Z1188 87),Z4958,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R Z5780 u96 96) u124 124),Z2043,Z2043⟩,⟨Z2787,(R Z6723 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z593,Z4080,Z7614,Z593⟩,⟨Z1365,Z5267,Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6005,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3047 u124 124),Z6875,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z899,Z4548,Z899,Z899⟩,⟨Z1576,Z5389,Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6252 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3320,(R Z6994 u70 70),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R Z6999 u70 70),(R u1 Z8 1)⟩,⟨(R Z908 u26 26),(R Z4560 u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1585,Z5398,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z178,Z3582,(R Z7303 u16 16),Z178⟩,⟨Z1038,Z4797,Z1038,Z1038⟩,⟨Z1859,Z5685,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z6498 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3814,Z7447,(R Z375 u16 16)⟩,⟨(R u87 Z1193 87),(R Z4992 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R Z5788 u96 96),Z2049,Z2049⟩,⟨(R u120 Z2815 120),(R Z6739 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z605,(R Z4110 u124 124),Z7645,Z605⟩,⟨Z1385,(R Z5272 u96 96),Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3063 64),(R Z6889 u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R Z7027 u70 70),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4594,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1629 64),(R Z5461 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2490 49),Z6356,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R Z7337 u16 16),(R u1 Z206 1)⟩,⟨Z1095,(R Z4862 u96 96),Z1095,Z1095⟩,⟨Z1890,(R Z5715 u96 96),Z1890,Z1890⟩,⟨(R Z2653 u56 56),Z6558,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z404,Z3860,Z7480,Z404⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5018 u96 96) u124 124),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2082,(R Z5815 u124 124),Z2082,Z2082⟩,⟨(R u120 Z2876 120),Z6787,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4252,(R Z7700 u94 94),(R u109 Z660 109)⟩,⟨Z1420,Z5302,Z1420,Z1420⟩,⟨(R u43 Z2251 43),(R Z6062 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),(R (R Z6926 u16 16) u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7108,(R u65 Z64 65)⟩,⟨Z999,(R Z4664 u124 124),Z999,Z999⟩,⟨Z1748,Z5486,Z1748,Z1748⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z309,Z3684,(R (R Z7366 u16 16) u94 94),Z309⟩,⟨Z1111,Z4887,Z1111,Z1111⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z6596 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3990,(R Z7537 u94 94),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(R Z5048 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5844 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6819,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z752,Z4336,(R Z7772 u94 94),Z752⟩,⟨Z1471,Z5352,Z1471,Z1471⟩,⟨(R u109 Z2313 109),(R Z6094 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u94 94),(R (R Z6950 u70 70) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R Z7229 u94 94),(R u65 Z126 65)⟩,⟨Z1021,(R Z4748 u124 124),Z1021,Z1021⟩,⟨(R u107 Z1815 107),Z5658,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6454,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3759,Z7413,(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),Z4936,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,(R Z5766 u96 96),Z2002,Z2002⟩,⟨Z2768,Z6682,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z556 107),(R Z4039 u124 124),Z7593,(R u107 Z556 107)⟩,⟨(R u90 Z1348 90),Z5220,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2214 43),(R Z5956 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),(R Z6852 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z821,Z4512,(R Z7794 u94 94),Z821⟩,⟨Z1523,(R Z5374 u96 96),Z1523,Z1523⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3268 64),(R Z6972 u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R (R Z7004 u70 70) u94 94),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),(R Z4568 u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1609 87),Z5406,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6298,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3598,(R (R Z7311 u16 16) u94 94),Z185⟩,⟨(R Z1063 u23 23),Z4811,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1870,Z5696,Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z6516,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z384,Z3820,(R Z7453 u94 94),Z384⟩,⟨(R u87 Z1197 87),(R Z4999 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,Z5794,Z2054,Z2054⟩,⟨(R u120 Z2819 120),(R Z6766 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z612,Z4194,(R Z7652 u94 94),Z612⟩,⟨Z1392,(R Z5282 u124 124),Z1392,Z1392⟩,⟨(R u107 Z2239 107),(R Z6036 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3076,(R Z6897 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z35,Z3415,(R Z7053 u16 16),Z35⟩,⟨(R u87 Z981 87),(R Z4610 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1636,(R Z5465 u96 96),Z1636,Z1636⟩,⟨(R u49 Z2495 49),(R Z6366 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R (R Z7344 u16 16) u94 94),(R u65 Z237 65)⟩,⟨Z1099,(R Z4867 u96 96),Z1099,Z1099⟩,⟨(R u109 Z1924 109),Z5723,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2666 120),(R Z6570 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7502,(R u65 Z446 65)⟩,⟨(R u120 (R u87 Z1231 87) 120),(R Z5026 u124 124),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u120 Z2087 120),Z5822,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2885 120),Z6794,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4294,(R Z7735 u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1430,(R Z5311 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2272 107),(R (R Z6068 u70 70) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3169 64),(R Z6933 u70 70),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7133,(R u65 Z71 65)⟩,⟨Z1003,(R Z4684 u124 124),Z1003,Z1003⟩,⟨Z1768,Z5493,Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6418,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3708,(R Z7383 u16 16),(R Z323 u23 23)⟩,⟨Z1115,Z4893,Z1115,Z1115⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6614,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4010 u96 96),Z7568,(R u78 Z503 78)⟩,⟨(R u90 Z1283 90),Z5056,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2174,(R Z5851 u124 124),Z2174,Z2174⟩,⟨Z2958,Z6824,Z2958,Z2958⟩⟩,⟨⟨Z773,Z4346,(R Z7778 u94 94),Z773⟩,⟨Z1475,(R Z5360 u124 124),Z1475,Z1475⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),(R Z6959 u70 70),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z148,Z3547,(R Z7257 u94 94),Z148⟩,⟨Z1025,Z4773,Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z5663 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6460 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3764,Z7418,Z348⟩,⟨(R u87 Z1181 87),(R Z4942 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R (R Z5771 u96 96) u124 124),Z2018,Z2018⟩,⟨(R u120 Z2773 120),(R Z6713 u70 70),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z567,Z4044,(R Z7599 u94 94),Z567⟩,⟨(R (R u90 Z1355 90) u94 94),Z5253,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2222 43),Z5986,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),Z6857,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4520,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1541 u26 26),(R (R Z5379 u96 96) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2337 45),Z6204,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3276 64),(R Z6976 u70 70),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R Z7010 u70 70),(R u65 Z22 65)⟩,⟨Z936,(R (R Z4580 u96 96) u124 124),Z936,Z936⟩,⟨Z1614,(R Z5415 u124 124),Z1614,Z1614⟩,⟨(R Z2457 u16 16),Z6312,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z189,Z3603,(R (R Z7323 u16 16) u94 94),Z189⟩,⟨(R Z1068 u23 23),(R Z4849 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1879,(R Z5705 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6534 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z396,Z3825,(R Z7457 u94 94),Z396⟩,⟨Z1212,(R Z5009 u124 124),Z1212,Z1212⟩,⟨Z2062,Z5800,Z2062,Z2062⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6771 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z617,(R Z4216 u96 96),(R Z7656 u94 94),Z617⟩,⟨Z1408,(R Z5289 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2243 43),(R Z6046 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3134 109),(R Z6913 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,(R Z7060 u16 16),(R u1 Z39 1)⟩,⟨Z991,Z4618,Z991,Z991⟩,⟨(R Z1646 u16 16),(R (R Z5470 u96 96) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2506 113),Z6376,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3660,(R Z7355 u16 16),Z263⟩,⟨Z1103,Z4874,Z1103,Z1103⟩,⟨Z1939,(R Z5729 u124 124),Z1939,Z1939⟩,⟨Z2681,(R Z6578 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z463,Z3881,(R Z7522 u94 94),Z463⟩,⟨Z1239,(R Z5033 u124 124),Z1239,Z1239⟩,⟨(R u120 Z2092 120),Z5827,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6801,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4322,(R Z7739 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1435 u26 26),(R Z5317 u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2294 u124 124),(R Z6076 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3174 64),(R Z6938 u70 70),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7142 u94 94),(R u1 Z92 1)⟩,⟨Z1007,Z4704,Z1007,Z1007⟩,⟨Z1779,(R Z5500 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3716,Z7399,(R u87 Z332 87)⟩,⟨Z1134,(R Z4901 u124 124),Z1134,Z1134⟩,⟨Z1990,(R Z5756 u96 96),Z1990,Z1990⟩,⟨Z2754,Z6630,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),Z4020,Z7572,(R u43 Z522 43)⟩,⟨Z1306,Z5200,Z1306,Z1306⟩,⟨Z2178,(R Z5860 u124 124),Z2178,Z2178⟩,⟨(R Z2972 u26 26),(R Z6839 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4357 u124 124),(R Z7783 u94 94),(R u78 Z804 78)⟩,⟨Z1504,Z5365,Z1504,Z1504⟩,⟨(R u109 Z2322 109),(R Z6134 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,(R Z6963 u70 70),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,Z3555,Z7281,Z160⟩,⟨Z1029,Z4783,Z1029,Z1029⟩,⟨Z1841,(R (R Z5669 u96 96) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6469,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3794,(R Z7425 u94 94),Z357⟩,⟨(R u87 Z1185 87),Z4950,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2029,(R (R Z5776 u96 96) u124 124),Z2029,Z2029⟩,⟨Z2778,(R Z6719 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),Z4056,(R Z7603 u94 94),(R Z588 u16 16)⟩,⟨Z1360,(R Z5258 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z5996 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),Z6870,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z5385,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6242 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3317,(R (R Z6983 u70 70) u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R Z7018 u70 70),(R u65 Z26 65)⟩,⟨Z960,(R Z4584 u96 96),Z960,Z960⟩,⟨(R u87 Z1618 87),(R Z5451 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2483,Z6324,Z2483,Z2483⟩⟩,⟨⟨Z193,Z3614,(R Z7330 u16 16),Z193⟩,⟨(R u87 Z1082 87),Z4858,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,(R Z5710 u96 96),Z1886,Z1886⟩,⟨Z2648,Z6544,Z2648,Z2648⟩⟩,⟨⟨(R Z400 u70 70),Z3845,Z7468,(R Z400 u70 70)⟩,⟨(R Z1222 u23 23),(R Z5013 u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2077,(R Z5808 u124 124),Z2077,Z2077⟩,⟨(R u120 Z2869 120),Z6780,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4228,Z7661,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R Z6054 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z6920 u16 16) u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7078,(R u1 Z43 1)⟩,⟨Z995,Z4644,Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5479,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z6396,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3675,(R Z7360 u16 16),(R Z272 u14 14)⟩,⟨Z1107,Z4881,Z1107,Z1107⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R Z6588 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3974,(R Z7533 u94 94),(R u78 Z486 78)⟩,⟨Z1254,Z5040,Z1254,Z1254⟩,⟨Z2097,(R Z5835 u124 124),Z2097,Z2097⟩,⟨(R u49 Z2902 49),Z6808,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4330 u96 96),Z7755,(R Z747 u16 16)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5322,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6084 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3205 u128 128),(R Z6942 u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R Z7182 u16 16),(R u65 Z116 65)⟩,⟨Z1017,(R Z4728 u124 124),Z1017,Z1017⟩,⟨Z1784,(R Z5507 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6442,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3733,Z7406,(R u87 Z336 87)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4929,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),(R Z5761 u96 96),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2760 u56 56),Z6658,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4028,(R Z7579 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1341 90),Z5206,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2204,(R Z5867 u124 124),Z2204,Z2204⟩,⟨Z2989,Z6844,Z2989,Z2989⟩⟩,⟨⟨Z812,(R Z4474 u96 96),(R Z7788 u94 94),Z812⟩,⟨(R Z1515 u94 94),(R Z5370 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),Z6152,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3262 u128 128),(R Z6967 u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z173,Z3574,(R Z7297 u16 16),Z173⟩,⟨Z1033,Z4791,Z1033,Z1033⟩,⟨Z1850,(R Z5677 u124 124),Z1850,Z1850⟩,⟨Z2575,Z6486,Z2575,Z2575⟩⟩,⟨⟨Z365,Z3800,Z7432,Z365⟩,⟨(R u87 Z1189 87),(R Z4963 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R Z5781 u96 96),Z2044,Z2044⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6725 u70 70),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z596,(R Z4084 u96 96),Z7623,Z596⟩,⟨Z1371,(R Z5268 u96 96),Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z6006,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3053 64),Z6879,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4552,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1578,Z5392,Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R Z6254 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,(R Z6995 u70 70),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33366 ok33366)
