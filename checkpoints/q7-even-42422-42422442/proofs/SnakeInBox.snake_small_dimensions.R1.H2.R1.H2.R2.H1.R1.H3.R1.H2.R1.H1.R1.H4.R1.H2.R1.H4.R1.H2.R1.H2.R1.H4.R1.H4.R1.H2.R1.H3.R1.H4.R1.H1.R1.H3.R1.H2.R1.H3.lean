import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s28449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061568046) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 774706001621647390) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 113257214492736) (lf 614467) (lf 614467)) (node (lf 8523800679) (lf 9002866882067200196644) (lf 8523800679) (lf 8523800679))) (node (node (lf 6198790635083801870468) (lf 10939760752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060971) (lf 7527046293573482151976) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920488879339913230) (lf 950367284923760682) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3309861) (lf 8707718984583891894322) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 7852236851) (lf 837764097147093036) (lf 7852236851) (lf 7852236851)) (node (lf 1728667) (lf 7010528434717234380808) (lf 1728667) (lf 1728667)) (lf 3408215)) (node (node (lf 87421510402190) (lf 774702706307989528) (lf 87421510402190) (lf 87421510402190)) (node (lf 138001528627387) (lf 837769594571014198) (lf 138001528627387) (lf 138001528627387)) (node (lf 15638257833) (lf 1071986461069115404) (lf 15638257833) (lf 15638257833)) (lf 107212048400400))) (node (node (node (lf 1335443) (lf 107214598553654) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 783713205037154334) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 954873080487510088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389615675) (lf 8560145025396877279270) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652990688889487364) (lf 7822104113566684741648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 837761893963087912) (lf 105015105904783) (lf 105015105904783)) (node (lf 113263389507728) (lf 950363987328352312) (lf 113263389507728) (lf 113263389507728)) (node (lf 3211569) (lf 8781713129760258621496) (lf 3211569) (lf 3211569))) (node (node (lf 10268893331) (lf 927820693310537744) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 918828889500385324) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 8560117987306438590472) (lf 1876163) (lf 1876163)) (lf 3162479)) (node (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 8389107771) (lf 918834387863830582) (lf 8389107771) (lf 8389107771)) (node (lf 1941613) (lf 828743699055116308) (lf 1941613) (lf 1941613)) (lf 107212585271320))) (node (node (node (lf 1006706695) (lf 10939662400) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 837756400431480862) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 954876379156611150) (lf 13490512009) (lf 13490512009)) (node (lf 115457101795695841518534718) (lf 8781713122063677227050) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 96216999387271) (lf 711647914417700880) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189333009) (lf 927833890537193512) (lf 26941189333009) (lf 26941189333009)) (node (lf 729159) (lf 738665108095467528) (lf 729159) (lf 729159)) (node (lf 3440961) (lf 9003056047545201262654) (lf 3440961) (lf 3440961))) (node (node (lf 84628054252196339615170568) (lf 954842293356625936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802505322663) (lf 7600878309163263246382) (lf 135802505322663) (lf 135802505322663)) (node (lf 7047258149) (lf 828740400519954444) (lf 7047258149) (lf 7047258149)) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 83570400428056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356146207) (lf 102262098100282) (lf 35738356146207) (lf 35738356146207)) (node (lf 62129856897103) (lf 8560036937906308562980) (lf 62129856897103) (lf 62129856897103)) (lf 107212987826206))) (node (node (node (lf 40134926082057) (lf 112163273179212) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 918821192918990878) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 130856044576780) (lf 59928551710789) (lf 59928551710789)) (node (lf 3293455) (lf 1062953972912341040) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 7822194185559232315408) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191848) (lf 783720901618548780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5973385289) (lf 6936714436824497684488) (lf 5973385289) (lf 5973385289)) (lf 3440973)) (node (node (lf 1532059) (lf 711652311524687896) (lf 1532059) (lf 1532059)) (node (lf 3825541145) (lf 7822338317239982850094) (lf 3825541145) (lf 3825541145)) (node (lf 1892455) (lf 101158828245004) (lf 1892455) (lf 1892455)) (lf 819744752043212816)) (node (node (lf 22542605918217) (lf 927825094578389016) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015642808479) (lf 954865384040333370) (lf 105015642808479) (lf 105015642808479)) (node (lf 1657386792662171696) (lf 6789203550022498926628) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 900827139401121836)))) (node (node (node (node (lf 1106053) (lf 100066497396790) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 7822194193255813709854) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 116556554731584) (lf 1613893) (lf 1613893)) (node (lf 2023607) (lf 828753594659766310) (lf 2023607) (lf 2023607))) (node (node (lf 7379454317793767399558) (lf 10939777148) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 774711503206318120) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 1098994318964588586) (lf 16040714439) (lf 16040714439)) (node (lf 3309863) (lf 7010609525898806263864) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 819734305340571664) (lf 1220629) (lf 1220629)) (node (lf 4094107685) (lf 954857684640202796) (lf 4094107685) (lf 4094107685)) (node (lf 6241820749) (lf 855758700152225800) (lf 6241820749) (lf 6241820749)) (lf 3391835)) (node (node (lf 855771350710796430) (lf 6862972505321892069400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001394393259) (lf 927841584031465526) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449976939) (lf 1062927584633159694) (lf 7449976939) (lf 7449976939)) (lf 878288798956634136))) (node (node (node (lf 872488965) (lf 918841538850160698) (lf 872488965) (lf 872488965)) (node (lf 96218878664843) (lf 7527091324072197799966) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512007) (lf 109959619510344) (lf 13490512007) (lf 13490512007)) (node (lf 16846315707) (lf 8781713119864653971494) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887797121270329483268) (lf 6198817656675055681552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458746023) (lf 918826688061112360) (lf 131404458746023) (lf 131404458746023)) (node (lf 1990867) (lf 855787288863948860) (lf 1990867) (lf 1990867)) (node (lf 3391797) (lf 8781505966376422457404) (lf 3391797) (lf 3391797))) (node (node (lf 10671546515) (lf 79173293441040) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 927836088755142700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892547) (lf 7010609499510527197192) (lf 1892547) (lf 1892547)) (lf 3457393)) (node (node (lf 1351717) (lf 819738703521300504) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 927841587118587958) (lf 68723839311917) (lf 68723839311917)) (node (lf 68726792233005) (lf 6936804515414115024916) (lf 68726792233005) (lf 68726792233005)) (lf 107212585287704))) (node (node (node (lf 10134560903) (lf 10939777088) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 927828389891932190) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 116556554960980) (lf 15638012041) (lf 15638012041)) (node (lf 3350935) (lf 1098976173398310960) (lf 3350935) (lf 3350935))) (node (node (lf 113810124955787) (lf 756683906530738192) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688721) (lf 92367299149864) (lf 62125695688721) (lf 62125695688721)) (node (lf 679959) (lf 846751500762972168) (lf 679959) (lf 679959)) (node (lf 3178821) (lf 8781713156148537688168) (lf 3178821) (lf 3178821))) (node (node (lf 101715094446217) (lf 79173293834256) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 837765192497971246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852564517) (lf 90163174998028) (lf 7852564517) (lf 7852564517)) (lf 3408255)) (node (node (lf 96218610196615) (lf 7600959361861928157208) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576148511) (lf 900822188377571386) (lf 34638576148511) (lf 34638576148511)) (node (lf 69826438094895) (lf 6789167521225479897124) (lf 69826438094895) (lf 69826438094895)) (lf 107212987940894))) (node (node (node (lf 79791760605869320014209028) (lf 954876381639639118) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 103915460059301) (lf 927828392173748254) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601153092) (lf 950363984912433172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 3473689) (lf 1071986461069115440) (lf 3473689) (lf 3473689))) (node (node (lf 1140973577) (lf 6715398548333900709904) (lf 1140973577) (lf 1140973577)) (node (lf 3959873587) (lf 7527091331768779194412) (lf 3959873587) (lf 3959873587)) (node (lf 761931) (lf 8781388844198808289288) (lf 761931) (lf 761931)) (lf 3359055)) (node (node (lf 12684845205) (lf 6715371531134182948888) (lf 12684845205) (lf 12684845205)) (node (lf 12416639129) (lf 7822347324439237607470) (lf 12416639129) (lf 12416639129)) (node (lf 16040927463) (lf 129749620228108) (lf 16040927463) (lf 16040927463)) (lf 79169334018064)) (node (node (lf 57727649128487) (lf 83571340345368) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015575691422) (lf 918844280247222336) (lf 105015575691422) (lf 105015575691422)) (node (lf 16443662515) (lf 9002812838871671652388) (lf 16443662515) (lf 16443662515)) (lf 954857689941966892)))) (node (node (node (node (lf 1597573) (lf 927848737836482614) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 6715398556030482104350) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 8456732736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023609) (lf 6789203551122010554406) (lf 2023609) (lf 2023609))) (node (node (lf 2885804043) (lf 6346364587667236257808) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 7822203205952626606120) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071970524325265550) (lf 103360468844592) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3195179) (lf 7231979461982978293816) (lf 3195179) (lf 3195179))) (node (node (lf 10268876933) (lf 7527109330774125920272) (lf 10268876933) (lf 10268876933)) (node (lf 7852204069) (lf 7527172396562072010796) (lf 7852204069) (lf 7852204069)) (node (lf 1040479) (lf 1071931485487235080) (lf 1040479) (lf 1040479)) (lf 3162467)) (node (node (lf 4362280977) (lf 7600842268271616311320) (lf 4362280977) (lf 4362280977)) (node (lf 9224227824150620029098) (lf 100064014368822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846266603) (lf 8781695092272004923406) (lf 16846266603) (lf 16846266603)) (lf 878304192119652376))) (node (node (node (lf 4630683653) (lf 107214866989114) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 819742001921966110) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 954875278705459276) (lf 1646665) (lf 1646665)) (node (lf 14020088513050675347516) (lf 855777391849898026) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 43433863553039) (lf 6862900443329807499280) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664260774) (lf 92367298756648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 1062953972912513086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3424567) (lf 8707908141265799938108) (lf 3424567) (lf 3424567))) (node (node (lf 12282159239) (lf 7600977371862391160848) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 954857687324721196) (lf 105015777091751) (lf 105015777091751)) (node (lf 1925283) (lf 9002857859474782650376) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 125905692598437) (lf 7600896311467144855576) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 130307497500845) (lf 8707709960891962720276) (lf 130307497500845) (lf 130307497500845)) (lf 878304192522305566))) (node (node (node (lf 11208351879) (lf 954873083104755784) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 86869874835486) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181295691) (lf 950349690455752712) (lf 7181295691) (lf 7181295691)) (node (lf 3293449) (lf 1062950674377408560) (lf 3293449) (lf 3293449))) (node (node (lf 113811198697607) (lf 756683910691487760) (lf 113811198697607) (lf 113811198697607)) (node (lf 35737416605713) (lf 6862972516317008347180) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 6789041405042750504968) (lf 974871) (lf 974871)) (lf 3342661)) (node (node (lf 101165338640520) (lf 6420178589958019465240) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543159) (lf 918829986595995694) (lf 4362543159) (lf 4362543159)) (node (lf 15638241445) (lf 1062939679260966924) (lf 15638241445) (lf 15638241445)) (lf 3539327)) (node (node (lf 6715398561535624495238) (lf 7600977376260437671960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 918836586887086138) (lf 69823216705567) (lf 69823216705567)) (node (lf 1076488969238724782) (lf 801730896981262372) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954855490918711336))) (node (node (node (lf 110511187370119) (lf 113260637421646) (lf 110511187370119) (lf 110511187370119)) (node (lf 103365704237220) (lf 954849990743326750) (lf 103365704237220) (lf 103365704237220)) (node (lf 13758980293) (lf 1062965521542905892) (lf 13758980293) (lf 13758980293)) (node (lf 3473695) (lf 7231952437086679138354) (lf 3473695) (lf 3473695))) (node (node (lf 26939175837705) (lf 7600842263873569800208) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 819749698503360556) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007699) (lf 6789149491433807593480) (lf 1007699) (lf 1007699)) (lf 3490127)) (node (node (lf 1540250) (lf 756688308603781144) (lf 1540250) (lf 1540250)) (node (lf 34638710399019) (lf 954858786970566702) (lf 34638710399019) (lf 34638710399019)) (node (lf 16040911015) (lf 855785088431357964) (lf 16040911015) (lf 16040911015)) (lf 927848735286345744)) (node (node (lf 31339370061861) (lf 6862945487022662680606) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 109959484866624) (lf 4362592313) (lf 4362592313)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157)) (lf 94566322036780)))) (node (node (node (node (lf 1597575) (lf 107214598438966) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 7600842271570151194654) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111747289221) (lf 7822347338732888768584) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908921) (lf 8560118003799113007142) (lf 1908921) (lf 1908921))) (node (node (lf 11476885643) (lf 684626312492679184) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 819747495453573160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679561) (lf 130856044576816) (lf 1679561) (lf 1679561)) (node (lf 3457325) (lf 9002866893062316474424) (lf 3457325) (lf 3457325))) (node (node (lf 1237015) (lf 837748703850086416) (lf 1237015) (lf 1237015)) (node (lf 7852236821) (lf 900814491796176940) (lf 7852236821) (lf 7852236821)) (node (lf 106994141370981130044981282) (lf 9002812823478508863496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 303139) (lf 783709906502271000) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 900819989488533558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943819) (lf 6936714443421567451156) (lf 16040943819) (lf 16040943819)) (lf 918841536568459288))) (node (node (node (lf 11074183301) (lf 112163272884288) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 7527109338470707314718) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101460469257547055112) (lf 112158642667596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 14093884496544902529118) (lf 8707691958588081111082) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 81605370723237347941498886) (lf 7600770206279531741200) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 7822338313941447966760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112082825364) (lf 1062977069569114216) (lf 117112082825364) (lf 117112082825364)) (node (lf 3522875) (lf 8707746012778725933118) (lf 3522875) (lf 3522875))) (node (node (lf 1677893641) (lf 7822347307946563190800) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 94566456721452) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 900803493190172696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956091) (lf 900822184887844922) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307833036972) (lf 747687701318516772) (lf 130307833036972) (lf 130307833036972)) (lf 927831144039825438))) (node (node (node (lf 1122313) (lf 927853686511222860) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 900806795214782494) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 1044951121154342920) (lf 15772278987) (lf 15772278987)) (node (lf 3244301) (lf 882808885621522480) (lf 3244301) (lf 3244301))) (node (node (lf 7600842263877932630150) (lf 774698305040252944) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62126769446953) (lf 7600842279266732589100) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (lf 3457353)) (node (node (lf 3959644171) (lf 7379409281792660979736) (lf 3959644171) (lf 3959644171)) (node (lf 35737953558553) (lf 95665833639982) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443547845) (lf 828755793682972684) (lf 16443547845) (lf 16443547845)) (lf 711647910458277904)) (node (node (lf 8486322024707295297670) (lf 918817895323631640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216607263) (lf 927843786141843514) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225)) (lf 878301994438541356))) (node (node (node (lf 92919001325701) (lf 116561319690324) (lf 92919001325701) (lf 92919001325701)) (node (lf 129754989961380) (lf 86869875327006) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695823) (lf 950357389318963242) (lf 1695823) (lf 1695823)) (node (lf 3244321) (lf 7010609522600271380530) (lf 3244321) (lf 3244321))) (node (node (lf 9731948680) (lf 783705508455759888) (lf 9731948680) (lf 9731948680)) (node (lf 3825623077) (lf 7527109346167288709164) (lf 3825623077) (lf 3825623077)) (node (lf 1007643) (lf 8781397851398063046664) (lf 1007643) (lf 1007643)) (lf 3424597)) (node (node (lf 2080595983) (lf 774702703086764056) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550665754) (lf 837769590544482358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227529) (lf 1062952873400696844) (lf 62129454227529) (lf 62129454227529)) (lf 79172353941520)) (node (node (lf 57727112224777) (lf 756691607272882206) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 112157702848576) (lf 4362543153) (lf 4362543153)) (node (lf 16443662549) (lf 9002857874867945439268) (lf 16443662549) (lf 16443662549)) (lf 837765199141748782))))) (node (node (node (node (node (lf 90117) (lf 95668451377198) (lf 90117) (lf 90117)) (node (lf 89464347826477860678582280) (lf 7379472335485979164702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 113258019799104) (lf 1614019) (lf 1614019)) (node (lf 8523800631) (lf 8707745998485074772004) (lf 8523800631) (lf 8523800631))) (node (node (lf 7379382255801213173892) (lf 13087244400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994343) (lf 7600833269868454576168) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 1044951123436044330) (lf 13893198023) (lf 13893198023)) (node (lf 3162407) (lf 8781505960878864318514) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 7600878292670588829712) (lf 12013723795) (lf 12013723795)) (node (lf 3422855189) (lf 900814488306450476) (lf 3422855189) (lf 3422855189)) (node (lf 1663131) (lf 8707628889501600137224) (lf 1663131) (lf 1663131)) (lf 3424599)) (node (node (lf 104464276209814) (lf 774702707113295896) (lf 104464276209814) (lf 104464276209814)) (node (lf 103916399648939) (lf 837769594705231926) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241449) (lf 738668407435853838) (lf 15638241449) (lf 15638241449)) (lf 89619862372368))) (node (node (node (lf 1597587) (lf 102265520652346) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 6863008537417445982238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 954873080621727816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523833459) (lf 8781505954281794551846) (lf 8523833459) (lf 8523833459))) (node (node (lf 9887797105876965343236) (lf 684626315713904656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458746027) (lf 837761897989619752) (lf 131404458746027) (lf 131404458746027)) (node (lf 696403) (lf 1062950674377629752) (lf 696403) (lf 696403)) (node (lf 3309873) (lf 7231979464182001549372) (lf 3309873) (lf 3309873))) (node (node (lf 10671562903) (lf 954842291477413904) (lf 10671562903) (lf 10671562903)) (node (lf 31339772796967) (lf 918828890305691692) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 8707691939896383438856) (lf 1876131) (lf 1876131)) (lf 3375473)) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 68723570860077) (lf 918834387998048310) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930637) (lf 1062930883168043028) (lf 68727060930637) (lf 68727060930637)) (lf 83571339714584))) (node (node (node (lf 2617319431) (lf 13087146048) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 837756400565698590) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638012101) (lf 113258020077646) (lf 15638012101) (lf 15638012101)) (node (lf 3187075) (lf 828760191729549360) (lf 3187075) (lf 3187075))) (node (node (lf 96217938927759) (lf 6346436645261274316816) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688745) (lf 954855487496159272) (lf 62125695688745) (lf 62125695688745)) (node (lf 974937) (lf 765686706262343688) (lf 974937) (lf 974937)) (node (lf 3473729) (lf 8781713133058793504830) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 954842294161932304) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 819750797209681966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693637) (lf 846754799297871884) (lf 7315693637) (lf 7315693637)) (lf 3539325)) (node (node (lf 88859811120685952419553314) (lf 83571205734424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956079) (lf 102262903406650) (lf 69823350956079) (lf 69823350956079)) (node (lf 69826572574799) (lf 8781397866791225835556) (lf 69826572574799) (lf 69826572574799)) (lf 89620801880094))) (node (node (node (lf 79790579942186610048679940) (lf 112163273277516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723149) (lf 918821193724297246) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 950352989393338382) (lf 42336231399437) (lf 42336231399437)) (node (lf 3375385) (lf 1071961172301299760) (lf 3375385) (lf 3375385))) (node (node (lf 9346855575561) (lf 774698308261478416) (lf 9346855575561) (lf 9346855575561)) (node (lf 91882494582086001678942224) (lf 6863008545114027376684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385241) (lf 7010501413119470108680) (lf 5973385241) (lf 5973385241)) (lf 3457357)) (node (node (lf 10671579283) (lf 711652312329994264) (lf 10671579283) (lf 10671579283)) (node (lf 35737953443865) (lf 918829989012013102) (lf 35737953443865) (lf 35737953443865)) (node (lf 7449944167) (lf 103358119936012) (lf 7449944167) (lf 7449944167)) (lf 878301992559493136)) (node (node (lf 57727112241189) (lf 954846691403137048) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015844192430) (lf 102262903799866) (lf 105015844192430) (lf 105015844192430)) (node (lf 1657386792662138928) (lf 6936777502612443775012) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 918828892922937388)))) (node (node (node (node (lf 1138821) (lf 107214598045750) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 774706004842872862) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 116556688949312) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577880247) (lf 855775192826642470) (lf 16577880247) (lf 16577880247))) (node (node (lf 7379454317793767399556) (lf 13087260796) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 774711503340535848) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 116010422517808) (lf 13893165199) (lf 13893165199)) (node (lf 3326247) (lf 8707709980683172020280) (lf 3326247) (lf 3326247))) (node (node (lf 5704458261) (lf 819734305474789392) (lf 5704458261) (lf 5704458261)) (node (lf 4094107669) (lf 94565516705836) (lf 4094107669) (lf 4094107669)) (node (lf 8389369941) (lf 882780298319101960) (lf 8389369941) (lf 8389369941)) (lf 3490139)) (node (node (lf 2080579601) (lf 783709902341521432) (lf 2080579601) (lf 2080579601)) (node (lf 105015911276715) (lf 954863182198341686) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315742763) (lf 8560117990604973473806) (lf 7315742763) (lf 7315742763)) (lf 878296495538143256))) (node (node (node (lf 2483101701) (lf 927848738104918074) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 7600878300367170224158) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165191) (lf 7822347340931912024140) (lf 13893165191) (lf 13893165191)) (node (lf 16846250171) (lf 801734195516145706) (lf 16846250171) (lf 16846250171))) (node (node (lf 1171471) (lf 6346391609265000529936) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 927833887450071080) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 950363987596787772) (lf 1728659) (lf 1728659)) (node (lf 3424565) (lf 9002866895261339729980) (lf 3424565) (lf 3424565))) (node (node (lf 12282159251) (lf 7822320286348798918672) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 927836089560449068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 8560136001704948105224) (lf 1892515) (lf 1892515)) (lf 3482023)) (node (node (lf 3020234789) (lf 837753097870065688) (lf 3020234789) (lf 3020234789)) (node (lf 8389107757) (lf 927841587252805686) (lf 8389107757) (lf 8389107757)) (node (lf 110016382146554406048989228) (lf 7010591491709087449108) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878296495940796446))) (node (node (node (lf 11208302727) (lf 13087260736) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 954849988058808350) (lf 33538124898317) (lf 33538124898317)) (node (lf 1044945627757707400) (lf 116556689178708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3514795) (lf 846777889042399280) (lf 3514795) (lf 3514795))) (node (node (lf 113811198697611) (lf 7822176171160722800656) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737416605737) (lf 92367433367592) (lf 35737416605737) (lf 35737416605737)) (node (lf 778263) (lf 855758700151930888) (lf 778263) (lf 778263)) (node (lf 3195205) (lf 9003083094431732973676) (lf 3195205) (lf 3195205))) (node (node (lf 84122707067016) (lf 79173293932560) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651826838) (lf 837765195719196718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906709733) (lf 828752495148040204) (lf 15906709733) (lf 15906709733)) (lf 3441023)) (node (node (lf 100616656707719) (lf 900803495874592792) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705591) (lf 900822188511789114) (lf 69823216705591) (lf 69823216705591)) (node (lf 110621361578709332567834670) (lf 6936741473815424745508) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 774711505823563816))) (node (node (node (lf 84122371432583) (lf 954876383787122766) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 927828392979054622) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 950352990869733412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 3490073) (lf 1099008059235991600) (lf 3490073) (lf 3490073))) (node (node (lf 26939175854089) (lf 6862972500923845558288) (lf 26939175854089) (lf 26939175854089)) (node (lf 7718002739) (lf 7600878308063751618604) (lf 7718002739) (lf 7718002739)) (node (lf 1007709) (lf 9002749773083725561864) (lf 1007709) (lf 1007709)) (lf 3408207)) (node (node (lf 12617728148) (lf 756688304577249304) (lf 12617728148) (lf 12617728148)) (node (lf 12416524441) (lf 927837189072076846) (lf 12416524441) (lf 12416524441)) (node (lf 15638257863) (lf 130849266073612) (lf 15638257863) (lf 15638257863)) (lf 107212047908880)) (node (node (lf 31338833174537) (lf 83571340443672) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260913) (lf 927851479636181056) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577880243) (lf 6936804524210208047140) (lf 16577880243) (lf 16577880243)) (lf 107213927350316)))) (node (node (node (node (lf 1138823) (lf 954863187500105782) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 6862972508620426952734) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007273) (lf 7010564480006927826982) (lf 2007273) (lf 2007273))) (node (node (lf 10403045515) (lf 6420151563962208682000) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 783718701655769128) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695949) (lf 116011227922480) (lf 1695949) (lf 1695949)) (node (lf 3244331) (lf 8560145035292481929272) (lf 3244331) (lf 3244331))) (node (node (lf 14295441557) (lf 7600896307069098344464) (lf 14295441557) (lf 14295441557)) (node (lf 7852204053) (lf 7600959372857044434988) (lf 7852204053) (lf 7852204053)) (node (lf 778271) (lf 1098953083654111240) (lf 778271) (lf 778271)) (lf 3228003)) (node (node (lf 158331687862288) (lf 7822203197156533583896) (lf 158331687862288) (lf 158331687862288)) (node (lf 9224227824150620029082) (lf 7600959378354602573878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726091) (lf 738671705970737172) (lf 15906726091) (lf 15906726091)) (lf 89620398735384))) (node (node (node (lf 10000343173) (lf 109962102112320) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 819742002056183838) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729259970569) (lf 954875279510765644) (lf 57729259970569) (lf 57729259970569)) (node (lf 14020088513050675216444) (lf 1062942977795948586) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 43432789794823) (lf 711647910256951312) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071952929991475342) (lf 92367432974376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 1062965523287736382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3522871) (lf 8781695117560772362300) (lf 3522871) (lf 3522871))) (node (node (lf 6715326495144419672198) (lf 7822338300747308433424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 954857687458938924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990851) (lf 8560145008904202862600) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 774711505958748292) (lf 837753101091291160) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244535) (lf 100063880544310) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307833233612) (lf 9002857866071852417044) (lf 130307833233612) (lf 130307833233612)) (lf 89620801388574))) (node (node (node (lf 13355835527) (lf 109962102440008) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 7527172388865490616350) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 950352988990685192) (lf 5302214667) (lf 5302214667)) (node (lf 3326217) (lf 1071957873766367280) (lf 3326217) (lf 3326217))) (node (node (lf 113811198828687) (lf 6420241635954756255760) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446957) (lf 783720897457799212) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038938879508502) (lf 6936615357632695353352) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375433)) (node (node (lf 101165338624136) (lf 6715326495137909162008) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825655849) (lf 927837185984954414) (lf 3825655849) (lf 3825655849)) (node (lf 16443613413) (lf 91262686642188) (lf 16443613413) (lf 16443613413)) (lf 684626310546522128)) (node (node (lf 8486322024707362447522) (lf 7822338305145354944536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638307647519) (lf 918836587021303866) (lf 34638307647519) (lf 34638307647519)) (node (lf 131407344681134) (lf 828752495148138532) (lf 131407344681134) (lf 131407344681134)) (lf 92369916493864))) (node (node (node (lf 110512261111943) (lf 113262784905294) (lf 110512261111943) (lf 110512261111943)) (node (lf 129753983303844) (lf 954849990877544478) (lf 129753983303844) (lf 129753983303844)) (node (lf 15906480331) (lf 950352991003951142) (lf 15906480331) (lf 15906480331)) (node (lf 3490079) (lf 8560118010396182773810) (lf 3490079) (lf 3490079))) (node (node (lf 3288473613) (lf 7822203192758487072784) (lf 3288473613) (lf 3288473613)) (node (lf 1089971177395601554) (lf 819749698637578284) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679963) (lf 6936723444023752441864) (lf 679963) (lf 679963)) (lf 3539279)) (node (node (lf 12617728148) (lf 756688308737998872) (lf 12617728148) (lf 12617728148)) (node (lf 33539064487979) (lf 95665834033198) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 1062950674377408524) (lf 15503777959) (lf 15503777959)) (lf 954852740864573456)) (node (node (lf 26940786647049) (lf 756691603112132638) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 109959619084352) (lf 4362592305) (lf 4362592305)) (node (lf 8389566579) (lf 9002839860469435924516) (lf 8389566579) (lf 8389566579)) (lf 107213927448620)))) (node (node (node (node (lf 1204363) (lf 100066497888310) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 7822203200455068467230) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172896167502018) (lf 927851482723237960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135256306679992) (lf 7010609516003201613862) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13624500363) (lf 7379382255796850196496) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 7822239234749645635624) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758963857) (lf 855781791305809970) (lf 13758963857) (lf 13758963857)) (node (lf 3359023) (lf 8707746009480191049784) (lf 3359023) (lf 3359023))) (node (node (lf 2080579607) (lf 837748703984304144) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 900814491930394668) (lf 7852040213) (lf 7852040213)) (node (lf 1892581) (lf 6936804508817045258248) (lf 1892581) (lf 1892581)) (lf 3342697)) (node (node (lf 319523) (lf 6863008534118911098904) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 7600977392753112088630) (lf 1548349) (lf 1548349)) (node (lf 16040943787) (lf 9002749779680795328532) (lf 16040943787) (lf 16040943787)) (lf 927848735823216664))) (node (node (node (lf 13221666949) (lf 113260637044800) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 12101532535098123534344) (lf 112158642765900) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 14093884496544902398014) (lf 8707709972986590625834) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87420906365067) (lf 7822131135164449013776) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622125) (lf 918826691282436136) (lf 35737416622125) (lf 35737416622125)) (node (lf 134154714497172) (lf 1071984268823871592) (lf 134154714497172) (lf 134154714497172)) (node (lf 3350935) (lf 8781532989073698357310) (lf 3350935) (lf 3350935))) (node (node (lf 3825410069) (lf 927820695592353808) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841239) (lf 6863008546213539004462) (lf 105015642841239) (lf 105015642841239)) (node (lf 7315726437) (lf 8781695088973470040072) (lf 7315726437) (lf 7315726437)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 918817891968090136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211759) (lf 918836583665762362) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307430383788) (lf 6789149506826970382372) (lf 130307430383788) (lf 130307430383788)) (lf 927848736225869854))) (node (node (node (lf 22541666230281) (lf 954875282128011340) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416781) (lf 900806795349000222) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 116009885581324) (lf 13893197963) (lf 13893197963)) (node (lf 3293453) (lf 1062952873400696880) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581174410) (lf 7379472327789397770256) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62125695639569) (lf 7822203208151649861676) (lf 62125695639569) (lf 62125695639569)) (node (lf 1630359) (lf 738665108900970504) (lf 1630359) (lf 1630359)) (lf 3490121)) (node (node (lf 1302683) (lf 7526983234382605828120) (lf 1302683) (lf 1302683)) (node (lf 31339772715033) (lf 95665967857710) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443547813) (lf 846770192460890124) (lf 16443547813) (lf 16443547813)) (lf 878288798419763216)) (node (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 927843786276061242) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129856913457) (lf 1062939679261065252) (lf 62129856913457) (lf 62129856913457)) (lf 94568939257900))) (node (node (node (lf 110511187370117) (lf 116561319788628) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 6715389554328785485864) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 950360687853895722) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 3178789) (lf 8707709977384637136946) (lf 3178789) (lf 3178789))) (node (node (lf 3422724115) (lf 6863008529720864587792) (lf 3422724115) (lf 3422724115)) (node (lf 3825623061) (lf 7600896322462261133356) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608356753915930) (lf 765686706665242632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473749)) (node (node (lf 4228112399) (lf 7379472332187444281368) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550600218) (lf 7527109351664846848054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129453998121) (lf 1062953972912341004) (lf 62129453998121) (lf 62129453998121)) (lf 107212048302096)) (node (node (lf 31339370061833) (lf 6420241643651337650206) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 112158508154944) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547861) (lf 8560145024297365651492) (lf 16443547861) (lf 16443547861)) (lf 95668450885678))))) (node (node (node (node (node (lf 90119) (lf 107214061682734) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 7527046288075924013086) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630403) (lf 113258154016832) (lf 1630403) (lf 1630403)) (node (lf 2023667) (lf 8781695104366632828964) (lf 2023667) (lf 2023667))) (node (node (lf 7379454313395251101828) (lf 10939777136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 7822194198753371848744) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714443) (lf 1062965521945559082) (lf 16040714443) (lf 16040714443)) (node (lf 3211559) (lf 9002866889763781591090) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 7822239221555506102288) (lf 12013756563) (lf 12013756563)) (node (lf 7852154917) (lf 918828887084367916) (lf 7852154917) (lf 7852154917)) (node (lf 2056347) (lf 828737101985349640) (lf 2056347) (lf 2056347)) (lf 3490135)) (node (node (lf 104464276209806) (lf 774702707247513624) (lf 104464276209806) (lf 104464276209806)) (node (lf 103916399648923) (lf 900819985864589366) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638012073) (lf 828740400520232974) (lf 15638012073) (lf 15638012073)) (lf 79173293465616))) (node (node (node (lf 7158066364012550996100) (lf 107214866481210) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 819741997895434270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 109959485194312) (lf 1630279) (lf 1630279)) (node (lf 8523833451) (lf 9002866883166711824422) (lf 8523833451) (lf 8523833451))) (node (node (lf 9887797121270329483274) (lf 684626316519211024) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131403384971407) (lf 837761898123837480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1745107) (lf 1062965522885083192) (lf 1745107) (lf 1745107)) (node (lf 3326257) (lf 8560145037491505184828) (lf 3326257) (lf 3326257))) (node (node (lf 10268893319) (lf 79172353916944) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930791) (lf 918828890439909420) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925351) (lf 8781478916191355863048) (lf 1925351) (lf 1925351)) (lf 3408241)) (node (node (lf 1400995) (lf 819738702581776408) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7822347328837284118582) (lf 4362575917) (lf 4362575917)) (node (lf 68727060930605) (lf 6789203541226405904404) (lf 68727060930605) (lf 68727060930605)) (lf 89620399243288))) (node (node (node (lf 2617368583) (lf 10939760704) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898341) (lf 900806791725056030) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490495625) (lf 113258154295374) (lf 13490495625) (lf 13490495625)) (node (lf 3195139) (lf 1062947375842476080) (lf 3195139) (lf 3195139))) (node (node (lf 113811198713999) (lf 6420223621556246741008) (lf 113811198713999) (lf 113811198713999)) (node (lf 35737416622097) (lf 954855488301465640) (lf 35737416622097) (lf 35737416622097)) (node (lf 729111) (lf 74770012012552) (lf 729111) (lf 729111)) (node (lf 3522881) (lf 9003074061943710777406) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462613) (lf 954842294296150032) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 819750798014988334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693605) (lf 855761998686830604) (lf 7315693605) (lf 7315693605)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 83571339952152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 102263037624378) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826572574767) (lf 765702099828031524) (lf 69826572574767) (lf 69826572574767)) (lf 107212987924510))) (node (node (node (lf 79791760605864921497911300) (lf 112161125810252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651596) (lf 918821193858514974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 116008006582286) (lf 51132458639373) (lf 51132458639373)) (node (lf 3408153) (lf 1062977062656868400) (lf 3408153) (lf 3408153))) (node (node (lf 1140973581) (lf 774698309066784784) (lf 1140973581) (lf 1140973581)) (node (lf 91882494649641645491159056) (lf 819749694476828716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (lf 3490125)) (node (node (lf 10671579275) (lf 711652312464211992) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 918829989817319470) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047274535) (lf 104457765781516) (lf 7047274535) (lf 7047274535)) (lf 878304191582781456)) (node (node (lf 31339370061863) (lf 954846692342661144) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015844192414) (lf 102263038017594) (lf 105015844192414) (lf 105015844192414)) (node (lf 1657386792527921200) (lf 7010564478907416199204) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 918841537910636588)))) (node (node (node (node (lf 1204357) (lf 918834390481076278) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 774706005648179230) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 8322416704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023669) (lf 1044926379994775590) (lf 2023669) (lf 2023669))) (node (node (lf 1006739467) (lf 5829855753602429288464) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 6715398561528040243240) (lf 34637770743847) (lf 34637770743847)) (node (lf 16040714383) (lf 116010825220144) (lf 16040714383) (lf 16040714383)) (node (lf 3424553) (lf 8781496956978144444472) (lf 3424553) (lf 3424553))) (node (node (lf 10268876947) (lf 837748699823554576) (lf 10268876947) (lf 10268876947)) (node (lf 7852236857) (lf 94566322012204) (lf 7852236857) (lf 7852236857)) (node (lf 8389369933) (lf 1044909887320358920) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 4362330137) (lf 7379481339386699038744) (lf 4362330137) (lf 4362330137)) (node (lf 138001528610987) (lf 100063074844726) (lf 138001528610987) (lf 138001528610987)) (node (lf 7449960491) (lf 8707709957593427836942) (lf 7449960491) (lf 7449960491)) (lf 819744752580083736))) (node (node (node (lf 4630585349) (lf 107214866874426) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498123) (lf 7822239229252087496734) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503777927) (lf 927853681746493516) (lf 15503777927) (lf 15503777927)) (node (lf 138004951548090) (lf 828755793683021866) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 25840603766799) (lf 6420178585559972954128) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 954855485616947240) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 1062952873400885308) (lf 64327135043605) (lf 64327135043605)) (node (lf 3359031) (lf 8707746011679214305340) (lf 3359031) (lf 3359031))) (node (node (lf 10671546503) (lf 900799098633388048) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 927836089694666796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891)) (lf 3506545)) (node (node (lf 88255274378863047984037892) (lf 7379535382582227583000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685107373) (lf 954863184077553718) (lf 12685107373) (lf 12685107373)) (node (lf 110016824868412175078228012) (lf 8707691946493453205524) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 819744752982736926))) (node (node (node (lf 13355786375) (lf 927851485340483656) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 86868935311390) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 116556689277012) (lf 1663051) (lf 1663051)) (node (lf 3178761) (lf 855785088431358000) (lf 3178761) (lf 3178761))) (node (node (lf 96217938911367) (lf 756683909751963664) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055115281) (lf 92367433465896) (lf 26941055115281) (lf 26941055115281)) (node (lf 974919) (lf 1062924286097981448) (lf 974919) (lf 974919)) (lf 3227973)) (node (node (lf 101165338640532) (lf 6198817661073102192664) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 837765196524503086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 846766893925957644) (lf 16443580645) (lf 16443580645)) (lf 3473791)) (node (node (lf 127005875314855) (lf 900803496679899160) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576082975) (lf 7822338323837052616762) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407344877774) (lf 7010528450110397169700) (lf 131407344877774) (lf 131407344877774)) (lf 878296496611885096))) (node (node (node (lf 92918464454791) (lf 113260637323342) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884139) (lf 927828393113272350) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124504285601153036) (lf 116009482977316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 3359007) (lf 6936804531906789441586) (lf 3359007) (lf 3359007))) (node (node (lf 3288473615) (lf 783705504295010320) (lf 3288473615) (lf 3288473615)) (node (lf 133603213631667) (lf 7822239236948668891180) (lf 133603213631667) (lf 133603213631667)) (node (lf 761883) (lf 6272640657369000624136) (lf 761883) (lf 761883)) (lf 3440975)) (node (node (lf 1261716) (lf 7527028270378879615000) (lf 1261716) (lf 1261716)) (node (lf 101717040758936) (lf 954858786031042606) (lf 101717040758936) (lf 101717040758936)) (node (lf 15638257831) (lf 1062947375842476044) (lf 15638257831) (lf 15638257831)) (lf 918813493921603600)) (node (node (lf 57728185999399) (lf 6346436652957855711262) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592317) (lf 954873077803057216) (lf 4362592317) (lf 4362592317)) (node (lf 16846315699) (lf 7010591500505180471332) (lf 16846315699) (lf 16846315699)) (lf 94566321848355)))) (node (node (node (node (lf 1204359) (lf 954870335600754742) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 783713200876404766) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111478853765) (lf 918844283468480584) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007225) (lf 6936804525309719674918) (lf 2007225) (lf 2007225))) (node (node (lf 11476787339) (lf 6715299469142098378768) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 783718702461075496) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695945) (lf 129749620514864) (lf 1695945) (lf 1695945)) (node (lf 3309867) (lf 8707718987882426777656) (lf 3309867) (lf 3309867))) (node (node (lf 14295408773) (lf 7822257235954015617040) (lf 14295408773) (lf 14295408773)) (node (lf 4093943829) (lf 7822320301741961707564) (lf 4093943829) (lf 4093943829)) (node (lf 843877) (lf 6789203534629336137736) (lf 843877) (lf 843877)) (lf 3342691)) (node (node (lf 158333969612816) (lf 783709905562746904) (lf 158333969612816) (lf 158333969612816)) (node (lf 9224227824150619963546) (lf 900819988549009462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059)) (lf 107212584779800))) (node (node (node (lf 11074084997) (lf 109964249595968) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 837756396404949022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 954875279644983372) (lf 57730333745161) (lf 57730333745161)) (node (lf 14020088513050138345532) (lf 8707664936990316838954) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 43433863667727) (lf 7379409277394614468624) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260750) (lf 7822320299542938452008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726246480931749908) (lf 1071972722542493758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3359035) (lf 8781713131959281877052) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 918813497142902800) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 94566322405420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 8707718961494147710984) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 1026915284316102818) (lf 837753101896597528) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244527) (lf 100064014762038) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307833233580) (lf 8560145015501272629268) (lf 130307833233580) (lf 130307833233580)) (lf 107212987432990))) (node (node (node (lf 11208417415) (lf 109964249923656) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7600959365160463040542) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 116007603929096) (lf 15772262603) (lf 15772262603)) (node (lf 3178765) (lf 1098979471933243440) (lf 3178765) (lf 3178765))) (node (node (lf 6420178585566483398790) (lf 6715389541134645952528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 7379481350381815316524) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728711) (lf 6936642379230459625480) (lf 1728711) (lf 1728711)) (lf 3408201)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 954858784151830574) (lf 3825655833) (lf 3825655833)) (node (lf 15906676933) (lf 828753594659684364) (lf 15906676933) (lf 15906676933)) (lf 684626312694005776)) (node (node (lf 8486285992611741450374) (lf 918817894384107544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 7822347331036307374138) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407076245678) (lf 846766893926055972) (lf 131407076245678) (lf 131407076245678)) (lf 92369916510248))) (node (node (node (lf 84122371432581) (lf 113262784921678) (lf 84122371432581) (lf 84122371432581)) (node (lf 129754989961386) (lf 86869741010974) (lf 129754989961386) (lf 129754989961386)) (node (lf 15906480325) (lf 116009617195046) (lf 15906480325) (lf 15906480325)) (node (lf 3522847) (lf 8707691962986127622194) (lf 3522847) (lf 3522847))) (node (node (lf 3288473609) (lf 783705507516235792) (lf 3288473609) (lf 3288473609)) (node (lf 1089973376418857106) (lf 837764092986343468) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 7010510420318724866056) (lf 1007691) (lf 1007691)) (lf 3375445)) (node (node (lf 1540244) (lf 6420241640352802766872) (lf 1540244) (lf 1540244)) (node (lf 94902964506261946789871642) (lf 95665968250926) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1908841) (lf 1071957873766367244) (lf 1908841) (lf 1908841)) (lf 954870333050617872)) (node (node (lf 57727649128485) (lf 7822176178857304195102) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575929) (lf 927853678659469376) (lf 4362575929) (lf 4362575929)) (node (lf 8389566565) (lf 8560136017098110894116) (lf 8389566565) (lf 8389566565)) (lf 94568939765804)))) (node (node (node (node (lf 1335435) (lf 107214598537270) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 783713204097630238) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7822338331541218279556) (lf 927851482857455688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056315) (lf 8560136018197622521894) (lf 2056315) (lf 2056315))) (node (node (lf 909820593553129611) (lf 7526956208386795044880) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 96218744414351) (lf 819747498674798632) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679505) (lf 950363986925699122) (lf 1679505) (lf 1679505)) (node (lf 3457327) (lf 8781532985775163473976) (lf 3457327) (lf 3457327))) (node (node (lf 3691192343) (lf 900799095143661584) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950966112276) (lf 7600977387255553949740) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1925349) (lf 7010591485112017682440) (lf 1925349) (lf 1925349)) (lf 3178861)) (node (node (lf 352291) (lf 819738699360550936) (lf 352291) (lf 352291)) (node (lf 4362575931) (lf 7822338321638029361206) (lf 4362575931) (lf 4362575931)) (node (lf 16846250155) (lf 6789149498030877360148) (lf 16846250155) (lf 16846250155)) (lf 89620399128600))) (node (node (node (lf 13221798021) (lf 113262784528448) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 7822257243650597011486) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532535098123517960) (lf 954876378217087054) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 14093884496544365527102) (lf 8707718980185845383210) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96216999387275) (lf 711647913478176784) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365777) (lf 918826691416653864) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098995421161226388) (lf 1071986467847127148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375425) (lf 8707908142365311565886) (lf 3375425) (lf 3375425))) (node (node (lf 31337759285257) (lf 927820696397660176) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 819750793988456494) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852597349) (lf 8781713103371979554824) (lf 7852597349) (lf 7852597349)) (lf 3441021)) (node (node (lf 1368103) (lf 927825091357048856) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 927843783054721082) (lf 35738356211743) (lf 35738356211743)) (node (lf 1957999) (lf 6936723459416915230756) (lf 1957999) (lf 1957999)) (lf 954870333990141982))) (node (node (node (lf 40133852274697) (lf 954875284275494988) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124849165) (lf 7600977379558972555294) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 14160363532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3326221) (lf 882809985133166640) (lf 3326221) (lf 3326221))) (node (node (lf 7600842271574581174406) (lf 7527046280379342618640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62126769446929) (lf 783720900679024684) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023575) (lf 6567779555349635563528) (lf 2023575) (lf 2023575)) (lf 3375437)) (node (node (lf 1269907) (lf 7600770210677578252312) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 900815591307804718) (lf 4362543145) (lf 4362543145)) (node (lf 15369543845) (lf 855777391849848844) (lf 15369543845) (lf 15369543845)) (lf 774708755769425936)) (node (node (lf 26940786663461) (lf 927825093638864920) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911309471) (lf 954865383100809274) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129722695729) (lf 1071946878650023972) (lf 62129722695729) (lf 62129722695729)) (lf 107213926957100))) (node (node (node (lf 92919001391241) (lf 116559172321364) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189349415) (lf 774711499179786280) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423038629232654) (lf 950362886877184042) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 3195173) (lf 9002857882564526833714) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 819734301314039824) (lf 10134659219) (lf 10134659219)) (node (lf 7852204083) (lf 837764096207568940) (lf 7852204083) (lf 7852204083)) (node (lf 1728715) (lf 6789167505832317108232) (lf 1728715) (lf 1728715)) (lf 3490133)) (node (node (lf 86441664369572064459407374) (lf 7527046284777389129752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105016045559987) (lf 7600896327959819272246) (lf 105016045559987) (lf 105016045559987)) (node (lf 13282160193960349040680) (lf 1071961172301299724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 89619862355984)) (node (node (lf 57728186064937) (lf 6715389548831227346974) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 112158642372672) (lf 565315) (lf 565315)) (node (lf 134706416615636) (lf 8707718976887310499876) (lf 134706416615636) (lf 134706416615636)) (lf 107214061174830))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304194132918326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7600833264370896437278) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 116555749425216) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 8781713118765142343716) (lf 2023655) (lf 2023655))) (node (node (lf 7379454317793297612932) (lf 13087260784) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 774711502401011752) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893197967) (lf 1071972721200316458) (lf 13893197967) (lf 13893197967)) (node (lf 3227943) (lf 8781713126461723738162) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 819734304535265296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852154901) (lf 927836086473326636) (lf 7852154901) (lf 7852154901)) (node (lf 137453047988378) (lf 846751500763267080) (lf 137453047988378) (lf 137453047988378)) (lf 3359067)) (node (node (lf 104464276177038) (lf 6715398552731947221016) (lf 104464276177038) (lf 104464276177038)) (node (lf 138001394393267) (lf 918834384642506806) (lf 138001394393267) (lf 138001394393267)) (node (lf 1049465172316979368) (lf 855761998687109134) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 107212048416784))) (node (node (node (lf 1089541) (lf 900827140340645946) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 7379517371482252951582) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302198343) (lf 109959619412040) (lf 5302198343) (lf 5302198343)) (node (lf 8523833403) (lf 8781695105466144456742) (lf 8523833403) (lf 8523833403))) (node (node (lf 9887797121270128132100) (lf 684626316653428752) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 900812289283194920) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1071972722139840568) (lf 1728707) (lf 1728707)) (node (lf 3375413) (lf 8707718990081450033212) (lf 3375413) (lf 3375413))) (node (node (lf 12282175639) (lf 79173159223312) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 7822347323339725979692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887)) (lf 3441009)) (node (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 927841586313281590) (lf 8389140541) (lf 8389140541)) (node (lf 62129722466349) (lf 9002812830075578630164) (lf 62129722466349) (lf 62129722466349)) (lf 83571339976728))) (node (node (node (lf 9597689991) (lf 13087244352) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 918821190502973470) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 113258154393678) (lf 128106595131529) (lf 128106595131529)) (node (lf 3252619) (lf 1071954575231434800) (lf 3252619) (lf 3252619))) (node (node (lf 96217938911371) (lf 6862945479326081286160) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446959) (lf 954855488435683368) (lf 62126769446959) (lf 62126769446959)) (node (lf 974931) (lf 828737101985054728) (lf 974931) (lf 974931)) (node (lf 3547567) (lf 9003083069142965534782) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 79173159616528) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 819750798149206062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564549) (lf 765702099425329164) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 100617059377319) (lf 7527172385566955733016) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 900822187572265018) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129856700463) (lf 6567806592340562624548) (lf 62129856700463) (lf 62129856700463)) (lf 89620801896478))) (node (node (node (lf 79791760605869320014209030) (lf 112163273293900) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307602444) (lf 7822347315643144585246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 950352989795991572) (lf 59928551661581) (lf 59928551661581)) (node (lf 3424537) (lf 1099005860212703280) (lf 3424537) (lf 3424537))) (node (node (lf 26939175854093) (lf 774698309201002512) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 8707601867903835865096) (lf 761939) (lf 761939)) (lf 3539277)) (node (node (lf 12550660251) (lf 6346436649659320827928) (lf 12550660251) (lf 12550660251)) (node (lf 12416639145) (lf 918829989951537198) (lf 12416639145) (lf 12416639145)) (node (lf 7449927719) (lf 127550328537100) (lf 7449927719) (lf 7449927719)) (lf 89619861864464)) (node (node (lf 26940786663433) (lf 83571206127640) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015844126878) (lf 102263038115898) (lf 105015844126878) (lf 105015844126878)) (node (lf 16846332147) (lf 8707664933691781955620) (lf 16846332147) (lf 16846332147)) (lf 927848737165393964)))) (node (node (node (node (lf 1335429) (lf 918841538581725238) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 774706005782396958) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 8456634432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023657) (lf 1098969576328527910) (lf 2023657) (lf 2023657))) (node (node (lf 2885787659) (lf 6198790635077291409424) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 783718698434543656) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 103359663538224) (lf 113813078204559) (lf 113813078204559)) (node (lf 3162411) (lf 9002857885863061717048) (lf 3162411) (lf 3162411))) (node (node (lf 14295408787) (lf 7379535378184181071888) (lf 14295408787) (lf 14295408787)) (node (lf 3825508373) (lf 94566456229932) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 1062924286098276360) (lf 778319) (lf 778319)) (lf 3514795)) (node (node (lf 4362330129) (lf 7527055291976643887128) (lf 4362330129) (lf 4362330129)) (node (lf 7010609527555859234970) (lf 100063880151094) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040960235) (lf 8781505941087655018510) (lf 16040960235) (lf 16040960235)) (lf 878301993096364056))) (node (node (node (lf 4630618117) (lf 102265521160250) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 819742001116659742) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486430125394151096454) (lf 927853681880711244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14020088513050675347548) (lf 846770192460939306) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 43432789811215) (lf 6715326490739862650896) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780147877691534) (lf 92366493450280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 1062965523153518652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3408183) (lf 8781532987974186729532) (lf 3408183) (lf 3408183))) (node (node (lf 12282224791) (lf 900799098767605776) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 954857686519414828) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 95119098552453) (lf 7527109335172172431384) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685099180) (lf 954863184882860086) (lf 12685099180) (lf 12685099180)) (node (lf 130307900154029) (lf 9002839851673342902292) (lf 130307900154029) (lf 130307900154029)) (lf 878301993499017246))) (node (node (node (lf 10134610055) (lf 927851487487967304) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 86869740617758) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 8456732784) (lf 5302231115) (lf 5302231115)) (node (lf 3211529) (lf 1044936275599491120) (lf 3211529) (lf 3211529))) (node (node (lf 113810124955783) (lf 756683910557270032) (lf 113810124955783) (lf 113810124955783)) (node (lf 62125695672361) (lf 6715398563727063498796) (lf 62125695672361) (lf 62125695672361)) (node (lf 581655) (lf 639585917098639368) (lf 581655) (lf 581655)) (lf 3293509)) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 837765196658720814) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 855774093314916364) (lf 15638241477) (lf 15638241477)) (lf 3506559)) (node (node (lf 100617059360903) (lf 900803496814116888) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705583) (lf 918836586081779770) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407344877742) (lf 8707628904894762926116) (lf 131407344877742) (lf 131407344877742)) (lf 92369916002344))) (node (node (node (lf 92919001325703) (lf 113262784806990) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 954849989938020382) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601103884) (lf 1044951123033391140) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 3440927) (lf 7010591508201761865778) (lf 3440927) (lf 3440927))) (node (node (lf 1140957193) (lf 7527055287578597376016) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 819749697698054188) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 680011) (lf 747672308155727880) (lf 680011) (lf 680011)) (lf 3457359)) (node (node (lf 12617728148) (lf 7600815246673852039192) (lf 12617728148) (lf 12617728148)) (node (lf 1531963) (lf 954858786836348974) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 846777889042399244) (lf 16040911047) (lf 16040911047)) (lf 927820693310562320)) (node (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356228145) (lf 109958679560256) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568939749420)))) (node (node (node (node (lf 1335431) (lf 100066497790006) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 7379481342685233922078) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377247941) (lf 918844283602698312) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580601) (lf 7010591501604692099110) (lf 16443580601) (lf 16443580601))) (node (node (lf 13624270987) (lf 6862873421732043227152) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 783718702595293224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695889) (lf 129756532932656) (lf 1695889) (lf 1695889)) (node (lf 3326251) (lf 8781505964177399201848) (lf 3326251) (lf 3326251))) (node (node (lf 954846693886673028) (lf 837748703044780048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852236837) (lf 900814490990870572) (lf 7852236837) (lf 7852236837)) (node (lf 876647) (lf 6936777487219280986120) (lf 876647) (lf 876647)) (lf 3178857)) (node (node (lf 158333969563664) (lf 783709906368053272) (lf 158333969563664) (lf 158333969563664)) (node (lf 9224218816401005428890) (lf 900819989354315830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16846282987) (lf 6789140490831622602772) (lf 16846282987) (lf 16846282987)) (lf 918823944382414872))) (node (node (node (lf 13221568645) (lf 112161125400640) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 7379535385880762466334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123534404) (lf 112158508449868) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 14020088509751603462204) (lf 7010591503803715354666) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 81604190059559036492267526) (lf 7526983229984559317008) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664227982) (lf 900812292907139112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497220) (lf 1098994320306765886) (lf 134154714497220) (lf 134154714497220)) (node (lf 3391803) (lf 9003074060844199149628) (lf 3391803) (lf 3391803))) (node (node (lf 1677910025) (lf 918813497277120528) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669479) (lf 94566456623148) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 8781505937789120135176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375485)) (node (node (lf 8412490009117514285188) (lf 837753102030815256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244511) (lf 100064014860342) (lf 35738356244511) (lf 35738356244511)) (node (lf 1067481769849749676) (lf 8781505944386189901844) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 918841536971112478))) (node (node (node (lf 13356032135) (lf 109962102554696) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 900806794409476126) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 950360685572194312) (lf 13758980235) (lf 13758980235)) (node (lf 3195149) (lf 855787287454646320) (lf 3195149) (lf 3195149))) (node (node (lf 7600770206283894702214) (lf 6862963493724590800912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 7527055302971760164908) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 8707529810309797806088) (lf 2023635) (lf 2023635)) (lf 3424585)) (node (node (lf 3959676955) (lf 711652308303462424) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558569) (lf 95665028333614) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906676901) (lf 93461709930508) (lf 15906676901) (lf 15906676901)) (lf 878285499884830736)) (node (node (lf 8486322021408760414342) (lf 918817895189413912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 927843785336537146) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129856946281) (lf 855774093315014692) (lf 62129856946281) (lf 62129856946281)) (lf 819749701120606252))) (node (node (node (lf 92918464454789) (lf 116559172206676) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 86869875228702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129756131049668) (lf 116009885630506) (lf 129756131049668) (lf 129756131049668)) (node (lf 3211553) (lf 9002839868166017318962) (lf 3211553) (lf 3211553))) (node (node (lf 9731956873) (lf 783705508321542160) (lf 9731956873) (lf 9731956873)) (node (lf 4094107699) (lf 7379535393577343860780) (lf 4094107699) (lf 4094107699)) (node (lf 614427) (lf 8560036922513145774088) (lf 614427) (lf 614427)) (lf 3391829)) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 95665968349230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454243913) (lf 855787287454646284) (lf 62129454243913) (lf 62129454243913)) (lf 89619862257680)) (node (node (lf 57728185999397) (lf 756691607138664478) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 954875276826345536) (lf 4362575921) (lf 4362575921)) (node (lf 8389566549) (lf 8707709969688055742500) (lf 8389566549) (lf 8389566549)) (lf 107213927465004)))) (node (node (node (node (lf 1597579) (lf 100066497904694) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 783713204902936606) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8412634141899923931268) (lf 954873079682203720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523849851) (lf 8707709970787567370278) (lf 8523849851) (lf 8523849851))) (node (node (lf 42334217707533) (lf 7600743184681767469072) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971431) (lf 819747499480105000) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646737) (lf 855785089840693304) (lf 1646737) (lf 1646737)) (node (lf 3178801) (lf 8707908139066776682552) (lf 3178801) (lf 3178801))) (node (node (lf 3691241495) (lf 918813493921579024) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950965997588) (lf 7822338316140471222316) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (lf 3309933)) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 68723839311931) (lf 918834387058524214) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772246187) (lf 801722100888240148) (lf 15772246187) (lf 15772246187)) (lf 107212585173016))) (node (node (node (lf 882795696851320965) (lf 116561319460928) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538393350187) (lf 837756399626174494) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512069) (lf 954876379022393422) (lf 13490512069) (lf 13490512069)) (node (lf 14093884494345342271550) (lf 8781505956480817807402) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 87420906365063) (lf 711647914283483152) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 7822347321140702724136) (lf 35737416622121) (lf 35737416622121)) (node (lf 729171) (lf 639585914816921608) (lf 729171) (lf 729171)) (node (lf 3408193) (lf 8781695118660283990078) (lf 3408193) (lf 3408193))) (node (node (lf 3825410057) (lf 927820696531877904) (lf 3825410057) (lf 3825410057)) (node (lf 105015642742935) (lf 7527091332868290822190) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258181) (lf 78068546912268) (lf 7047258181) (lf 7047258181)) (lf 3473789)) (node (node (lf 30239724216359) (lf 954846689523925016) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956087) (lf 954865381221597242) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826572574827) (lf 7010510435711887654948) (lf 69826572574827) (lf 69826572574827)) (lf 89620801781790))) (node (node (node (lf 40134926016521) (lf 112161125695564) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723173) (lf 7822338308443889827870) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 129756532932620) (lf 1679437) (lf 1679437)) (node (lf 3211535) (lf 1044939574134423600) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574514024582) (lf 7600833256674315042832) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91880723694654925561987088) (lf 783720901484331052) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254024700054) (lf 6789140484234552836104) (lf 135254024700054) (lf 135254024700054)) (lf 3391821)) (node (node (lf 1269899) (lf 7822131139562495524888) (lf 1269899) (lf 1269899)) (node (lf 4362543129) (lf 900815591442022446) (lf 4362543129) (lf 4362543129)) (node (lf 9003074085041038983332) (lf 1062942977795899404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 878296495001272336)) (node (node (lf 31338833174565) (lf 927825094444171288) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911243935) (lf 954865383906115642) (lf 105015911243935) (lf 105015911243935)) (node (lf 1657386792662171752) (lf 1098968476816900132) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 900814494413422636))) (node (node (node (lf 110512261243017) (lf 116561319805012) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994347) (lf 7379472340983537303592) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920488879339945998) (lf 950363986388828202) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 3227941) (lf 8560145031993947045938) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 7379517363785671557136) (lf 10403094675) (lf 10403094675)) (node (lf 4094058533) (lf 837764097012875308) (lf 4094058533) (lf 4094058533)) (node (lf 2056403) (lf 6936741458422261956616) (lf 2056403) (lf 2056403)) (lf 3539285)) (node (node (lf 105014032031887) (lf 7600833261072361553944) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559979) (lf 837769593765707830) (lf 105016045559979) (lf 105016045559979)) (node (lf 108807456308923179341512744) (lf 1062957271447273484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 79173159247888)) (node (node (lf 57727649128457) (lf 6862963501421172195358) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 954876376337989696) (lf 581699) (lf 581699)) (node (lf 2023543) (lf 8781505953182282924068) (lf 2023543) (lf 2023543)) (lf 95668451278894))))))
set_option maxRecDepth 524288 in
private def p28449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebc7a9836c9f3f005408b4f9d81863e6e0b383df03093e6609784de9f2f04540b64f9589ba05327c9c57b08753e46189831b1bd53dfe213844f0b8610ec7bf847a8e4f170c24a8b068daf1c9c36b4f8f8e821b9638786e49f1b1bf43a04f599eb21b7a7c5c5510b0d3e2637b8436817f02ec05f80249f0f1b141fd4f859e920fea7c1c7310dad3e0631385110796180c31d4f7f8dd21b4a258c4a309613df639185e29ef7109c21d47278e621c9a67cc6d90cd11bf638786fc99d334ec67481e319f11ba63a386e89dbb15a42e64edb85b20b5c4714e25820e0224682805b00be25ea709cf690e45131626284c3065912de25284b68e531cac3944a8b9c2638941828dbe840338341008edc951306fc1964a858e9a1a76395869c94fb3d6c35f43458882137a1a1c34309ba0d1253dc1131e9527b6773816c92cf01d403580249187056c0c08eff017603dc7ae814a8f97055c19583790d5e1ade39d86b68e8b128c20584ae8e73187c7b146ad8e8e1ab2362c6c70d891bc63a686ef8e561bba083ca7d020e1f2a0b5c609024e3b6c7a584df089204440268084820f05ac53d8a7d020e04bc4b387451d9d05ae0b589ed0de229f20b5ca8b14fa0efc0b588c3020e06444b34107951229f40838123029a044c54283a70bee1ce27bac51107b23dd27a1c03300d62a1e77381709507031c01246758d8e19d2540c0f702a11ac639886b08ccf1cc43334a7f8c0e181429b47cd818e03340878024820f29f408387cb93da1bc654583c5031e05ac461410794fa2a2c08389670e8a3b3c0978a7b077e1bc23a2c3b10de305ac0c888c282d72a1c5458511092e127c24e8a8314fe2a047a18427089e1bc2083ca8b14fa2a2430f8a87069e1f2c3e6812306d23b3c53d810707620e9c7b388c30e8a0b743a3816a9e933d243a2416b8d7a0fea083c1231dea3b3c06183e302b6048c0c08ecf1dfe02ec7ae814b00ea00940b584ab06fa041a25dc4a5097512de20984b69ef3152c2da408b894a12da044c0890012022a7bbc621073e18ca7bac5c50c793dce1aa832a9ee30e843194f6f82b605c277fc12d1dfd3db60b280bb03011ace36386b29ed70e9c7a34f698e8e1d127b3c5110c060efc31d4f65822605ba7b1c5110c060f5c31d4f618c060efc7a84f5d8222043401247399eba2a24545873907620efc1e28a7b13da3d7e0978ece8e732a2c7a387410e1e1bf439c873b0e9214442518f511e86130c54184af092a124c53f840b15013d762858a889eb71cec39c46f98df218cc398873c863b0ba418e443d887a1bde37b8f598e761b527abc2e906f13d5639886f89ea70f740978ed49ea3144430f8f470c763d3e39c873b0e913d36091814c9e97049c0a646738e1e19ca7a4c7470d793d1e30f86329e8b048c76a4f43950e2a2454585c30c3e18f2341c0650c9b1a0c399864c9e57166c2e74573834615cc7954f3583463d0c19b84df0ae63cd27a1c1a303a63ca63038f288cd71c3c3354f41847616d204cc0990a0d3cfe29685b49e7b049c76d4715834e1c5279dc58d052602441124f39809e137a79bc10105df069c1774f3580ae0752367c70d0d9d3cce2a585b29e6310a4012440f87fa12b42074f2f834e00541794f2d811a039c0504f2b80ae075a794c57309bd195e39a86569e4f0a7402882350a4a0762792c0e705bd1c762b485ce8c8b1a0c399869f05bd001e32280068e23155c2da45478bb615f2208c3fd0a8e12b420841ad834206b20dcc1a10371146628c871d0e661c420dcc55103713c8e2ab8f21834206e278fc05309bd108e20184229e3b015c26f4f1b8ad2161a2ddc58b033a023c23385ba9e3301440ea4f178ab606d60d081b48b7716ec112471582023c2a34bc7330d051a1e0d0803d0aba06e2321c6430d05191e32386868c931a5c28c86490e29164e2d985918b22164c2834f158d061ccc34f4f1382620d2a321c6430e2e15f2111c08f0482088a348c6850e6a1a421c9c161072506ee0d081ba9e23100c01e855d083d3c3e201803d0aba1082786c1a10aa206d2347c7330d1d16de2ca85b68e5f3b9c0b9465b8e1a196a366c6590e5e1b32785c5e905e906ce0d081b29e13068401e855d036d19fe397867e9e0f167c04d82368cab195405347138c8e1c4c28c45bb8b561a3c399871c8b7316e428e85ba8cdf0674022828f038919b63a3866c81bb134c33787310e05036e06d801301b93c160d3815d02c20bd2680c0430aca0712676cf0519da33ec1418d009e0b3c1467a827f19dd3c16146827d1a113c0e04d85069e0302542ca82388db31cac36c4eff817e3bd277ec2dd058a265215ec2c9057a2c2a77dc4a509bd33960f481dd19c93be600a80091def045c0b64ef582b60602779c29f1de3166c2e84eef8b2e1732776c3971dd718ac31485369dd305940124599834215740dd45978b32165c283445988b2141c2cb84909dcf05740af80249dcb1cec37b4ee382ca0272770c45b0921132e27c84f709a2133c265863b0de3170c3a7847b0c97192c3784edf97960f7c5af4edd99de34140f68d0c8bab166c11c45d38baa14942e94edb86d2054276cc231046a05842ce83918b3e141a1c7c3910a0a0e3a76bc2ab03b13b560b381829da70d441d982e906553b46174839d06393b3e0ad81829d9b14c428e81ad807206ea0ccc1990359) (q (ReplayFast.packedGroup 6 0x3f042374721889e127c46c8b0b015e168c23e872108d94056310870692f312645818b0909c22c342858fe9021225e450085f709661bd43748f6906b6048c24c8b0309262c1c2138b0b1efe3bd457a80ab1f5a2b4a4bccfe916122c342498b07093a2364057850b09322c0c58584e112f21bd45728b0ea027047c39c860309a61d2a35cc3790d721d0a808c45708ed403e0928084a01b049c0a8500b824a052a7efc5a31fbe11a2804c2a51de13fbe03781251fdd401e22787068bdf18142f75005884e3e42801c03b0841400606380cd00491b1e02886c69fff0dac2d6c07d02a5146628c85ac9ffb048c7b68eff1eb90bb617685ee9ff7180c7da4ff5815612027f8c5830a6d3fbe1b5814e884715742114fe582463bd27f1c4dd02a13efe09181509f5304942b54ae59ed21ba430f85c30c72133424048c38246230a4bcc1091f511c9e20484e78be2022a267c6ef0e9a18fa21ec40b0a1210f4258435b92f20d6c272872716050d6e3938b031f7e23644bc8b0b031628040ad8b0d161e187c1ad84e709d214345828493160e109c2e1847b0e0a1bbc572874d025e3f8c31e435b9f7e23644bc8ff116120d6c30685f1161a2c3c30f872716060174585818b1402133c58284a10b4618bc3a0866b1fd204242c28ae5025e3bec2458ef48b0b04741aa8140899f187c0ad8493160e133c3198fef0e6d133e0ad8fa286b72c347df88d912f23fc45848b0f0c3e1c9c581805d1616062c500815b06b612ec0458109022a10247fa8b0709262c142c285a3099e14347fd44cf8daa19943a48439099e13340a0863b069e3f927fdcf5b1ff53fd621384390da63fbe3748f691fe91c9e5858fbf11b225e424c8b05092a2c1c2278b0d0b4614340c58a0102b62c3c30f87271fde3fee7d186349fe33fc45818b0d0a162c2c4bc8fbf11b2062c500815b0bee3f7437a8f550dd23da439e8b0f0c3e3fd43178b070b46124c5824ff9895e3fde7c6862e9feb109c2e184810c7a02ac1d881849fe73b947d284b08e0b144408e86030e0a1d3c31c4ff196163efc46c8499160a1254583844f161a168c2858b0f0c3e1c9c7f785f70c5d3fbe39b873f0dd21ca423f80ed0bc13fb623d86f10c713fae3a3821e9fd305b40ba8161075d3f9e0678ef49fcb186c1d884dd03053f8e1d881829fc304bc77a4fdf89ea18ba7eec50b02163ea22c2c5850b06107a7edc04701053f6637786709faf171431e4f1387c23c4a7eac4f50c713f4e01980828c97192c3a04fd1884e11f27e7c03708392bd61f083df161e2b947c08af49f9b154c30d4fcb8aa616d27e4c4550a0d1cce09887329f8f058457a4fbf893a2c1424b8b07093e2c0c5858fbf16193f16378847a9f87102c25884691f831b8c37d4fbf8b4614342278427161e187c2e1847b0dd61b7c7ad84690c5e102420585f101162c227dec4811f771bc431e4f898a12102c7c484b08bbf11ec2ef8fb98c961cb27acc4371eb211a27dbc12900493ed630f863a9f67168c2f04fb18ab2107a7d7c42709013eb62e384809f57056c0b64fa98bee12ca7d0c54f083d3c4e0e3834a8397072c7894599807a16627c8c44f08f53c9e30d84090aea10da76dc4f50c693b6601d841e9daf17141ea863e9da3071c1a14d018b8611ea672c61f1ee91d1e019803709711cee0988735809a137a20bc41701151cce09580248e63168c395c46908f61c8637486dc82d70da40b5471b834a3b622ddc24f0b751c3e1a88ed086330c647c842cb85963b6a386c1a51e4d1c2e0f38ce4857b0b1415e422383de34020cec19d044507060cd81c08d8f068c76b41c5833607120e1c19b038508960ce8224881b0ff4206447d8a1e11f2259c4a3096512be25184ae896b128c25a463b8a2218ea0bec51302f918f6288863c8c73144431c46418a221902240c50f090111ee287847a88ff143c23f46b98d8e1ae227dc70f09f51c1638787048db71c3c36d40078e6a001a365c7350d9519f639a867c8dc71cac37146998e561a62269c73109a51a36398868c8d571cc435547038e761c0a36fc73b0dbd1aa639d86a88e0f1d1c38346b58e8e1ad234dc7470d351aee35d871a8da31aec36846618e1a1982328c70d0ca11c26399872089f71c2c27d47078e0e13ea381c70909f5134e38184d28e0b1c1426947018e02134a7bfc15b1e97048c0c1463f8a2218fa79dc3691e95104601884109e33067479d4f0b83463c62780c1a51e013c1e0d38f0a9de715c477945d5834a175220dc4030835108620184208bdf12a42f741b7834206da0ebc1a303ad07660d181d88463069411841d5834607520e9c1a303a507460d181d08973129425c44bd894a12f222ec40708b91076201841c883f100c20f442f880a10ba11cc1a5047108ce0d28232846f069411b4235834a08d217ac1a705e90bce0d382f285e3069c1784e25834a3c1a2b5c0251eba04840a5435b92f2041c3ee8b0b1f423dfc46c805b05b6062c5008fa916060224712857b18aa0d6c6868ae50c1e04bc77a84df00a6122c2b5842e9f532c345878b0b09321c9c24a8b050b72168c7288e6906b6174c5728fa787c23d7a7bfcf7f161d3e865858979020e2c3c7bf88d903163e845004f7f8a22127424f8497160a2c0c58384e500c215ec7bf4fa5821205b27d1c39b02e106260ad812f07c206227d0c15b02e2) (ReplayFast.packedGroup 6 0x2292871c5c30bc1253e448818f129d4076284901ca1c314ac0d181a50a62173415850df87660ee451945ab83d216aa81dc50d207510f6270843c9f1313847c4507f877e41fa848c3d921213b5e3018ed686170c4c18550dd8c3e3d9a6f3c45b1bcd3f762718fdca0b3170c82c863ca1b71ca42f250d9884e11ea395c44f0e551cc6227850d0e61435e0b38180a1ab048c0a88f6d12cd434e1cf903aa07f056c81f47eb8fd61fcc43185a711051be62fb86f909651fae86985a30b521faa869c8610b4a1f926e1c7e70fee170c3f54ce9813e375266cccd919d207bc0fc8dc2a1a318b428350cf8bee3fda862c403080e11da713c31b1b5e0be46cd4d918b8602bc6c84e058b92200269dc5c70b86201266ccd3b1c4e0784702470b99b243143858dc103e633da866c1a91b4e097c12250cba19238e412a8e2ca19308f41248e50a18f35846b982431ab1431666c8d0d1bb2078470650c3894e1014304812709bd43061be82f48daf3dec36b85e49fef142c7fb84b286ef071c1ed834a86eb0ddc27c83749fe316047f8463785aa42fa318c63109d618da85fc5a50bc142f685e8ad9015a237a85ec0b5015e234a78ac0950b363c5285dc2a70429145e1f381c70691088e02285168337066c11150b98096020285bc18d147542d619890b38ada074a858c551042600d40db509d841a4272384c7090e2d42be1dc8a38a15b119c58850ab855e15c42e650a988920212853c04b008e0aca582c22916094296525840b1489428e46090a1876e246a83ed07d14a1427e1e88b788b77150c2dd509d8ada426e02581d6a133170c5b5509780a2074284ac3d91789424e5a980af11d942461e283d71679423e0198084a11b012c0ea508b80960742844c56d03a9421e1e283bf0772288a32cc65901414216114809ca1070f445595081877227e283fc3d7079628d283ac04320e941f61e48bc4864b0c940e1507b8b1a089283cc5db0ac615fa14ac045052a41d283bc3c5154941d62b381c4a0e716bc29b5071812a1752837c6e91ed211f4266863aa0db3da431e506b808e035a834c5711e150ca602880de86170c2c1878df8864f0ca42688326a0cf343469d85d91a71028e017840d0d9a028a832c02b0331418e2228f108b5701142d54f15854a08d22d5c5650a2f0a141718f150389145628a85170b55194e3688652a02f172431e4e4590ba216c0124e35861e0bec6e84e2b8b1e16ca6f3c0c91dc5111e223854f006e10826eac4e1202d03fe07f809300492c0e3138b02899f170c6808603099d3696089816c99df358c6ea82611cb5160e2c1861a99b7044c25c4cd999b607d40f481ff19b1336e66d81f903c633ba66dcda519b5372e01980869b4f372c6d38d5b049235326d3c24f1b4d372e6bc8df7048e38ea122c245049609746e742459abe09146a84dc783c607a46eb4da784c2372a6d2c1ef1b7136566ca8da51c8a08f46f34da5848609246e84d959c6a38ac12a8dc686370c6c6d28de9062636526d2c311061e369a18dce771b4a0c6c6f050618aae06d2363c5710d8d417e0d181a10431417601c803d0971416e0b08170a0b313d423d50578e9a1bbc6804a83a0923eac767815b030a04540968a829f8b0f547e25055822a05d27e2c5c9084e113c7e28640817f412405f8ee9a092061c0c2812d1dd1414e05e80c1004901de03b806d004941463108632a09f147c178504d83b20862825c167030941260b181290305411e180832aa08b056c0b750438afe01943288718a083113c23f4fb7825a3eda680c44f084e340281fc0c3030940f662085c716e140ee31085a30c6940e60ae845d0a0d40de17483c9074239e2586cb0d02f940d60ae816ea02f14242059016a06713ec3a0503181be125c06a46598cfe1962817c5a90c6940b68169031205e38bc12e8d56a06308f412982511ab540be12282471ac540b68168dd51a92092c6e2502da05a351c12b8dcaa05b090411f8d4c826703f40994f9f80123e7a815c0392053156c0dd50278016006c08b502581f202ac0be50238b9a0aca810ca730316279280fc101022d407620584b0a0373e347a350198b52102c75c4fe9801608d2359c6b30ea10c761d0831c9fbf01fc1b2900c882b105408a84b89fb3002c0414fc389c23f0a383cf5b0c65118e23187069f8f171431f4f71859217142f14b0f812a0092386c0950e191c462ca8710961b3f642404b0b8c4e0f3c31d4b09880e141a583c5f712f12c160e7802496070f3c7eb4af5838e085a569c58f0a6d28060e3821c92f318847b8472f80161cba1adc555083d0af61ad82bd02263fa246cc165019206023eec5c30c3e3da4572863d01560ec40c347db8c2a054a390c42f09bd0af61ad87211402048c5868b0912f22c14284815b1dea02ac0b681090bee0af425a840b160612545858b07161e168c80c42bd96122c341ad89790e4228043ed87dd118617dc46c8f7f160a142437a86fb1eaa3da437187290e7a2bd456982bd1606102c7ef8b0a857b125458582bd160e168c2e385e08e432c344bc8b0516123fa408485090bee1c84583849516062c2c27085a309663f0c7aa84f50e7a18ba390c5f70a123f1c25a84b3081613045818721093e119c46c8b0b161e02bc80cc61f15ca1cdc3174fc79f8e168c5854fc79eaa1cf431b839b07423f1c0b85017895e))) (q (q (ReplayFast.packedGroup 6 0x63c469849d24562b5a56dd22913f60e9c2868adb1ea62b3c9108f6095b748a44fd81231daa14341d3861f1efe0f8c1b48f3b0212488453d8f5115b6130c37c522b8b72168c7534ed587620ee476a8ad0a44317c42fb9220a453187c15e83a7031e234c24e849f15ae2b5424b8add0a1a168c913cad90c6a192c68052258a16488e2fb859f8df2130c7a842358b3e08d2910d0eb15b5487e404921d824e18241b490fc97b72f6c1e883b718092f6e5de83c517b5437e5e285c31781421e0278132882f17ec20b460ba1be421a176c60b05d94076270901ca2a7167c8a94ff38a123fca32ac02f0ca93f163018fc4950f415454350138a22404a869c50d21a519062668640a4370ef41e28bb0888f111c01b84210ab2186a90cc3db06ee0d2c0e78084a42f42445c883d316b548561af8355171d484e2ad85fca3f70eac8fd52118812022a6a6c25b1a99483e2fb91b2a41b008c0088116a41715440d6520986fa0d2a903c5530bf94816317830d0c69480e30f8634a40318f431f84f909a2133458651ff8c7e133482c51fd8c3e18f28fdc5a50c690f361e68b78a3f316a42364b09894e2c228fbcee70a0d0d9609383650a2d47d61b28376a3e7071c5ac519982c246628f8c2d105ae041a20cc419097144c60659130a3df0b5488151ed8b4a47ae16a85e4a3d3414c07c51e78226054a8f2cd010b86113c21386ed1fda13c426951e3838e08528f0cfef0972106401251df89d211ea88fd11f132a0aec4c04b3b877a2cea83bc3b720ed477601c81b2a3b703e4055847ca1bf0f1486f51d98be212ea8ebc1e720e9475601c9136a3a7109c21c51d180a2075a544c11f07a62a228e7c5550aa6022a8e6c5c7234d33e60a08cf91ef5470621380b52381472e1e68b5aa39314942da51c78a161be28e2c50302e1470e37e8fdca3830f342e38b0ca37f1684863824f04b638b27d6c4271f5946ce1d591b2a303142c8c044c9899205f279cc0531e711c1e3838748a37b0b9c0de8348a377250c496840b126946e68dc82c5058e251a8dcc8f705ba2dca8dbc2c705b22a5228bc517068d4526290802496770f0459d51138b464522165c2cb2226444446651b58b52168c57751b38b4a18c28d8c05101a946be23487270c5d3bf677e8893058e228a805cda50226336c0af815d083200944b3900aa35b1694169911ca357142c7bb51a9858e0fea8a5c4152296443a8d3c5e31f7212028a3c49d228d469616990bea347143431a84f508d14686394873ea33f336c8808113006e054a84fc3d7213d46760c7890aa337063c4a45199875a05ca8cbc555083546168c283fa94fb29f41fd502f8a1a0ea481751958a1a3dda8c9c2d3220546463858106a31f071c10c518d8b3e11728c5c409086d46262d185a711c93cc62028f30a30f0ec41a151858bb611ea8c1c09f0b4e11b28c0c10b0df13c0e30f862117891c6e781871aa2ff113c033512f8a1a44ba341c19b00861a0a8bec1c9043145ee24680f8a2f314140b95177898e405439b514b8e66454218ace8f062a37ca35cc6b912f1434628d914a8a57068c29544078a6614bc20390d0a2eb101c22d8f5ca2e7057c280812721fa40e439d8f5ca2e338ac158516f808e03528b6c34b0686182c17a4423807a108a8b5c595047145a60338748a2cf00e47904f0185423c028b2c0392275458e28e851f0c59458608082f4a2bf10ac250515da0563c44045515b83a2074c02a8f289f6312ec7d884b89b173a4c0bd8d8aa2b311143a3841ea2af169c8aac2d5013e35a28a9c09b047145462148efa9b5b165411b446f83420694138446b88d613a42374cd799ae36b286dd0db0e7d3e862218fa0a29f121c283498d931a12544c8514d8b2a16ca8a5c5250b6545262d48b36a28f125c22e5145815e11f2040c0470101450e4f2840b139d2a96310861f1549335e09d813f19ad04ae1a1834b02560bd28a0ce511d3e176c750513f8c42187c5f2513d8a3e14b42d94dad9b5a04e469150158a26405289dc557037544e62d483ab0c6144de2ad8f20a26b02ac07c513388561242898c0d1004944be310912e960b0adc58282b4a25f0e8c817512d8b52027c236512b902e2064012512980960212893c5750439449608991010e8e052a891c2d905ba233a890c161075a05c288fc2c705a625d286fc3bd076e2e0a843d08721be290a88ec3fb14fa18c288dc5c7222e3ee42f051198b8e445c7dc8fb2a22f171c820511585b20b74447511385960b44083511185b20b4c083510f821e0454012472d8dca1cb265ec1a513d932e664b8cb90bb632f2886ca4f1386408e0c589268a5714ac0d285312045442e0af8170a2131dac0c587b4a20f26f40c58a48a073101425384de8037006c2559038a20b062c49251038b4e1782760c18b125136d673f8db5060e3b02880ccdb1f6243aa87fc15f08b6027287ec1a703460d2287dc4d709520bd41a44e57a1f60fd41f883f91cad43ee87d8e4d07ee3a2287dc3f307da392a86fc3b721bd43e666d8113088a052a034c7490d6e0de2033c4a30a121c0a000c067000201a287bc821103e3d7287ac5c321e718fc3789040a02b055c80a47af824e01f41b281508f5b1eb43d78024a1e31f0c3e28024a1df01d403589eca1db25040c78a6ea1d7044c25d50e987be3b52873c5a30b52282a872c963031e) (ReplayFast.packedGroup 6 0x4986028829d03a13f9e0928fe6a4bf13847f8525d802e007406c5253873a0e9c520522988ae03628fcc4a905e91bfe37a86ff0dd21b1423e91cd82f60fea8e4d139013e3e3c8fc51a987921ae237dc50d09c2102c25786fb1eaa05d4371873d0736468a8adc127069605440a6914f8096423a874c4571eb9435e09181809feb02c48e64ff18212471a7efc4fd01393f5e0ab86b89f8f28fc1748a2e9eaf055c79ac5f70d7137ae088816c9bd30b2c15e82cd859a2abc16a88c8859b0b3416789249ad735a40778d0e9a2335ac0778d109bc7025c06c4de18a1a44b2570cae11bc2288c1da8a109bc30ecc1dd8a128d9b397c73185d71cc1029e36680a69b8b03a40728cc49b5f359c0778d0c9677056c3da87b31dcd2c36092873495c30edc59d40938126056c06b4adb83ae051c79440a388ce028a56cc24f1b892b5e28d91c895ab068c0d282b295a3333c0778d3e959f2d2450a83c9167912162cb848508b92a262e285c9165105fe0bf914e92eb15ec08348d39512234c4ba849d1bd20af2469c8d3093a2a22469cad1159e2b7c4698a8909322b5456e849315c2174c56c82bd077e170c21382dd21ba398c3a683e307d21bbc7fa891495132a2415e4ad1857a2a2424e88d3031e27ec1ee83af15a12a2656d8ad6928b182426f494389c23fda18cc11302e90c566d783190629250618b8de092730c0417b493392660bf41888de2926737ac1828e6c9257109c0578b0c8e3705841c4871a9247456c19a8f34922b048c86b49058b86187c7d9872311e71ba47b48f9111c3133431c48cb824e0d1a45dc51b0ada22862fe861a8eeb0d4c544432b8656248a034c2e900d23e023b9c61f1fad18ae3a4874b0ea21adc35886c506ea46a41934397838e0aca195c943128a0cac1cf90e911760edc1b78f570c120634450894106d23cf479d9173021a0d1446582d906ba0fec35e86bf1bde3d6c49c90d3092624ca1a2c12706ca3f7c03782f50a4e12a42f684df0a0e120c217432b9286251430f90e911760cac47983450e9a1bbc3948941058e17142f085a312661264249892b127202d47d743459eea2502195c91502c2250c4a290e911760f143ba8773068a241439c811f0c061d2c3a886b10d8a06344508941074e0d441fd832d06560b4c16c81bd05ce23844658227075a0dac1cb816f221618a43158f5d1fe201bc10e4345922a43a445d83451f8e049c9294345922a0f6c30490e9117625141e288cb031a228409383691e763cf41a5811106ba073c0428ca1068946a613e83faa2b3497491450e9a2b224548748f53120943a64a08943074e25141df89431ff61d44362874b0d62180c8ac891521d2228408e835906560fec17382c705a623cc47083df044e0eb41c750e9928a0efc4a18ffb0ea21b148ac8915024643a44798351235145664a189451eae04bc1dc894122b21d243a68f5b0dde434c4998ef51f4e1264055849311e624ac49c85c51f5d4566313863d1606170c479915912713d5e48283b3128a3fec3a686ef0e923d6c35b839f0c42250486989330932124c49589390b86109c23d84f71ead497607f81828d73188417483a10d71496e1d3925986a20fea1eec3dd1efd495e092807102a13d267a48f80a4ab409c7cf80d8a4a7063445052519eb6480a927c7471f61493630f8638a497012c2248089211e0534093909ca4930ab42e95247853a15b478552458a9e1082921c335248315cc0eb805509bd48fe009800b0109369e0a48174848b369c1228263049a351a91ec0911e3202e43308694a4771bc480b523987ae133a900c74d240137be7b486e90b8637bc0bd91fea46f168c163911aa1ab3b9473b41638246054486a80f702c6060291ac52705e945660698188a01f053480781528ab343ac66d8559022645640a9494f929e06440c688aaa46748cc16b82db16ad48ce47a82d911d948c61778f370206052a917c6870e1548b62e18deea457025411c4653843e085c02581d8800314fc21980010ca610328fbcf2304ea06ca07fc151029a011c01980fea29306848a48f209d1f00d40dc4e7d812a08c2178c5e905e139de7d2901c9bf3055c08f83c902f9038e020802901c60192365c53f0336103436586848e431c8413c8f0104e11c8601c8f231e4209d428e8095054208e2128c2510e4137a60c888d2864b079419242f785ee37a473e83091ced0bde17b8df905f23a3a17bc2f705fe37ca8a1c15302a2044426c812523ed3f560ad8b089f8f18241b383769bdf1ba47b484d29b2f06fc14c4d4d897217f2677c045050a07123a7c04b040e021a12fcdd31bde07a46dd425d9b2e0c1c6f9418582b60612128c25f04ba09441298d7884bb097c6b4825d19dd097e12f826104aa358a390c7210e9e35241318cee8e9f09646a647219bb6354412b8df68ce73ca4390432d8c060cb2119c59d0465179e2f391630bf913e68a189d889e7129425485fc89e30f0c7e344d3890211fc2668fd481bb037431d874b0e9e134c33984f302f9037627c84f101ba05f2914c123030d489e014853b08ce10cc206522185de0bc400a852703b136be6d48daf062e365a76ac19105792b6e56f8adb11a63b5456e4adb95c2064456d89749dab2b7c2d1850d15c2187c568849f07362b5424b922695a30af456e8adf15c205c40ad816113f62b441f383c5073e)) (q (ReplayFast.packedGroup 6 0x63c1ee82dd15de241c58c8af1250a2ba2577c18f15de281258cc603057a0efc0b088d309e21d4436283511f460fea1eeca0b166e2c845948f7f07ba24544838817076202ac4698603151243ca58bc2bd0932127c24a918911c52be628683a715cf168c30f92030b86280e479873693ff187c28685a3089e170c48288f301e61b7423648dba06640ea46bc7df12f6280c24f82bd15ce235c0c788db13fd2b9e573849f057a125446d8af91627239c588c18f141d2be657788df11ca22ac6f7873721a52bbe16e818f141a24145034ae7893e0af424c8af916462c9446e818f092a281458e812321f21f7458f87370bee46aa501c7df093e0af4471818f1416236e0ad83af02e11f8606183e28fbf0af458888db17662c644bd8b1b057a2c5c58888db0fbe124c58987e10d7a0b740918f7f1dea0ec405583a707f60d3c1a88f4d15ce04347a98fa715de234a3f0cf6915ca437405780b115ce4a1c50147df857a25ec58888db0fbe1f842508b7f1767063c5014b1192f62c5c58c8b1b0c3e0af43ef87e1093a230c24b8b1114062c4c2d183c50b8618f4479874d0e461bbc2f0904122222bde0558bb292f73b5458b8ed512f60af49448ed515ee12745884af79daa0af458c85a32516125c5898af711a6171c16385e10e461ba47b48f91099a493458d4af79daa46b4501928b16320af47ce818915ee2b9c86987371ed2437458d51ad9daa46b44bd528b9daa25ec15e92898322236a941c0d31f353b569418ed5093225f415e849f092a22444bf82dd130624144c24ed5a506125424f8499057a3b548c4c8e511ba462446f850d11ce187c2e188f30e461cdc87183f724054a1e7d388d2a50b2bac4828af2a5070af44c0849f0322238a789c12f0c123c4a940d05d20513c760d181a1042d19ce78e867287230e441cc4e119b760c0c70852718a1649c293fc12502a149f66828cf103ba337a932c10902e9385e046926484fb393413e8e16a4f3168c74a52739c3207d4704527189c212ca936c033022d107601d841ca35b063415e51858c06047c1de839d0c4e1f2e17487ca8cdf06344c04643851e011433780b70cc21a22207c56503da01141478642806300c4207515d875e05842c846f98862020a35cc6b91ea61be235cceff02b6219c432849f092e305c617842702da1be4304812f1f4e3bd47b68b670ba602ac07b910f058e171c64c91a7186a19cc2ba857b0d72087455e4d9580fa2e3237cc86510ce056c5d191ad186a3e5c05f83b11dfe05c41cd86f913b20d6424f8497182e3ec461c8c3b185e042488791851f3a44841be837f16ce174c59285b922ba171c15d85a51b2a4474703c3051c0d461605d842709ca0ec41cd811d06b20ebc1f1822901f23b8c02c844d0b0a33e433186670dd21b048c252518bb60fea8d6c6f913b2056c2718c3b02e20e6c8d68bd30c4246028d6c15b02e20e6c61d8c390df227641ac8f9d22422d9c59283bb057617dc93646f982b6494461c8c3b093e305c6d28c350a1613848d68bd3073e18840b681090df146b661d9121164a0e9c1a885f7235949b62d2911ca4a30ec41de8f7f14c947d60c789368d7330ec5e9850b10ce21942fb8b070e821bf47ee89d906d22e8c1d986b902ae49d453251b5824e47d2896c191126d3ef6880841c9c07109c5cf4deb9fa605b240cc81920390626061818899773edc26f4bb5813e16a42354bb380fa03e25d6c635174f3d3c31e4b9f8b923ef25cac44f22592e361b5815096ff048c77a815b1fce03249394b43888e11da577c6090ee617143a6869d0e520a642f181bd0aea0d24783861a953b056c2538fd50702101a4d2c5d90bba32ea483c3df1e89206637a86e92009205e5d98819102e241c6f58a9d171a06444d28123176a0dac30f83a71e9a0544084811300fe2eb45ca8a2f8a16138437c4819902e241c5c6818f145d205e5c68e03134a205c0c68a2e902f49c45bf8161093a2e7c7d28b8d1c06269440c881724e22dfc1af912115de3e745a182bb092e2e9c1d4849f172a058428691b5089e3f0c5d68f97017e0ec41fd8bb524a21afa80cc5f10c61380e40c927116fe058440b8da5175a37ac54e807d171a3ffc7fe8111021a28bc8f48b430782127c890849d172a107457785b907d240645cf4deba4da241c9388b7f02c249e44d28da5175a076c24f9121093a37ac5ca841d15de16e45cf81b3081616a40d58e02a4f349b44838bb524f2125c5d35279971a49c45bf926d120e49e45178f9d16860afc1b1861f0786405c3a886c507f60ea48908aeea4f306345c6526d971a0b5c9388b7f0322063c4d28a2f1e8a2ed41d883df0c3e0e9c1ae926d16860fec35e86bf1ed23d6c80b8f6b174e14342498b9ea4db17c42fb926ca4e32e3493c89a506be49c293ccbb50a220dbc5c68817103249d45178157031e241c24e8497173e2e9c286844f24f22eb493dd0eb0c2a156293cc62124ef128c8198b06a4eb056c0918ef51efe0f8c06380cd24e73d740b65271971a0e7c3108817103206340c88a2f120e056c77f849f093a125c5ca8b9f174e05b4272850d02121be45d6910f1eda02ec08c80f900b2050433286691eb61b648ca872723a549be7d48150a4db43ac5d6526b891a174a934d1c508ed45660919158a4cf069c0d18342a4cb03bc05046438c860712931c5c70531) (ReplayFast.packedGroup 6 0x187c3b89121093a1e243f587e50b86370c8178d588fcb148400881bb1d0e381c765478fa1ba1d343948771031a1e7c89085c316450e3628583a71b29059e1c6816700ce1f943c78831122a21ea3c7cb390fca2cd43b889150ffa1e3c0c887a08f1f170c0c8878f077e44844bd878b0e4646923fec1910f3d1f9659a80670ee21d943b187810f0e1dec86e874d0e52170c89091a50ebd0e360b38b3500ce1dc43b588251016210c42387bb0c3a212c57385c30e9a1ca4147c63722420af20b3c167109612743b88839166a2ce43dd849f10163e7430e88351f8a1ff20b3c0670ee2059c147845f166a2ce43dd9121093e3e7430e87eb071a23cc39187e5102e20047e288548fcb438c8c982c711a50e362e18e04851f127459a882910c2218c598874d0e52170c24e91a522421f920b3c167093a219a0b3c45f00ce1dc429785290a42006441888110642221c2e68f9d03b2222c2d988051a76168c16383bb223638a4761828f02ce0e347204bb38daa474a598c86721ba203a591d1a50f152b9e2e186030c712b7e1df905892f315ec7bd4915803e006448a890701b12506108916691b71884287844f11b521ee0c887a88f1314bc290849d0b651d5e3ab818f0f1121e606190d690df12e4815808a90d7055c8e0484f85d239d218dc5fd04bb2ecc18d82fd060a09723f0cecf0fc23bd2122d0cd04891eb65918dd71b9a09046a7479985ee1e644a089328f330bdc186893280cf1e641b787710a5e14a4290806721861eb43b5849d1072210c2d988470b462ce442585cd0f6a0f941e885c31d851eb61b787ad108e1884861880b015e37e442186411095019e3cc806706de1eb659c87b480cf1e643b880670f5920562e1828c80cf113c0ab850f0f2a211c0c5876b00ce1bac421849f106a340442540678a1a18842018f5b00ce20fc04585f112f11eb63cc87ad03161e523d6c839093a1daa320c6750ea219c437785c307a21904240479990de1e643d087ad0f32430c40e47ad8f3221ac3d68157076e21bc3b883210f422054227850f0806336c43d8cd5111645a4427481590c612740c787808f3321ac3d6886f0ee2205443c8799031e12743ab4879873e14343cf8ae70f51205643587ad0ee221e41cf90c30806336c40a88171042142c0c78ae70ec61274407487990d61eb43b8887902ae0edc0c7840319b62b7c598832a95bf127456f886690f318840ab850f089e143443c84a300ce40543a4873721ba434c4434879873e100c66d850d10fe2b9c43c4d958bee3d826acc77b093a218266ac6270c42222a59cc4a702b6101a3dec35705b20fea3d6c86f0f12008c0088019003e430c3d683b306de43c41cf8b390f7a006400f8011004643c428587c10f5a1dc4201852f094e14a43e485cd07ca101c2e18f611d763aa425681691b6d2cc62858f3490e70ee4415486f8ee221bc1cf886b10e606440c6875b0f8212743db88758a1a2b9a439c18d0f9121ae299836f0a5e21aa437c36f0a5e14cc0c687c510d718b47ea484f9f0220ac40b483d86ce3c4a415c6270b8618f2408cb3510411f9e17483b31cdd1dc63b888748f77058458447718ee221ca3cdc60920711dc63b8879b107a1eec41e881107520e7c3f3912110552046408886b0a16480c43785a10b46213a42cc4e3074e4602408c61f107a100c04585f1074e204431986310a1a1684427d0c510b120463b8879b107a1eee39b8f6921ba20443048b31031a1eea3b8c875107a33543dd83c5080614bc29090c31022336c435818f0ee2127c24e884f10b221bc270840b10e616cc39c85a30e923ae47f98d4b82c20f9266ac12320723354304881099ab048c81c840319aa21ac306808a99ab21d441e83bf024621cc81c85ff1f6a1d247ad85f70a1621d47b5883c82cf059c5844bb38636389c17d83031be52dfe1098e8e9673100c66d4b358c122cc609790389657042479d4b239646094c1238e309647359411e8d5c963730142e38b5a8e630edc5f246e18b223de2018c53d086600c2236c4e30b461434227842708163f0c23486e11f0604e421c428d884e102c398427f8b461434227827f08fe1bac37486df0e4611b407985e084ff168c28680e501da3ecc396846c84fb09f4146827f1c112c666b08d4b047a356258bd25502d92bfe20e816c95e3413c790413b827636a409f8cd4827704ec09c8d1a95df048c6ca4adf8c4e0e7403446238796180c3114a0d8e9a1bbc80249839f36034c46f48e58b863df246bc3bd078a2bca3f9c8e7032226123f8c18f11cd1fbe21883dc8fdb077c72746258912174a311cf810e961ac408ec11d05d23dca2bbd00b233d14662bb8519057915de1ee849d166a2c8c15e849716722cac46b85c31a02133c37586ef15e23b943a6863d0c4e2bfc7a98161141a39dc598818d1b4a260a28cc8e50fe21fcc3f687ef0322063c1ee8983141a10c459c8b3516fe048c46b82dd1656128477a8aef084e170c4bd845f01562b7c7fa8723173e15dc2bc85e10c46189428c48d791ae0ee457f4aef91ca1fcc3f78fa70322260c483927492f73da437485c323fd235e59c82bd078a0efc5068f5315e11f7e03f8b8c87bb1f7c24c897b11ae0af458b818f092a0f7416e8aef164a2cb45078915120e02ac469911916712bbe24c82bd162e063c24a83dd16323d4c5774b19857a)))) (q (q (q (ReplayFast.packedGroup 6 0x31ec0a781350416320c01881ff04de316c64280f1000232041b586868003119c000420b800a31ac3f5813d18f6314c1058c76829f001463587eb027a31ec6298c77029e082e2a88617042206e46448f0d0d0e459c0138c5b047609bc6408c6701e2321423384110da21974054414f800a31ac3f58c5318ee320c0ff8c5b01e200c411d826f190a14ec2ee814f190210cc91384670d9e1c7c38c85150afd053e0028c6b094a12ac2118f0f007a045c24d8c671146042c1954031990600146358c5309aa1664640844b0866053c3db9165191200c4633414f9902316c63b84fd190a11dc12d90ac8063314c0028c6b027a31ec2cc8c81086631dc0ff84a5095a00c455a8b150d92081434b8bed18e60aec0cd413d98b6098c6418c53000a31ac3f5834f0416319c09e84d9029e31dc25280f105f6108c787859904de126c64285dd11450bee63b8c5301e2098c641800518d60d3c1058c67027a07ec640800108ce321418987b71911098e629800518d60d3c1058c67027a13640a78c7703f6098c1048c5b0fd6001463584fd1e1a1a1c1378c8108ee3214233896c84c70d3c3f5826305f631e2131c4a90956135c26c82f524120bca0dcc2110371082e25284ab09b200e40a8811683af156c30d40eb8aca33ba002c26318f6001440387fc800b314c0758c83000a20140d4880f04e50016629802b18ee07cc2a486810ca2196c402823b18b603c40328005014103ae63b802b03e6152434086510cf61a5c1318c7b0a0213fc18480eb18c61a84643881118e6082c2b6805103ae0cc41978c7f073219f424f8c5b01e2232446883b9118d19f663b80f50cf91a860f9802b0a921a0432880eb18c6098c63d86a118e6010c07a80648d43082c0fb4309886231dc07a8c7704c631ec33e8c870ad20c2440081a70c2e31e41828c8886130c24402467d805607cc2a4867d0d4219ec34b88050476098c63d881118e6082c2b6881d190a1764171827b05163c2c631481d8a96161a408c28723ad203e25284310866320423a91968a93201411d826318f606642a485411912185c6414807894a12ac0a4926c8d9710cc365480584c631ec40286151911201663b880504a6316a402cc7704c631ec25484ab0c32320c0fa810706ce0bcc1828c78900312a4253854b15a51ff6280816c81d7010407580648fdb135c30d4309835209ca131c4a906120c3c18882f918fa319c6448c7904c6458463f87b7190a316c13083ad07e20af23f5c50102e1098e25484ab218102e63448661017108fe11f8d78849b1fac1318d57049a358a131c263049e38ba3f5cd691c66092c72d47e5a37e431c1208e3884ab46fc728423d847a094c12d82411b9d08f612a8d51047a357a12ac24304aa351a3ecc25304b631c23e2cf1123aa022a3e0c4e31fed1ede2a984f28f63146c28e85ce8f3313841d391c68e8b1294283448f89c21d1218ac351102d0c3626a848f0a0d0c2e18a830d061636641888db285ef1e6449982f68f3324e43cc430d862a0c2c184830d1b351a462c682910d211eae30483e88d2341d434882248f532c643d48dd3048237223d4c253048e38b23d0c51911c6168c46e479f89ba490a149c29324791e465708ace8d9700b43654001805a0002397c2c90e5d1e3e2868b948c530d448c24385895618a200fc01f07091c4613587108e9f00d43a7478b841642d23b9c4970021026e04d918c846b026c11a477195aa2c123b2c51123c91d8e2728cf88e5f02c488c462989b243ea2a2c5091f850e1600e872e85db142c58342ab878a427a12fc6390de23eba100c62905d907de1559068820b0e140828f0683db079c0f2927c83d707ac0f6820103fa07ec67b41ed83d633c470481ff1c3107ae0f581ed03ce07a469041ed83d634140f78e4e83d707940f681eb1a1907c60f8854504be07940f68dd883e31d8c93981f103ee38323b1cdbb1b7207f46e0454583ba078c3f6452f8a0e13640c14529836a06cc28e800b046d133e2a2906488db0a94838440787861dca147c2291dc5059e253840680cf019c1f883f91cc1019e72883f31d29008e2e483c30c7d00460b3806700221ec43b887b50f821f242e187bb0c3a1f14011849d22421edc3d588f30e6e40ba011c01102ce019c3d887710f921f143e087b50eb60b7448287b7224214bc29085b521890046008884b004600443b888471086170c236876b015e2b94391828e88db11b4861849f093a202c41a9239107111b62e1861f080611b441f808b0be212748908839057a23cc39b913888db1e5424f849d106a11b441c40238022019c41240118046004486187a88047008c00890c3031a1e7a011c01121861e3c3b880670022430c1e285c30c3e18f43a68729234a06343c891210f15004603387710022008c00f8019099e201c8958821078a170c40e861f0c7a1d247ad818f0ec6448424e87d9205e203a267c0670ee214a441883bd031e1d9424f882d093a209c26788288f03170c31f45298a52222c3b887bb0c3a3d8c441874d0b861ca40c787812242127428c919310c51e3e0c687a08a530ef4294878f0f5306343d4478f8f7618742018cdb110e21fc28585f7074e0d4431987430d8a0fec16991210fed14a629980230f1e0bcc0c7840319b643743a48f5b0a521e261c6832a8a5314bc29485cd0a4214cc2018cdb0bfa) (ReplayFast.packedGroup 6 0x6ac1678dd28203049c76881c722da0d2c0808f948b13136c33d423d847a16223aec035040e06ca38fd13b04ab1f9412a47199d023a5417e8ec48e13163c38e45898b121c241308ad88e1335241248d568da3432c6e482431be10c3e368830f1b420c0c721430f861e0be46cf46d19ba638d46c946cf84b637c2364c03503651a868648e2c8d07113c2a2467d9e52423233dc0c91dc1197629185350bf9193639185e08b9700e48b0851f1e4116ee0588b9e8b5b056c7cb458d8246052a2c4c23d1bb638cc1238d6887a70d443f3427d9d22393471b8e951d2635c413e85dd0b750f365708791079a0f1c1e98a34879b0f34512457d8afa16246e6824f1a9d162613082491ab915f66bd8dfd048e38f2188c57d0622392417c8dde86230c4417e8dd08afb39546e983051c8515de26b859714fd15360458ed9097515262d186308a8f0a94023848d01ee025406c45418a820f0c1e28a168a832d7c1e08a5a8a7b1234250406380c6193483a41998a8207e40cc42918b1a0a44112453b80521a0a28ac33309bd07de10481f689ff155c13781ac86170a7407c42f78616458417b41e583ca33ca209c67306990e661aa8398863b0d5418e44118a9e15340454357a43a206a1a2c53b0b1215f438485ca83cb079470e42f18d6a1af20f2c1f91b79060e25591f882d710440f2816b03060f7424e80e10a32184c30a927b05e215247ff902b06890bc628c84ff0a8d07960c183dd08620d5c0c181e516023e745078519093a2c94889816b0be22bcc46b82f1074e0f861a8911c85e3060c59b816b22220dac03e8fff2056184c10f41e582d6060c3b981e50a3212742dc85f106de0e7c82887410dfa0bc41f08b25166e444c888836b15de1ebc1f2806687c3060c1ee849d02d617c428c8f6107c2104440b8aed22224a041b58613068910460c183dd08620d5e33d8f3a85e305ac2f88519073e060c3b981e520a21d0c362873f0e521d0437e83dd093a0bc41dc8f6107f60d5c1f08aed165e2c7c2d185e50f5e25d21f0d271091e042479d8ae886af0d3c0c1816b2502184c1a2835d020d0d1603e821e85e30e7c1b785b9164a2cdc2d183af1cb507961ee8431093a1464285850d0fc62c7c30a85768307060c0f28127243a0da43cd83e1162507960b586150306239c0f28b10830714640c1810706d60bc43ae875f068a235429e8fef0cf90d16190883d0a2a3cea178c183020e0bc441e83451e750bc60c1810706d607941ab82f1031e19721abc18f13f90bc628c83bf1ff61d44362925a83cb0f740b585190246241c7678f4d1fca0bc427f82ad01a610420c1c1db02d6060c0898cdb24f618540a68153006e104c02480848307060c0ed8de9165e076c0b581e507ba184c30a8aed0af60d5c727418383b637a40b5818303ca23540c786a083cb0f7421886150c263cec79e8f17211e073c0f241838a32142c0ed8de902d617c41908357077e3fec7b0874907363b941ee927102123eac0b7861502c21b220b5c51902d616b487581830f12239a0c1d0eb0306041c1ee8519093a125c3678b25166e2cb459985a30a1a15ec213844f09c2102c7ac46cfa1d605ac0c185190a930efc7fd87510d8a041c1ab86cf22221522367c3a707f5185e2d18b1c8b5b060c08383dd00be063c8f8816b06ae146487585ad074e0ebc6838e4b0292411430b46c987ca39322d6c907141e0e34504416b8b5a063c0c185ad23e2038408386a1024e487430483690f36186c1f0816b06d2182479d8f3d093242c4847924b161a31d464681df18d905ae50580e123e214642dc8a050b46325c0b543e187c24562350c9fd0246241c5718af3102e0f7428c857b0d022ba42498aeb0fba2392340c5a321b6434a2d6c1830a3216b408883dd086213fc093860906d23cf430d867b243205ac92583848cf718241b48f3d22e6049c3cd921d021a2a047a1849712ce0ebc117809d07b613f4339834a8b5b12ec2a3c5191e760f74579881715da235424e849715d22054575418386d6060c2a385ad0cf61a040c78f3b11a91a0679d89fc8cf70dac2a385ad1fde19ec3ae875f0cfb054c03c89ec8cf7151c0c1818f0976146430bc617141d197650582dd1155151e0c185190a2a151c29e851902262c4430bc38d031e28222a4c38d165d151e1b5877300fa3f8c2c1807d02a2048408881bb042a068c8f4453d91ce044c3c4451587ba14641a284ff82122bcc30f81130f322bb21a2c36b024e18240e391b50692040479e860906d645cc1a2418386d61464091883d171a01bc091814d120e056c0c08183055a031c06980111e6e10443eb8f5c88230e9c1d7835108222bec7468afd0b862c02208c351073e0e661748e6c864b2cbc59385c316650c8e1508e7c86270eec1df8b74861311147e742fb81ce0a2c1714031850e00c2140c28103ea07cc62c428198a207fc6374263894a110c78740eb83d203aa105c2830649079610b81f1020d070e2469248829f158c29e81fd0a8d04f6103908c80630794191856703850016140907a80030014635800116fe00146358001006a31dc27e84a9094a12ac64180311902316c09e8c89029e201c1078c671e4612b4642847708ce2ae40f4830718e631e419782f2829f001463587ed027b12a42529212806312940028c6b1e1e1114000c7eb18ee00146358c53027a)) (q (ReplayFast.packedGroup 6 0x33562869202998b2e7444c4c89948e168c5274c8585ae2b2a641d0af14c91cc66428c830e62303a643cc81182131fe63f8bfd076e2f4a642ca4d14ee0ee451f4c83878a0f445e04c8187a20f145e14c7f878a0f445dd4c7d8b4a16a461c4c7b88ea022a63cc475097131de28f8f3e98eb16743164c73a14a291a470c44f0b862382638c627049a1d243f54c6f96020d22470c5110e061bac3a488e108f531ae631832a98cf473c2da4c638c3e138a367c2530d9d316e0eb81ac8b6f08ec2db4c599e9e3fea629cc5313ce16a44ea4c538b4a169c4eb4c519aa20c146b64c35986a16942d38bfa986b30342d48bf8986726ec40089bc8b6f094481691cf0b6d30c62d386828eeb180c76b86b30ee91bc668086f10fd530ae5e88bc924722f62609ceef056110462a684110c352fde2fb8258979b170c8204b9d972a2324030891c972b017402d8aa697072e0c2e285c316a52e0e60085c916ad2da686f8bbc96c30f545a44b5f87aa3a5a402c4e50c0620125a3c3cf156920162e1842710092ce61618d96966b17dc6034b31a476445a591c5a3137527ee4fd83c3141d2c7e45682c711790d6e1ad8278963b108423b4b1987860ee45094b15838e449a162c2c515252c4e16882d312912c465768949058a2dd2278c2c709e20f0c7c2454f81161534788854f04312c1e02e805f12e501a63138068890b13f424247cb829245ca3cfc4d90f3d06660158198803f004c00f43c987921f2a45dc527117518ae1e3862a8e3714348e440dd8a220372320c6270c810836106924a8c870eb438d4069879601a2048c0910c85138e2719180960b1afc1fd4b018932124c3394afd975212545cb487b85ba21ea57dc9b7076e2592506c18d14f1237646e8b77076a2f9a437c59910dd008e2e48a0d00451c9e39389ee9073172441c4af78916137a579d05d04e52bbe2278fd08e4f131c31d468d8e4e1522101c2d90c4e0ee41fd86bd0d821ad43468379237a080a576c2dd058e23e2572ceeb072214da571c1c704352b8622b908492730df479b4933926624e45104ad9801210ba56ac35114612b4e1e18a1e92cf259c8f44acf85ba0b145b64ab98c0e29fc7758fc88adf15dc777856f09bd297e1dc905710550d1e30484a514be0d1a46ec3c311b92ad62e48a0d202d2a0625291cf0b25297e1a68367124516d62c885b4942f170c40c4a118022414a4f7c50f200d24ce1e1893293a7274c5c183b5168d274e1dd83b3169d25e648583bb11f125d62e38d8e92db0f0c1638ed712d30d447c2493987820eec5194933877e424450848cb8c12232a48ac35d1ca523a64a38a7516e602b46278c430ba6036c2e48d8e8c9b170c4bd864c91cb437420388e891bb0ee45a648d79e921ef21c7c2e704420e3a463ca7514c627dc21e8a5891571e044ef443d8af610f2445c5b120e5220e2138f8890ff0d741a889ee90f70b1450e48678be24142431cc8b10c30be4636485d9a2607bc707485b97b22f2440c8bd090ab15ec2f1483f91b2033c012483981623eba396d1ef0e5a460a41ac5e10e461c943748f5b1db611fa416cf4f16051f7e41687df187a17145b4482da07a312a3efc5c90b862db23d7d1a10c6d097e2e1825e85e30ecc1ce82e907f60bc41bc464990fe21f401245f5816a3eb20ebc55103ad13be2fa864882c70f440ab8627105903265fb8c33186a058c5ce90dd0ea21b141df80c909de274a064cc310f5e297c6198123074e03243de87df157120c62f88f76905b0e8403447af97ee30c461a83c50f5e2e740c6818f13a60cac61983a7093e437424b8c130e9a1d4461586ef0d8a170c21387bd09022bdc55c47af82c630ca0c4c18f0655058e0c4816316c1062641689d303120cac0c78fa714bd06260c48a5f0f5e127c61884971572304c61582d90af6170c6f78f7c905b06440c6832b0312297a277cc3109de1c160c8832a89df125c61585c309de063452f41638e0a058c4e9470583220634195870514bd058e30f8c31058e17140b18a5f031e0cac24f8497182630ac213880e82c70e9c0b1470589de171461844ef90ba216c27788c313a513be24b8c2b093e304c21387050e9a1bbc30f84e509dd1c1630f90dd0c7a2e741d88f5e89df11ec24084ef01561c1477a812f1739058e30f88310c7a1d447c3834f10ba216c0b180c9065620b424a8c2a90630ec41dc8f451799032642e885b11863f942508fab0192033c08681111c8920b624c81911862274c16e818f14be048c3ee86bd074e3b3c3ef83b115720d741fd4829854e3c2a413c27904e2473c8a64341867e0d043394821a0ba3faa40dc3350ce518be30f8603023e0f5c7b187490e963d6c358862f0c6a4814823480f87b202d45cf48059fda13bc38248018b86187c28685a3089e23cc36e8737235d1fae1e8882a8fcf139403089788fcb1f8c62385c716ed1f8e2e290988f8b026c28344d5a0ba1f1489b84ba861b014c26a8507061a378a3ebc4932452141a3cdc1f103d600d479147998f320d7c1a889688f332a641aa896a8f2338446ce4303877e0d446d58ded060639ba368c00f002e0d9c90e8086891f010c2b2904284b31424247424d8a1e45fa121ccc51aa607bc6b3423f849a090c12c8241047d09661218e3b04ae357a121c25904b6090c6ad46a18da21a823c4d0011dd11a863508dd28ebf) (ReplayFast.packedGroup 6 0x4340888123171a3f947df815b1e7a0afc4968ffd10f2125c0d181a10fa61f9466c492d81560ec41a7839b22460fec35e922d10e20f8c84b83ad11ba4774688870b0b8a2a52438d00101a621c215fc58d021a04440918b8d1fca2204564883f1186400415f8c43128e2dcc2e48d10907b200c79e839b023e20f453c8bb7077a0d444968161075a146416983fb0d7e063c4a5849d093e369461d8c2921aa3132496cf3d176e29e41de83e524622f9c1e982e906d6186473f818f159a252c2bd849f185120f679e839b12c605841d685190f020d3c0a9810902262b5448c849d093e125c1a88baf17422e5c6188ba88f0323dc169878107f6127424f84971b4a20f247bc3bf078a28c241ec6bf11ee170c6168c1b21aa30fa3c0c2d30f0222fc51883bf07f61af435f8f6912f61b7c7b38a6b09d613d4249918314c51e0616983c507f61af435f8f69107a180c3c0818f127a124c24a8935125a369486a832a92c73cf430583e524621c04378851292330d4441ec18f12111bc624e849f092e1bc43148c2a8de32e045d48ba10de22e5a380ca411462235c1e9836b13ed144e0c789190c52242208fca75189e205c289811f0c0618a45f18161031e251c24e849f1b4a125c61b8c251892310c21384a309c21c02401c83d12c6200c0118f5306be0eb428c82d30736064446e849f092e3e7424e87e514be2edc6148b7718760eec5e683fa94bf0b4c47b83fb077e0f0c5a248f78d7a1b0c3748f690e52464c6168c151742109c56f48dd9ea6252c484896d077e23dc1fd8f9b0d7a02ac069922d1279008e6278e271ea6205c301849f092e3e7424e8c2518862dcc0118c369007258c41e8a5f02b60e6c0b38e39093e125c24e88dd10062d946148c3b16ba2f366238b6f889e109c35e8b6b8dd2476a5b2c15b02ce38e424f8497093a200c46e839b179a1af45aec35f07f5200e77f815b058e05b407c8109018602ec5ae8b6b10061f945b2910f10322dba5e6cf691c6a2f645818f81179938e60c8894b1bf324646fc87510d8a0d7c71c4df996063e046fc4e3987720e6c1fd91b91f4e188c48448dd876240fc46e4e358dd23da44398bc91a022f425e6cb6b1f4e2ea252fc963107a2f8c62783b90c4e06444a3849f092e12746128c43186e2ad45b98a0d818603e24b1c83d1156297c50683ad0a320b4c0c68191117e127c24e849714b2298c53585a78b4e258a52fc83d141a20f445581911bb2127c24e849712e306345208a5914c6297c53548ab831a29d241ec39b13ce27ac14c83ad0a320b4c41e8f53134e180c1a883bf12da0fec4cb86bd1f363da406988aa907b279c28c82d3107a275c62990e5093e125c4e689df12c734047dc90e2907b1274872429993d6279c1cd89b512c638d44eb8e390e9a1bbc14c88a5093e125c4e68d0113bd0a664f389b50736258c71c87510d8a1d3434e86ef1c6a275c1dc82dd07f60d3c4da83b906ba0d444b889a7107a182409789971dea17140558bcd0532277c0de848b070a137a71ccf811606269c7d389969c6b258c31383b9093a126424988a5139a277c16e897b084e1af42dd83fb132e3e9c719c351134d258e4b190e5093e12744e689d7092e1bc44ef4e2f831a28e2714c18d032222f2380d0d50e01373e0c88dce9c4f06444a34e1d831e255270cc66b028138461e8890c9c1f187c9114e0d9eb60bb2325c64b15dd381e227871a9c0b06446fec32b123618842714df992123e9c47b4df581923d6c8174df3832223026f8c19112bd378e28680c89bb3063445f4dd3929606444f54dd1832243926e7c8bf031a22926e6c9c51987062c5284cc18322063c4a64249998233341248cc2918b292452885c9142919165838ab68057023c0154337918a23342e288d0838b19140e24335866a0cda56dc04b15b5372610380f88207040c1774dc3806a3c826a5c15b1a9537060098fd8801b00341774dbd809a3bea6ddc04d0921015602a90b29b7315c414f8f2a9b6f0824224803522510156844805700a936ce47a893b0b9225226d4c569091a3bc239ac0490e69350e01a91369a57169455842c5858a350c0748cc8836706d40d9851d1fd1015602a89448bab416c88585d499a703f40a28116858b03940778cd283cb079416281e303de3382162cdf51a56078470e42c1858a0afc91982c112490b1646682c5155d36860c589c0803f007c8cc82389b3f16649344d9d9f6e3bd26cdc5331a99366601a90b881531ccc1a440a58cae000e05280030151365e04a8d6d81ae35b478f43c9823e0f2232cc0950cb103c60788d789b2b057408b4d93810a2c340444d6d809e035a6b4c81706aa27023c5c29b0f15357621884a0883f10c420f4659853a46c20ccc0471ab900ae01586590331028e2a180a29acf110c7884337866e137a206c23b0b31029e01780a70819357e01c81748173023407580450171357607b80849ab708ec2dc4b1f8ada3e2a15fc2bf246527ee46983c113f521ee43d8b1e9ab31234804459d8b3a48aa6abc8991372017c4b540ad9aae424c05680b51241355e4598a49016228526a8cd51032234ea6a9c15700d13546689832b081622d26a7ca6514e6102c52d4d498b2a454c04c82389a8f055c46d4d3b92b6257c20589589a2722dc0c8895a99f326ec0c5891e99ef21640644cf3877222c2678c3c52141))) (q (q (ReplayFast.packedGroup 6 0x132e249815b02ce0e6c26583b90b120b742ff896921b917fe16e83b90c3e217c86986810e6e1d0c2ba8f690d8a2c0c7da863d07f606444c385ff0b7a0d3c1ae87990f1a034c77a821f09b2136c0d7867b197516262c490dd0c461d24477889c8b130ee424a815b0c3e0e6c3b089011006434c39b816d1ed2045431e88e50b7a034c77a85891b39132e26587ff0b46335439b8f6921ba06444cd47ff832226ba265c8fb1222437423fc5a30ffe1d22112c15b044a18240978fa71ebe06041d880ab099620e42508431107a0b7423f819111d523be7ad90d291d7263447589d0907b20f449888f111d720b4869483d90ea11fc16388ee907312640b685251df64952292c053061a10bc29285270c59132e30f84cb0af206443eec91310ea2442265c49909961f740c889b08fbb170c31e874d03221bbc4d688391311132e489890f1c0623aa112c15b02ce1f741dc822521ba180c311835100d21d2c3a886b10d8a3b4c1fd84cb05ba227a112c225090220f4433c87510bf06444d04481920621d448042258772056c30f849902da042449a8481044a20f60c889a2844b0b742e188730e9a06443778225133d12061dc832b12061d8447f81150b8621cc21387490e9a1adc377847b090213dc22680ab06f636741108ee28fbb187c3ee90dd077e0d443a886c507f60b7444b8913100a21d4487849912211f764cd819111f511fe1dc85c310e61f743a686bd0e461cdc37783fb0bc611fc1a7857509d2219c30d42eb8de6068c1cd82eb1e7a1f6c918860b07ca20f424e849f092e21b449e816310bd24f649e90d310ea26563a08ba51726258e37e8bf6927b2e6c06488731e9e0bb2436c853071a2f5443a80c890a72dec43a8b7c907b0bac0d18f3d07ca182c91887db0de60e6c21b883d10be28b442982ed0bee12542498741144e28a437e825890bf235c1c683d306d627d2429ca2b145a25ec39b82ec907b288c1c68a3c886f0e6c3498495092610dc0b1818f10070cac47f89010a16383c2fb87558b461c4e08486fa8d2710dc0b18693031e240a349c873031e1d24706832a886f063c195838d11f50bae37981a3075e187c1cd82eb0ee6127c24e84970c020ee4389875310b20d7c34990d310ea1cdc3a087430f7229545338f690db61b142728b031f6a18f41fd8a19099a176c07c8437017a0304204910f09711a4e52e869314a51d4e4ae887512b51c4e1dc818d02ae1c4c86987370cda3da47da84d120491c4e4e889c70d27170c43984270e9a1bbc89a84808c0315e40c685bf947621d451c45799362114643a89ae85d708ec0d1861f0736114423c8495092620f41dc82931a26434c39b87431ed21b1486e8b031f6a17fc175885906be06441fd88af115a0cac16c88a906ce114e0e3880308210bae86987430d8a22344a9895105ba0fec340834f06ba15d45008cc085270ee430f818d02ae063c3a987551136227486987370e8219b435a8f690db60de41bd8fb50c7a0bac26884c3099a18042df817d1e320a4c34980410e2615e421d4451873620f41dc80b308a20d7c3118191115e22e443a85c310e6344c3a5874d0ea212647c186ef0d8a22d41fd84e50fce109c43d88a908f60d9c0e3844d042a08741378575231611da228c88d12ba0b7443a85c310e6344c3a684990dde2564112cdc51f5d02ce1dc823b0c3e06340b18157031e227c44a88750b8621cc6f7889d0e921d3435e873709321adc377889b06f20dec2fa8427112611ec24084e908a2114c0599051044a0bf4349869507f6191c32d82d9222a07040018367038e355241ec83d031a0644458483d9c3a225a3ffcf5b19a91bce0d186f31e7a205c3ed879d024616347df8f7f1fca2e34088810d0c320f8c15380cd018e0e3456191490e151e761c6879c8fb743ac08987da8f3b2f740b18a6e8de7068c1cd879d0ee6127c24e84970de6056c0b68a0d0ffe0ec41df8f5f102d1ffe0848eff0c3e24d441e893b0c46205c0978f6d10be1ffc4298ab510da443c61e4853983e214c88747ff96da1ffc887485f90be443c064493b939627544ee8ab5132920f65e38bcf17ae2ad45a546f3893e1dcc30f87310f9a1bcc42c818d14de1efc52b8a6114d2109c55a844f143a476c07c86eb017a03047ad910f23b24652379c61f0a2225844e589d513ba055c213850d089e13268ed80f90dd61bcc05587030cea13223e6c9b3031a28fa3cec1a3075e1f4c0ad8167122e0ee40ad839b107a24b40c8879d1dfa3e9c40b90dd071a180c17480690e921d2c4f184ed0d6e3d6c3588f5124060dd476985f10b42088408c84bb15e61f340c0492d82b6187c45188590c460cac40b84a50c1204bc7d384df030223d4212848b01562e7c49d483d82b6187c1cd883d032224b41fd8351102e18240978fa7030226540b68109126a278c77d8425091616ec4ee49358a16383a496c15b0c3e1af435f8f691eb643747da863d05da205c2ff89e3025e3e9c0c08efb132a122c2e489dc907b056c30f88a310b20d7c31183fb102e1af4304812f1f4e3da40c0883d0c79245e4d98191122d20f66d9832b09163bea401c61304391f4e3e98e2912c11f4e0c6818f11450afe0d0823c8347200c41e81230b1a3efc7bf8fe5171a04440868619153a070c0d18c4f11122b3441f88c320020b643f28d111295068e7bf8a9d0b1a) (ReplayFast.packedGroup 6 0x1ee481d46dd8bee375210dc265044a0eb44c282d3034616e40b089d913c2113c2d1850d139e0e6c0b681090a8a2794252886f0ef61b741a7835106ba0fc44d489730afa18241a084110c26086a36ec44f0d421854045840908d21b7437386e90d8a4734577477b87121f12326c1a3092e127424f8265044a0e6c3bd864d031a290c52d8a6d2076109c22787b996d61cda3bdc35f0346125c24e8161075a16e40c68a0f14da169424e8a65089e127c52d816d0212151453986990812022c30986150eef3a7c2198d228d33113c213850d08d22dac36e464d831a29922e4c22506270aec4b2818f114d0aee0c68df284cb08940d182651e7a1f6c4438885189617dc15d8a77024616347df8fe511862e34088810d0c2a18644a48acb20020b5c733909710b90aee15d8c39093a466a15dc5f7031e252424f8497184e31142138259089e2dac37a42658b920aec11281a304ca125c0088eff02b622144f48b37075a28340b6913f10b2312c2d6910f017e3db409783e2857708940d1839b04760ebc13285c91f3a3d4c24b8817093a0d4463e8c3916ea3114189850d0576113c1fd911d0d7e17c42fb86df1896484423445c9844a27a4175c18d14ed09961128249929206444f44225834608941d68249093a125c24f81610736099479e87db05d6172434c87ae8b93187c16985c9099621e43268875132a40ba379c9630e811936514882d17350bae30f881721ba0e343a48df5165d09960d18249092e127411283ad02c20e6c32682eb04ca3e742e488d30d3325b4574887515d5172630f82d30996172443a902f16821cdc7b484068b930b4c5cd8b3f0b86101c70990be84cb068c24e849707361bcc0d18497093a1dcc1cd82d304ca132c4a9882d13450bae32681a30492125c24e8225075a187c1cd881721ba0efc26587491eb60bac7ce85c907ba2ca45908ab515b9172615d902f16c50bae0d1864d102e43743a48f5b0492127411283ad0c3e0bac2e4902f13a919360d18225075a092424e85b9092e1dcc1cd8f530c9a1a64379c66f031a25fc43a897c8d333d4c0b0861f07360b4c2d282650ea60f1441689d1205e1cdc39f8f690e52101c31e85e5132216f42ba83db0d990996169849f0c3e0e6c42c818d04ca21d481787b914ce1cdc7cb8f691f62101c08791e91431099630f8a5d14a6170c21390bf0e460994392466f940a21d4503464d849208947a981a3075a12742dc8497093e187c288839b05d617244b08c5313ba27544e583c519aa1434227893b0e6e1d041ed86e919622bbc0bc84fa8b93068c11283ad049212741758497093e1dcc0b0861f10b206343df8a6914c229bc8178f970e6e3ec4479810f0b9247a450e42eb8cde282a124c225075a068c1cd82491ea6099c091858d1f7e3dfc7f287db120e2e340848619076247746f49097126a132c3858a9a84cf3d4c30f82eb0c9a099c44888d507ba25b4402898311a5099e7a9861f05a616942658699120612042e18499217e23fc39182670e4909963748f5b04c91a667a984931202335439b8f6925062392326cf5305ba064426589770b4a1bcc4d1864d0ffe0ec4391869920951bce7a984931342335439b8f69080e4a0c4c34699815648b2175cf53102e0e3426582eb0ef61ddc471832b057623d41ef8a8285d706441688980849308941d681a30c3e0e6c1758f3d0fa6253c16985a5100609244468859065621bc34c88b910ea170c68990bf09321c8c392826711691a662498495116e22d466a87370e7e3da439484070bca22b42ba857b231e22a2124c94f0c3e0e6c0c8824912ba1d4c2e187ff09321c8c392895904cf1ba47ad842704cb477c8fd42498322253c2d282d30736124c24a86f30b72256c4ac87410e7e027c37286990e52099c132846b23da06a411084330491200e2d282d3031e0634401889f105b170c6f78723217d200e1e2861f0926125444e889b0bfe335443787370e7e1d0c7b487290d8a3dd42f283fb112615d42bd834f15c6223a3ffc5c30c6d1fe62d18cd48de740bc249895a85d708941d681a307360bac37987db0f1a25b426582d30f5d1e363c6849509261e640c789fd145a289c51485a50fa317dc67447af82d6234a3ccc8af078a200a3c6c78d031e28ac4fe8a2d0b861ebc907478d8c3e235448188af0656170c1e28ba7241d1bce1cd81a3075a0bac2c4c94f05a6132c23fc47f031e06444a944cba1ba0efc4b4447f912a063445742eb902e43741df838d06a21d4436283fb05d61f6c87642eb9c52253c16888a2844b068c30f839b075e1bcc175815b02ce132c112849f093a125c77f8a0d02da04242c4812f1ebe3db41d88761126a1f7c064847f0c7916260ad816d0212174c77f816707c63cdc0c280bb0b120ee449a87610fbe24f41748e828ec32a0488781a1034a09ca2c4c85310da25b43fc910e8997056c0b381230b1a3efc7bf8fe51e7a1f6c5c681090222043430c83b107c6033406382a7229224d4012870b0fa108960d182eb02b61bcc1d7839b044a11e424a8493099618240978fa71ebe06041d8848b1df616242ff867b21a61cdc3a08f690dfa2c0c0c8898d17ee264a33dc61f01922164176882d131d17fe30f832b10b2142c70785f711361d5444e45898c3e16242ff85a319aa1cdc7b48407032226222ffccf7135d162644b88590655)) (q (ReplayFast.packedGroup 6 0x127c24e819700523ef433b8e910cae000c0508467011e3a541368e36879330445c88bc51816294478183c90986471a2a4c2ab1c9a347407a892711660c76486816311f90aae155831c89df26ac1e8895689db0b54238cd0501de35821f0d0490f110dd607a8d1c863b41fc51242f38b463d6c346864c84cb03240c68a7310ea299a112c18d0b7e290a10dc12f102d07667d389a283470f146794159831e25943a987f9092a1d046a886e5176902fe10d8159092e004424f8265044a068c1cd849d0d72168c0ec83af141a02fc18e87e107c6048c1798184863b056c79e812f03020bce05586df188248dc5b840bf82b616b454082f1025e040c1f189d3017e3a0441782e9103d0bc60ad816d1dfe3db43b041d984ca068c112821b02b2127435c84970022127c1cd83ad1f3a3eac0ec82f10bee15243a086fd04b219ac42b8ffc85e3308c5998c410fbe0b4c8818fb92009076611282650436056424b81a3093a3e741d685b91f56174c7a9815b094a044c3bd81d906be0d444d441d990de127435c85a3092e3bfc24f82f10c2a0db42a6851b03b2153a178c6a11d422cb42e388d28523348c0778d7282b3086c132822503460e6c0ac8f3d0fb6048c2c68fbf1efe3f945c68111021a0d3c30c83b1153a0a4457683e3212e0fec1d686bf23ba3d6c3858107241e2b1a148d001054e068438587d4851f3f947bf83ad120e0dfc8ee85b9212e08f48c841598436068c0ad8265044a0e6c179823b075a0c74249849902da04241de8f3702b206441478dfc82b31e8c3d388a71352273c4f089b705ba0d44213862105d20ecc17883fb09da13dc0ac86bd0d7e1ab435a86e90d523d6c193837508f61c3c31a85670522162c2f984ee851f056c0b6810f022a1264249816706be06443c1890b127e24bc48d862105d20a3c04586130c2a39c473984331a290a3e11d840908e20f845769001051e36721f0c3b305d21394213835f05e20fec27b81590d7a1b0435686b50dd23e0c193837508f61f9c3488438877b124c0ad812f1f4e182441c8180863b0bcc1d6821b04ca08940d1839b063a0ef424a8e05114e27644f089e5136e168c24389a905ba17dc1d983e0890f056c0978fa7030202ac24343bd863a068c17983ad04ca08941cd8e050de6276218ec2f3075a086c0d1815b04ca08941cd8a81077a125422d85c90be2185418e88a7135227644db82dd06a2168c1d9911c863b0d7c89685a30a92348c39e819102721aac485831d1235172604584090b92229c4d489d9136e0b741a885a30c9a0ecc58245c9a25a14342d18191127e246c227903b1f1e11a222dc415092a12940ad8167025e3e9c7af86090302137c8a88aed24ba0ec4055843f13da022c2f886150e2a0d240de845b06be27644f08487a46e266222dd11d07f6168c35e8c2f16ce1a6c93143bd82b6068c5408167073612840b68109022a043c22d854d1db217c430986150c1a11ac1de85a30a921cf43558487139e2f2c18e8b98890f17241a887771d3511ae09790fd107e060222dc15b0a46458c3a2845b090e3672179c21b0346099411282f309321a6423585f70fe646cc3c787412386273a3c7c5f702b646cc3a086fd1f4a49c234cc21b0346089413282f3092600441d7839b0f1e1fcc16985a51ea617241a8911d07620eec3d281910f061a623d2c7a5150626623c7c4a502b6105c2da886f075e17c404584710e8a0e2411e87f285e70e6c17983bd0de610c424a83dd0e0b11ac90787410dca1bf47ee88a70f1e2782379c46b0dbf17dc3358f8d0a9119ae2fb8fdd04b2273a235c70513c90bce2dc83af02b6129443782f3086212543bd823d07b90bce1d78f5302b60e6c0b68109077a0bcc2a487410e7e1d0c33586e50e521b143f985a305a6179437988a70f0e1e0c485892f09ca1b7c2c2843308d51bce04f8bb5199a064421989ce85e7056c0b683bd0b46043c43785f10116153420184090a3e148c1798c510c9a1afc3f986df85a6027c453835f07f60ec434cca8312f1193636f8f5b23451726485819113510ef689689d88437099411281a30736086c79e87db0b92127c24e8497077a0eb4918860b07ca19345328a6d14b6353c2d186988c9b1934251850b0bee1bcc2a487410dfa096460e8d4717951bce5d18fd717a519365f080c9176231040ab850d05d2326c46d43bd893a0ef45078a6514e6296c379920e877b127479e864d077a1ebc59287bf965a02d491b43bd8bee483c39b87410dd21bf41de8351174609645cc43bd8b4a0b4c88e83bd02f62e8c5cc8aef175519360648c231762486c5998c4106a20b4c5b783fa8b93086c0d187db1e7a0994112839b0c9a12642e483ad2462182c1f286e7148628cc53983d305d217dc30a8e848dcf062428587be8b93172450788c114e6296c2d2920f0bee1d0439f86fd0e5249c48f581090af6054c1b589f88b933cf40c485f70dce1fc416985a50b91193679e839b0c9a0eb430587c5118229945198a7305ba20f62d18351100717dc88e47c5a3ea14340c487bf8bee063c4858fd7123519363268a0f1182299453985a5013e17dc38d8dd5089e296c24a8a6c8c9b3cf41cd91f50c9a1b9e1a8919c8c9b1fc42d182d3031217dc2e4d11d031e0ef4485421b8b92127c132822503460e6c24e84970c9a25944ec89cf13c2109c227821b136e) (ReplayFast.packedGroup 6 0x3bc0748d408207026c1f280bf02062f1452880bf1e7a2714608839b0b9104164b585491559040e04d83e51e7a0ec405f8105017e026c1f283e70206059c78180bf075e182479e839b052209bc10a82f5150244f4868864b240e127c07c861b2176207210ac215150244f4903861b1e66164462b80f519190a460b680bf075e182479e839b05220bd419d80f901820a8415380bd04e61d840d08039203e02a219dc6090c96247c40085a31242348c24a845319890bd60b683b10932124c24e891d1242192c459890d0ece226421385c30fd6129408a815702361d243a683410c821adc37780ab06f20dec23d82e70442113404e80a88523038414885a3042a33e464442158762126424984cf03db255c4dc89bd03da02bc268825e83db26ac4ab8157078d040e04d83e51e7a0ec405f8103020b2f0c52789c30236062c493849701f2300c0558640820702fc04d83e5075e05a43048f3d07ce0e6c781810304da09bc08282f5227a43440f68f05207243f41a48517054e073c07c8ee70c9622644648415173a247440e857b1a4107b61d8811906760cfc10a81ed093e125c07c881d015607ac55089f30c822aaa0f6c21511920c3c0f6879085eb31e424e864a820b1684781815d0a0205541f286091e7a0f9c1d881052072137c87e842505ea44f478283490a2e073c773803f0812155421f841b0a9a17c431887370e823da436d8fb5098616d40c58b95087229122dac96b05b60c3a17ac609093231bc5808f0705ea085430d8527103904160708f3d0762046419f85b5042a041425d861303d617ce4f9818b12d504162f987f90e6e1d043368f690dfa18f42de82b3015605f44ab8fdd1495040e05f83af02ba057c0b485010c123cf41cd867f0206137c082849f092e03e433980c1069248d421741058a020e6c32588990976335c08285a318de247a081c3b102321a6424f8497093a03e405582a104e63c4425c81030b4632245fa864117751a66325876b0ece22643998cd70832168c48f467f82ba05a4281850102aa182479e83b1017e038414885a30cfe12ec082869918de17ca34cc0e1076216d42f9467f81c2182479e85f30932124c23b85b518de137c78382f50c36149c56c92448be733e452345b58232126424984cf078d137666380e519a1133e0c585f2878f255c4dc89bd0b8624aa0f9c49d204504de7a792028207335c65182911132125c24e85be813702fc09b815b1e963b3c26c84dd02060eb415e85b5078e30442d281f305221874494852f092e127404d8254878f06147678f5f02b63d2c1e38b8f099e2d6493585c516bd133e1d682bd1f3a1a621e3c3ad057a187c2d281f3875a0af41488d7303e621bc3678e5083e7056c0b683ad057a13641cd920d204e192c0f98f9d0c8507ce0ad816d0d42068401c8fb6820704dc7678f5f02b63d2c05f839b02ce07cc4248bc51722040c2d68a8305d22d6c1e38e6e83e7056c0b38f5f1e9605dc1cd83af079634746b8823b01de065401486790cee19fc32b80a1011e38dc134826d1bda393474a81f3099d0f2e1e587890a921ddc3c7882316f22a0c5b0478f879e188c59e880915051e265e18623171d1dde5df862317150f2e4d583cb13391d7e4de8bff18c6300a155c2ab20fa2e422c5c58b18211c3e32689288dc344341cd861f0c961b841cd818b137e26f428585c3015e20d2370ca4b09c6255a2dac6e11f9a16d236fca4f07ae2e3a34dc50b0c5d065e8d09202826f04dc05f8161075a0af40cb886f09da1b7c49385a50de624a434d8e948de7129463346df875a21bc2528161093a125c3bd87a88d3722cc3af83d707b2232447e8375a3c623b20cbc3ad057a0e6c1ba8197109621246088c0b14a2483c2fb87410e7a1bf43558fdd138a054c79e81090222485c18f926f035208bc3d44375857a0dd434d849d0b7230d474a469b99420af419589270bee169474c8e9522ba3f2a0cbc3ad057a05840cb849d092e16e461a8ca50ef609520cbc3ad057a065c34cc4ed124d065e1d682bd0736187c2d2819709da192e19584e31131065e1d682bd032e13b4459419782a204940a981111e7a0af41eb9091243e202c47e856b052208bc8b287a8826f065c8f380bf073604dc6088bc514a227142e4cec105bf127c24e849717e62ff407c8c05207602ac3254137875e08ec8f385c91c9a34741ba82df093a125c07c80ab0d322f0c4e18c03026e293c320c1570c8205f234cc4970ee630cc09c8dab02d2043c08a8a811d2a168c2ec88371d2e414c93542df9132249c459890d026e04e46d581691ae20b7c48f8a8124f10b7e22f84990926000c48e89210cb6018443586a305bd17262e4849d092e162c346c68d148e1a464008a488d1b31fc4008bda8b93479c277864d03161724527464d9c2222ca2e4d1e709de062c2f98a471002292424a85c88be712642e4ca4500ba3414232c0f3198d065e05f839b075e065c2d683c9193e34741ba858d093e127424b8d710b7e04e46d5841d1d2231cc2328c0917e2102c5fd44658a922efc0648bff02ae119446d45bf938626ac4ab89bf137626f42858d468b5b3044605854913890dd61ba8e4c8b1b249c44c854906550f2627783c90a92162e6408a4e8a933c0c27143c994960f445df419784760e6c09a8f3d02a6042408883c90556152468e8d7101c2))))) (q (q (q (ReplayFast.packedGroup 6 0xf446e28ad087a303d407680f3197d0f3e1e5824287231524064427f817e026c015861902b605b40b382550c2a0e6c13f8f5f025e0d9c1988ef503860bd419d88c9245e022a13fc0bf013600ac30c815b02da059c12a83af07360db482f828104d206bc199827f07c6061493582f5082909fe0ad816d087e0f8417a83b10b7a070c6ce90271dc6379c22b827e866730443c489c284ff3c0c1948c0504fe2ff2194cc330c7a1d247ad87f9063b2eec3118b8685eb0bd46b58d110bae36ba17ac0f501e6419c2ee8ccc8503056c139821905020f8c8a981850b3a14ba140c29b053a061212acf7f1fca3cf41b58111021a0f8c80082a703421c2c3e7422f87a20f3c50a41379c4a08dc23b851d2005040e16a8d6a81bf17dc37d40bd916624a449388fd06561ce42858136814b2e0c58d402b813600ac1b3836902060eb405286190c2a184405f839b017a127c3b9849701f202ac06f822f04de119c38585ad0662206c1e48281192508be1b48367092e03e405580df093a127c30c86150c220c7426a85ad0792095464482f502360ca41f3839102da05540be83330bb2175c2e1822f1a190e460d0803922ce414c1a6c51d22c6006a194c0ab092e127c194816d02aa05f419985bd0bb21b32199c6750ea219c4377863d09a6187c3138bd88653068424b90271f3e00e42e590310e66414c1a684ab0ce5095624b80ab01be127c21783e70666070c0608cb909be0cb428d916704aa0ca42ed85c3072234e2194cd3d03fe3b2218ec2730e160254028829d2061037e4f98aa1156613744b58aab0236190205ec39b0ed60cec46484a509760454087808b08ce1a1c139870b066219646dc8771124500ae08183ad0476029404d86190c2a02fc1cd81bd092e127405e90d10b4209b4137846701f200ac22991d10e1500ae15583e506d608642d686c7032a34dc6be8ebf1bfe00ac71f40bd817e029408183ad037a127424b8773093e0f9404d86190c2a184406f836d0fb6114c15583e501f202ac18e81a1065202f40608f5d02da052c0aa8119085e32240be86750ea2133c60885a317f9133e2678f810e7230aa267cb89170e2de46388b8a885f34d475e81ff1cc10ca615583e524d61b341618b3d16b628545ac816316910c7613992610e15037e24e8773093e0dac82f80f9063a09a410281af0362153c06f816d13da140479c40df82d2421c08b90271f3e12ac06f82b18ade0ac218ec2730432025414e8328837b22cc494831d124d040e052809b0c2a184405f839b075e040c1b48367037a16e4233849d067506f60b0816d057a07cc0de4391937a08be0308bea837b47740b082bd073608f40d2837f07120e0c3dd81330c86141c1c8822f228e0cec44c8de922962e746874133992e1f6462f4103817e029415e81f30136185408185b908ce127419588b31252249c34d88fc820702fc052809b0c320ebc0b0861102060db40de816d073621bc01c81ad1df2045c28d81330956137c196833b92520cec493432d893e125c21741bd857a086411e81bd0e1a03e44598929124e226447e811b07ae1ce4359832c820702fc05282bd03e6026c30c83af02c205b43ed836b23ba040a0cac5c317ea29245c48195180511c62be8cb30ef507ce61a85a5093a249a081c1f3059e040a053c33106ce11c2052c0a5075a026c30c8615017e0e6c053826f05e20da41b384670b5a0f24121833108e31c2c082c1051561119e25d8c7b02d22a02178c3e50556090e23880f301ea332a053c0a5075a026c30c86150c2202fc178836906ce17cc267823b073637146b584ed08e20cc4385824304d21a1c0778cfb1a16343404784670a8615ec05344ed9b9a03842c584dd079213bc2d184a50116016c0c58687199e291c13984931b2d13764f990831541133e16d85f285e30f9415582f108e2177407a8d3288e335940778d0888a727cc5588a991542058c55942f19a6a03bc6bd426198c6292a12acda31cd6343c09c89c30bee26fa0f9c1031cca343c0fc8dda814b02fc04d86190c2a184415e82d501c202942d085b915ae31ec24983af02c205b48b281f30dc237320f9cf3d06d63714081870b23a23194920410393e62ac454c8aad0d362aca052c2bd05aa03840528d6b186a16940818499092630445278c0317e20dac06d85d31b2215ec55840a5857a0b541d780a5020635aa0cac50d0c5d040e61a85a5149e07cc4e140a582c205b415e82d51e7a04441b5814523ba40e46e2823d034a08bc2b580a51b1234fc1308d82814b477415e870d1e721c2c6958c9681370a44081809b017e0e6c54e8255075a3efc21f83e3025e182477a81c3014a065424f8eff092e127417890d10b5a10bc5c18ca709bd06560ad83bd15021632052c12f0476056c0bb8453093e125c24e82f115fe16b45c18ea11aea3a740ca8467014a19da229c929124e23b41de85c5123e168c750443f9f4e283420ac9291132243431188fc84ab056c1d8839b04aa0cfe2d085b90de612742498929124e0cac490861f0a16170c5d64255857a0ebc1bf825485eb2c8c4e14215842a1372148c47101e603d46634103820602fc1d6809b070205841cd8291067e0bd21e3c16d18b61a8217ac3ad06fe0bd219fcb090b721bcc24e84731252249c3b391430677187c32542f584aa0af2148c0bf02060eb427682bc842b) (q (ReplayFast.packedGroup 6 0xac1a783e11b9a02fc015834f07c20bc423383c9031632221e4c3ad00560d3c05f839b09a609bc86883d10792090c1f382a723c620743cd85f2879318241a783c907b210441b08fb10c26208426e44d3827e33340798d6a87b318241a783b1079210441b0871509ba3b441178b4907b228d2233c3ad073626ac4ab84ef1376055c81d87370cda3da47da84d102fa02ac1e842f1875a0bc21f0c3ad07c110561d6839b082a249c4948921123e06f478188011e7a192a20ac41508e2134c66183ad09a60e6c233818b220e200452344d3938a26f44ff89ba86eb168c5fe80bb9776058c5c34093817e0af4034839b186a024c606892517f22934607861f19aa1cdc7b48f630175024e034802b069e02fc1cd80930206249c45989291132247c19d87f910de0d541b0873711fa23247b48ce506e9040e05f80690b720af461a810288e30a044e1442f8c3e0ef42858a2f148a0f2e3178b84877b03245c5850d0c5e292a06ec5c314061fe2049c5b9057a30d41cd91e7201a040c05e406980560d3c05f80dd075a01a449280931f7e0ef46b44093949a10546d04069875a124c0088499069e0e6c049815b1f7e0ef40b68333069a3c0c034836d0a920d543bb8b85022a043c213812b11fa20242dd8b3d20020f42095c3b1079501a64d589b9137a267421385c30c0601a427b8fec81270eb41cd8093124e22cc4868929123a1c3c4908f0302ae1fac21385c30e921d3435b8f5b0dde0de423d82fd09d23d1a049c3ad073610540f6842f0c12373414081ed085e119c25291071e060d3c0c58a35148a0d84213805d09ca27cc049897b0b761b4c50a8b150875024e1d8822f0396071c1e8812b1b2e024c2938c1288cf15240c58a4a885f062c1aa8a24882b0eb41a783e1a01a0bc206ec02b069e02fc1cd83af01ba24941f08a4d1f7e3d4c6b443e1981e30340f9c1050fb6368206ec0bf00560ebc249834f01ba3efc7a9834d079e07cc44c835511f90f3e90a89c2869b0d344e241f3857a16941d7816107360f3c0d640dd817e00ac1d78161057a124c24c834f0736037414883e10676249c45981f31252247449084a510de1bcc1aa83610c3e109c2e188fd1192203c12a88ed1dde160457143e1817e124c15e839b00560d3c06e8291050202fc0158493057a0e6c1a780dd0b4a0f840d68dcc87c302fc1d78161057a0f3e3798102835b187c2d281ad0c6e1c8c39286e91ed23d6c31c9203099a13a4285847b17fd0db61aa8b88869b0d545c84291913227144e18957137a0b5441640dd892612648f3900d0522054408c900d23ce0d346088bf11812293c6018b8f0dbe138421380af0c0603721a6c15302220424806815123ce00441a6884917e6302c7d484e108ae471c30e9142869b187c1868bff145e2faa186c61f0ffe1c8c7b4922d15ce02bc51241ed938a13bc0f6429183e602f20f6c899138a26ac31381ec851f249c140c18b149d09fe63188010655095609f8d3c842b04fc66640a793563e044ce409b892626f2015c215017e00ac04d80a7092e300424f8bef181e3d4c7ce8c0d102e2d5c24e861f1f8a2fe210ac0bf00562f0404d80a7092e300424f8bef181e12745fc80c3141a2d5a061c627168d029e1cd80bf0056303c04d8215075a3034053815b02da0af4492884110860f4406189c118c6301c252886f022a043c379823d2002190a10ac09b02b605b405f802b1782303c421839b181a085430a861904aa27043118c63102e301c7d38367094a022c491922f155d08560ad816d0c4e2494420884307363efc10a89c10c46318c40b8c071f4e3d7c0978609022a043c5ab83b1025b3bec41f84250b763002082cc07166a142c6318f4713821cdc79e8f690e72205a04dc0bf0056303c5268c0d0c3e0e6c04d849f093a2fbc5fc84970a1a3004213844f101e2d5c0828161075a05b415e85b9021230d42a28cd50c5e301c39b881710de1ba41ed8fd102f611c2082c44f181a1434607861f149a14445e0873102ae132205dc8171e7a368204dc02b017e2494526809b005602fc60683ad01760584492816d1b42030e30a82bd0fb60dac59a8aaf1bd247740d58dde817700ac05f80a78522249204dc02b017e0a4452682f106d23682015c02b014e026c30c80bf093a125c070815b01f2030c05285d301760eb415e85b903e632e47348d810ef6090472040bb892e03e406185d30176056c0b6849d1dfe1dcc1cd83af0ec209fc0828367025a0a0401c90d1209904161b681051ebe0cc466c803922ce0d3408b428186ce0a040d7812c84ff3dfc79e83e2825b0d9c82f83e31f6e3b3a053c09b0056056c0b680a71ea609fc1b680bf075a0af430c8615073604b42dc846709fe124c239833b204e3e7c10c82d507a2036436383df1a2214bc30e81ad182227142718c0a835b170c3af412d875a0af40ad816d073604b41bf83df047a21bc0d6833b0f620bd2096c3ad057a056c0b6839b1d9e061426c812d24d6190c17a823d10de0cea096c12d20be034c0638011221e3edc19d803905ea08f4779821884ff00ac0538f53075a026c0ad816d0c32184405f8f7f1fca241c091836b0702070c6f4830d051e137c24980a51931029e04d802b02b605b430c8615017e0e6c1d7816704aa09fc1378467067616b41e780a71ebd0f3e1e8836d04320f3c15383e287a3) (ReplayFast.packedGroup 6 0xb741fd41d997c622044a38c43184a189c80084270b762dca059cfe51efe00ac1d6890706fe0e0428c91b9016616e40ac817f0002325c1278c5c82b3128403f86c9047902ce48391b91efe0e047a98fe5038600ac023815b09261f5c7d58c9902921f9418a8c8c804700ac1cd802302b21f4c0ec821b075e08ec133818f112e02cc23c8493092a0a4a133c61f00b2255444683b905ba132c23f860904ce256c3a990d3092a1cdc3a089591ed21b6c31d84c3099a10e42048d3b097209547e942678c12223416e83b9092612644ae808912b220ac2e1897b06ce109c3a687230e6e1bbc2f1847b0aea13a4418861a8437008c0ac81d90fa600ac1cd818d032222c417a8623094a1d1c23f86090e76020c24c84951a2621d445c41d99b9e0a620acc02300560e6c0a98499092a1114220815904ce086c2bc81d9113a21d444f41d9892a126421882dd0996076443388750c1204bc7d38efb0cf5086e2208445093226cc4ea83b90a1a0d844f1808b0be218347b0821b1df50d860ad8fa51269099e0c882670fba0bd431184a5011612043068f9884cf245c1dc892c83b30764475415980460a640c88df9128d008e1d68023129e05641338023075a0584015839b06c21f4c0c7818d0b120b4c304882d04aa227c24a8dea86c305641338023075a0584015839b0fa6162430482551bd6126424a8d130ea621d40c888b882b3008c1d6894f04ce008c1cd8159078a1f4c0c7818d05a620b444f8493092a17fa0acc26700460e6c3e982f5111a257c907873f0e521ffc4ae849302b2256a17ac19118d5099e0118dcf21ca008e1d6839b04ce00ac0a98f53075a0e6c01182f506be38ca17ac43107ba0b4c24a82f507f6237435e897b0322277a011c02313cd0bd61df89090322269a178c3c516310b7e1e28ad284ab01246de41f382da04a493641858e3e1ea20a9c15b02a600646f5415382b637ac6e08009002e011c6ce412d8b762d62082c5db1ef5040630f902f05e102fe07b8184812704048ad406982ae31c2015c069093e02fc0498bef00560d3c1cd8c0f181a127424b8bf9180214342278427020a1f6c4e08355102e182420885f10f723d1a082cc07020a318c5268fbf1381024e034849f00560d3c05f839b025a125c0a980cf025607cc60883cf17e2300c5fd83610c122ac4208861304aa0af461a809284ab0eb45e1821d018647ca0f9c12d00d2127c05f849700560d3c0a9839b019e04ac07082f50b46143404983ad1e0618d439b810303e6056c21f8a810ba6029412a41f38a1a168c78186350e6e19b416f88010d1a292408d81572049024e25282bd075e16e40f9886f02c21dec04942f5825a01a424f80bf092e00ac1a781530736033c09584a517fa2fa41e48bf506c2182455484110be2184c17a85a5057a0eb45dd821d068219cc0e38f5f02322d444358a4685eb18c439b9135245904ae17a8c09021604aa17ac21501ba168c08582f481bb302c30f80dc85eb0dd46318bf2842b2ff463180c882a7125c24f839b1e7a479c7df8153042a04241d6812b057a30d417a850d07220dd41948a4487230ef460543758a1a40742a28f5509ea1cf431a432987962fca17ac42f17f9033e4e289c3137626f440080ce842b125c3b9849f07363cf48f3815302a20aac0848169022204ac78180dd042a291c5248a4519121a0a10acf0301ba142c251811906ea18d439b866d0d6a3da40818157202a05f41bd84cf089a02ac1108849013a3ea2096c49d00d104ae6088c0917e2300c50b8bfa82072f145dd8b6911e62ef206ecc0b019203745ff40cf938a270c4dd89b9137e20544de4093827e340c1238ce680d300ac1a780931f7e056c05f839b02060eb40b38069108224944e08c0f181a44fc1aa8549102e301c0b68f5f1f4e1824097810f022a0ec45ab812d1de901a6081809302b60eb40b3802b069e3efc03480bf073608540678929123e249c19d85a304fe2a041aa892119ae23f408781150c1211aa067c0bf00d2024c015834f02060eb40ad816702563d7c7d38609025e0ec487e8ef50156070c17a8c1117862fec5ac862716062cc43a48c0302da3b9424a88d9019e04245f8910f203a302217ac12b025e3bd47af83b10c123e9c1cd834f1f7e0eb410a8f0305ea168c5fe8b5107223bec212848b0b762fd217ac3ad1e0604ac0978ef51ebe0ec43048fa707360d3c7df821502b6059c17a849509163bec26f85ad15fe12ac1c2846b117620a40d7803f0212087c2ba83910ff21cdc39f8f690e523ed47b884c3238e2d5217ac0a504aa2a0458b412b87360d3c7df83ad042a056c0b38333069a04ac78183c90ff21cdc3a08f690db63fec7da863d098613342de854917162a0417a85a3092a0ca217acb8500ba10ec2ba82f487930d545c3432986da170c4bd83290e6e1fe4178d2030a16032210ac9ab138a270c4dd903b0e6e3da458180a71f4e262a081c02b069e024c7df80bf020622641aa88fd1ea60eba081c0bf057a00ac1a780931f7e01a40818bf91382027c0f9c2bd186a16e410a4093817e0e6c0498c0d124a29340f98c0e8127024c1d68069005602fc1cd8415092a0bc449388b31252247c48681bd0e1e3c0c81d81571e7a1cdc44c866d0d6a3da408d836102fa0dec672863d119202ac11088ed0b7a0e5a178c02b069e02fc1f08471017e))) (q (q (ReplayFast.packedGroup 6 0x403c01a81df061e0c0c16e879883bf448c187411f866e047a0ecd13d21a2481c40e861a828f00ac01180b300021254042810107ca124c927816d0a0218441b58d93006a051c26f848909162b6c30c860b056e0ac443d91b9086e0b02080c609024e487479d836905be45d40b4908f0a2e060c12740858046000424980b3073605841d68da5010a077c1f4816b03b20b442d281010e6e3da486e878c83bf0e6c01180b3075a000424981611b4a02140158315028604242dc820d052614643d7816b03be17141638e63192618942cb84df0c0e173a149c1d905ea0b42106c29311ed02161cd802b004602cc00083ad062a050c0a48109092616e424a81611b4a182490e90c3010a0ec41be837f07020d24025875d1eba45d411e90ff0a0e14643d7853d03be17141638c9883bf24d4597408580561254133921d0c12050c0a483ad02c2232c8ad834b07060e1c037875d047a45d44fd8360800302cc011802b0736004400084a100fe01c422284490882336c04281df021205240a18169075e075430583e51e6e083419b893510da10dc1e98a2c83ab182490e861b09be3d74279871509fa0e1428d88cb03aa20a484241df810a008c01580010942111466d8441089201c403d801101663cec30583e503be3e5430d865d13d9077e0a386110c2a137c65b818318d20c1c64e4085804600ac00084a1088a336c03f843101660e6c0b083ad0b720f7416586c9062a052411e837f07061dec4658c9305260762000c0b3004600ac1cd84990002025c1f380850292050c089810d04ba3cdc1068337075e044c0b481490066036c17883e70022077c0378389056a111c23b845722a63d740d08272856b044c3078f1d1eba115c15a438980de05a40a4801108e609b42d7809d1eba14d4316836186ae141a0efc2f10ba60f9c8a781df04d209bc3438b7f0d9a0fe413e43378f3a205a12ec609119645b40c18b00810b008c24c8011005605b40af815d010a43ac3a386130c2a403c78e91e0810b0e6c01180b30002004404b83e7075e3cec0b6815d05de08342818501093200ac042814d1f2a0124223847704de077c03c89ed0a6a481c12e41df81b60bc42e983e721160d84072cd651b0e398c7268dd71c1603940ef8336810b036c17885d307ce184430c836b15b62c34042803505620d8643d869305810ac66b28d871cc6375c72f8e0b01ca078c19b4097893200ac1d78037006605240a1816902260434049860b07ca025c5708113029200448708f5d00960abc15b822b0b9a146c29386070ad2228204bc499002241ac00e8229012e0ad422384770b620ac41abcca107f2324a158c01116020ac215ac4d70c0e1814283888b22c62c72049c143029200cc0088609243a024c15a82df15c2009216fc04b070a2c3215ac03320d6066415380970a2e0e14127c5070bda458201bc499002200ac79d816d07ca14040af815d20d6438401b90eb0e8e47843068d92806f05b42818499002200ac870824f08ee00dc21089ed0a36147402585cd056d093e13685af21560ad2106c60b023e144c38040018046126400880b3073605841d6824f1b4a00042e980db06c20c540e583e907120e6c1ab82d0839700ac0a1814902c236941d684990c12111c0e5837d07020d24637820d09fa0b7c23b41cba43a18240b084991196456c1a581cb07062c047ef8f5c87131ebc5448d8f1cc642f443d43618c3e0f141e182930a82286c92f8f3a8003008c0b08da5049e0eb424c801100560e6c0b5826705a20b4c18a836106fe0e04123800085bf31dc23992070fda141a000c0010479091e01981a10d920b7c03790e8800311cc27f8507000231741238c6c86c3008c12783ad02d600ac24c8267073602cc0b08da505260b4418a835785a60bd4649847309fe141c1c487ac862b05840b642d1902e0e3426582d106550bd616985a51cc10b7e2cc913b08ed0a4e1df878d102d099e30481271e760da40199218849f0eb40b08023093202cc015839b0a32076430481271e760da4019921905be46e4127837d06fe0d2463781850eba218a127c5d311d21f8c73141d9823e1e0448c8ad48167008c015839b1efe048c7f28a9d008e070c05981d9049e099c7bf8fe50386011c09184a100fe01ec224844121f20b5c14983e30c120da426f838511760752149c3b102b63e9c06390010a4614c429a85b308ba18b428382931972168c4d284cb10190a4e1b08876849f187c7f28f7f0762048c0ad8493093205b408480330226043449a832b04360f8c29287df159e093a10dc0ab1f4e400443b886910a2204c301825e83b302cc011802b1fca011c7bf8a9d0762048c1cd83ad06fe07642dc815911b212547d5912502123d7449a81a1047a1fa20acc4a102b21fba0ecc023120e3dfc1c080b31fca070c01580470762056c1cd84930fae3eac2528109126a0cac3ef8acf193102ce0118f7f1fca070c0158047153a048c1cd80b303b2086c133c0d311b20f8c7d5921d1eb9086e7bf8fe5038602ac1d88123094201fc03d84410526448c16b821b04ce0f8a16bc1230956043426f86111e990a4e5f18947186e310c5648627089e0b5c1ae83fb20de1af20eccfe51efe0ec4091815b092612640b68033021a076410d83e323721494133c7e3049f182464c84de843702ac4389001245a0d5c3be86bd06a2) (ReplayFast.packedGroup 6 0x306c21e8ac0828f2f645ef85c310b504a660a8bd11576055c083c35d0af6080a048c49f093a01d4880807d00b229c43e188c7021243ba033cbe314ea30dc6218c251892189c0ab84e1081609345d940218002006c24b802b093a01f40428161075a05b42dc86c902920084888809100ce0f1409487af02d6041c54485d3122904a611e837f05e9019e1cd866f047a051c1bf8066812300ac000801b00fa0eb401091110d9212742dc8161092e021424f8519049e08f41e2837f19261dea010c02b003600040b0816d029204241d6849f093a01d4880807d010a0e6c01083c5025224d45978091158504a61cd8001093e021400d849d005601d4880816102da042401083c502920eb403e8519159202461ae8090804329d452b8a6f0c3e28ba00dc01b041a0214000839b092e04a40108185036206343008629134221d44d141b1902e058c3e64185830a1d4c3008623145221d45154185902e25843118a3e804304a430f839b010a006c1068001092e035401580f7075e1dcc24f8609030a00843a3924f04aa021c0b4876106ce2a0420885f10c261c542fc85fb0362063400e8343042e0f9c13482b3013a16f4226863d0e921d3417986ef13a243644e3401d803a1d3c0e68273045a14da0d8c7cd031a27544ee850d089e46548bb8f508043061430481290c3e0e6c042801b041a000424b80d5005603dc1d78773093e00840b681550a02057c0ae873b036206342bc826506f60de411082e703be09f41f3852b1dce01dc01a826c84fb18241a192670e9e01dc136c1d904e5077e1cd808500360834000849701aa04a430f802b093e1dcc010816d02aa06140d8818d0af209941bd82210c12140439d80f7075e1b4430a861906ce206c773803504e643440ef832d0a29099635b86b50e921cdc43982ed13b5077e1cd913d04da3c141578db5151619ec6e3887512dd06c630f85110f9a06344ea89e313ba14342279276830b1824094861f0736021400d820d0002125c06a802b01ee0ebc3b9849f00b206142528747249e0954043810902d21d841b38a81082217c430987150a2e04640d8875306be077c1f3834115ea08a40d482b3063e16f483686a683bf393474a85dd1d2506c6530896114ae28fc8ca84e506be38643a04185830a1d4c6318264830b25846318a6e8253000424b801b041a04a200dc20d000202141cd83ad092e09f400d81df031a06c200dc02b02c200040b6803301ee125c10683ad0b72127c07e8f9f022e021c255877b047a1d740dd920b041e3b3428d8539030a006c77783f107f20e0472f8d871c62382c366840e852700ac01983ad02c2182401084a510de095404383670822184c2fc85fb1e3a085c1a081cd0ce60cf4572427d80560584000816d0066125c10683ad0b721dcc042849f0a32093c07e8f9f022e008404384ab0ef608f40c6820f134e0d440c240fd894a21bc054c77b0479008630480331f3e407c8138117010e008425580fd06ce19cc054424f94b229ac5318a7505a6169a106c49d0001051e2d2814683bf25f44bf8875130106c63378a0a828f16a45304129810a127c14c8971115503561e283b90e62320c51d8875148102461d6816102da00cc0c2837f1c9a35c412d82531d2a13fc6f640858002127c015839b02b602fc77f849707620044024849d01ee05b477a8109006604bc0948085075a045c1f18761150208a413981a91e221d3c04582b30be216f404880b30e921aa41fc831e816718f431f861f0c4e180c5c0409182b60004015804901ee3bd426c8497025e02fc04283ad07c63bfc0b6849d002204a401981170ec208a424f8a8104e61d3c1598eef0ac216f4788808b0be2372c10781db076205dc070839b012202cc30f863d0e923d6c7a3850d06be132c4d040b386be0a62048cd851c5a02447044085875e00040158049093a16e40ad816d017e03dc77a812f127204a401981090762125c02c839b1f3a0dfc08b85d310de08f428c83dd11a6187c544863d0e961d4433386c5010a447c16384e50b0a205a042c3fb1bba0be4723404981ee3f92011c62706f50006011802b01aa01bc05980850002125408080490226047c0b48167092610740a483af07ca182c0d881a104d209bc5bf82071eba09f487f853d028d06c60118085016600ac00084950202182c1f2804902920d5c06a806f0736044c08f816902ce3cdc249841d02860ebc0d881df09be120c28385e7041a0c4421b887a841b182c8dc87011cba063c8dd41df80de044c0a4820d04e606941148f5c8363183c3038f1d0ca63d7406580e5845243fa06ac02b0046000424a8049211e01340198199229e48fc05980850202044c08f8493083a05a40a483af07ca182c07284d70c1e181406a84590c5a09a4137850704fa12140a3c3f90d9903961ab8b0c81ab00ac0118001092a0124847804d002e00cc0cc914f247e02cc04281010226047c0b48167092610740a483af07ca182c26b860f0c1a181c30284590c5a14dc283855f090a09b485380e510f610dc8dc40498736008c05980850056000424a81010926493c08f8147029a012426d8f9507ca0ebc0b6815d05de057c281830903be01e40d8824f21a2083406a86530e1212420d8c1a116fe06c44f68d9b0c35093e1778273197a1484299831a841b44f413692070c36160c84e917083bf)) (q (ReplayFast.packedGroup 6 0x32347288e4f0b223cca08eca5b156e308c16c835d0bee36140bd911c81bf29940648c17185e2af42fb8a2f084e0b641ae927109ea1bfa06cc49f00ea4404877886510ae21f42d180de81ab127c03a91010ee601646138885189630e462290ef0a16102c270810909621bdc8e94091805600040108067093a025c07b8497093e01641cd89e9139e27644f0850d0b46143c213844f0122259406a924f05e605a436a86eb150211ec06c83ad136e188486981570e8213ec25f8105820a325206cc021093a000424f80670056025c4f489d90b46125c4f0844f01aa493c0b48a81075e03f44c240d593b2143427c89e508d23f043354091889e127c4e7842701c201640bb815b017e3bfc048848702da0ec46e582f31352076c35f86d50dd61abc1a8847b08fa0fec2e081930bb619e47bd864719de131204bc773093e01646278c29111227ac61d90ef00fa04240898acd087a3132033c021093e0004015805907360634033849d092e03dc04b924f021205a454080d514ee296c5328a6d06be13942d182f3084e113c36a86650dd610ec3f3858508f615d44fc8a330b7a0d9c8a040d5821204d424f8059017e3bfc77a83b11b96046409781db01aa1ae417986bf0cca1abc1af83b102820fec26184e5058e2e6408e8ede81ab309c6228c39102e1394213844f06be16143b186630cca19a433386e91eb61b64360847b08fa474c1fd856308120a2c04583452031025e09a809114ee296c5328a730b46042c1ba409182b607cc77a4067831a008424f8001005601641cd8c4f185229e424e84e5092e03dc0ad80bf187605b46238ef5076204242138119025e2edc1ac81410ec6198c33386e90d8249447c8402181aa03640488067000200ac01082dd05b22304678894b11a201fc03c80970942440408087c48043035406c809100ce00041cd80970042230448d8cf1126e252c0ab862121a61cdc3a186b50d8a0de41fd82e705d20d7448588d10c120d92010c09701220ebc06a80d900ce0004015839b023e1254080860b0042049c0c78a431466434c1a88a7c824f47d4532411f87360044250807f00f601c422284490882336c01080b10c161b9c5328a7310fe168c40140b1824e487479d83691dce075204bc09101aa036403380010926025c1f385d301b602c44608cf1127e23e405a89748163124c06d85d307ce063c5218a6d14420ed4058897481ab036400080d481b3047c06c802b00ce3f94023815b012200041cd83af02ce034c03f807b089211040c182d7028e0b743c1900081a73f947bf84a10252034c90e83e28307056c0b38fe5008e3dfc1d8812300fe01ec224844121f20b5c0a38fa7018e40043248865111220f440f41479fca011c0918f7f02b60f8c79d836903a9047e06c802b00ce3f940238f7f0762048c0488001073622144a4888717ca313c094807f190a047a094c12309423eac46c8f5c823f01fc87c8acb18960d7453e82ec81b300ac0338fe5008e3dfc0ad8091093236942498011023e04a416e8fab00660524086908f02fe051c1f180d90c12115c5a14147a00206840a3417f805612647f280471f56423c0a48033075e124c00881231efe056c13782b5028e149426f81830f6e0c420a3cfa7054e3cdc10b8613062104a6033815b1b4a126404880010736309c6258c4f02da44fc92f411f80ce056c6d28499012200041cd891b125e0cac4a5816d0c42497a048c067000200ac1cd83ad0122047c2dc80d5028e252c473893716261694094836b00fe1564497832b02b317dc38983748253239c364812911a1051e06a85b9031e0b7453c8a0f14ca169404f814706d601fc2ac8a5b0dba29ca0a3ca0f0d9227e4094c1ab1bb5047e04883ad02c2019c000802b00b2124c24c8da50022035408f894b0f06239c49f892f06562c4c2d2920f0bee13843a086d70dfa15ec938810711a1047e008849900b2063c16e8a7914e6283c3e38a6d14b6483c2fb84e10b4a1d0436b86fd0af649c44fc8107821201e403789ec81ab25240c78a7681230eb4033800100563dfc0918fe51ea6241c54e837f0702011c58880850b72056446c817f1f56201c87b8351191902161d689071efe3f94015804707020df40b087d71f56322c403824710c23232033c0010626019c000802b0736054c24c8495088a021404880d5114e26dc4ec89e105ba434c243874313521b141d9925881ab12640ad81911c0a246c49b8a810972022c22d835f0b463cdc30a884f121502460008248810b00ac0a9849500221264218806700020eb41ee8249010a229c4ec89e10e0a1cbc3d283df1331021600080670056054c24c8431075a0f7412485b9088a12540ad8191126e0d7c38284a501161dec30a860d078d019e0008dd28043063c53c401b8bee381a000c001093e006c24e802b00ea440424b806b00fa1dcc04280590736008406a83af00ce024408388750ff21cdc3a08f690db61bf47da84c3099a047c60c8f93157d047e24b849f126a17dc0848259109a43ba083c49f093a01d488080c9126a0e3408490ef1e762032048c61f093e127488084970ee6047c304921d1e760da47ae810903b224d40648c3d183e2ad45b6822904e6075c7904067893e127403a9101092e01f43b9805900ce02443788609024e3cec1b481090252051c0ab81851842041c562418580d2) (ReplayFast.packedGroup 6 0x5dc0118747093200848758cdb0226369424986150806057c0b0815d201e05341d791e1023200dc4208823106620ec43587fa8043126400d8177003200044e08021092607b2011c01b02ee0004015839b00461264249808500f20ebc04d810902d2043404980670122187c04e8a2f177e058c5c5409d970a058c5dc409382860524249849904ba024c1f3409b80f20ebc1cd80010036008c24c8493010a05dc79d803705560f9405685d301b602946c74091924e2f0c5f88c03190e189c0ab80af0b86097c268892a80f30e6c000801b004612642498085002200ac02c83ad057a026c03c8c11109224a45f98c0b180a169416a84e10a1617dc90786d70e8215ec37e8ab3020e12ca03cc493012201e204dc4930022126400d817700563cec13380db039502462d28177017a0c345ff869b171101e6249801109320164493884518122fc460182d509c202bc2e18427234e48b42bd86d30e462ac421c85e100f201bc20485a113da40447ae4085981a303c5f78c071802187c2708a2f0946109c08490131e76205a011c01b003200041cd89c1138627144df850b0bee3d1c39b8f69004226ac3f5809a8043006400089c1003605dc1d6849305220af200dc019000200ac00d8021094a43ac3a38da50c1a2c3459d40218056000400c801b092612641cd801d00420ebc0118a4f14a228d45248a4514963c0c1768a2f0e6e042491680370159008e24c800107363eac084802300cf30445f98c0b1e0628ba011c4991f560434015803302123dfc1d88fe5092600041cd80231e06019c1958a2f1239019e000849909263f947bf83b100563eac019810d00463c0c08480110736019c1f19001043628bc419406789323eac086802b029200cc7bf8fe50386011c091815b092600440008609243a3e9c2238025014a149422b84df08ee3184079817e80470044493884517862fc460190010c4e109c09640218736000401580190036126400e8493075a0af40108067149d008600083ad057a0584249801100560e6c7bf8fab010a0ec41bf824705aa0cfc11e401d981a303c5f78c07149a187c51781091f55006e01089568033006424f801d026a000401580590736006c24b8091249e05a454080d5075e3c0c059809d0a1a02fc2d186350e6e1d0437481030db6055c0118bf3180a13944f781052009008e0ab850d1e06168c31a87371ed21ad40bb80f7092e20043468ce50c7a008c5a985bd04420acc3a78272817f1434781849f249e1d1c07b84970ee6303c5f78c011782030c0b18b57102e182412a80870ec20d9c0e3822908220acc2f885bd140618ca04ec11b093e493c07b84970ee62fe45fe8be917ea04745dd84270b861fac43586090e9a2d4412a86ef0ec211ec114844d013902ce07b8497026a036428680b3149a1a4452840b39e062a0424f924f021203dc3b980bf1dfe3bd41d88761025e0f8c114827303523c443a7808b056617c42de86330e6e1cf47b486ab01660d3418f40d9948e3f8408e40d580020eb407e82bc8123006400e84970036127c000839b0256035200dc49d0033006c00c801d026a000401580910e8e036408f891f125214342d1862f100223f40418920823f062c00d40d9803600048824091803604d4000839b03160cea00dc019003a04d4000802b0736006c492891f1166054c24a892104fe24a200dc01b00561d1c00c801d026a000404880d9148e29444008a49023e28d43118a250107182412a84950105047e1cd80010036024406c8a51003a00645238c8919aa1cfc39487410dca2004524802b0e8e04d41d682bd05aa378485f80df892a11342de80831fb636ea06cc01d0056006409a800102b6054c24a8a81088a110404586150c1a3bec09780d901be04742d18d7301e6394208ec31d17f9037e2528001075a1dec15e886f0d41036609a834d079220041b64091803a006c00c8135000200ac1cd8c0f149a2fe430f81530a1a125422284411802022c22785f10c1a1c6c7a38efb057a1cdc09783ad1ed2040c7c088168037007400c8135000200ac1cd8091042a054c24a80d501ba006c15e83ad0a91006e09a81ad0036301206acc0f18c6301a04bc50b1bc5006609a80010056008404b84a50e8e105c24c80831fb6005c00c804b04aa29fc249860d0c12181422a84bb02d21d142bb8ab918ea06f415583e5057202b46c7818b1189025e015813500420074000839b0676062c048c26114a1019e5268a511166292c52485a50a16065c3ff401d80ce0e6c0008091012e00ac3a3849f1f6205a45408bf1092e300c213810f02122fec60684e5108a211c09a80591822340437686ef1f06199c3a684390fce16142048ab1171e022c03b8367052617e42fd8bc3075e1c54415801d230d025e606849f092e04aa048c00100ce2fec6068135124e025c604828100023044493802b02a6024424a8445088213ac601808b0b8618344798efb0e4604bc8f78333075a0af204bc001026a019c4938bfb181a1424140809180023044493802b02a612546018091057a0eb45e183330c4e04bc7d38f5f1dea2d641d880ab1661024622785c30e59019e24e802b026a0084000828e804312640a9400180560e6c0008021093e019c3b9849d092e03dc04b809100fa01d4024910101aa0364084814902d2037c2d1811d06ea2b1c16c835d0af6)))) (q (q (q (ReplayFast.packedGroup 6 0x187c2cf4217800207541d381b3831e251a094c129189e18a40ca8be2825300040d98c4b0bee142c094905b17c906ce314838d20b62f72010c119149a008408c8a76804306cc0108fe51f56031c066819303a5008608f8a6f0002008482d87308043085c0108a74842f3cec53a81090c3e0e9c91241b3823228741e181b314ea0da479d861f074e29ec084922514dd06ce08c8817143a06cc0b08a7500020e347b28a6e8367205c1a88603147e3f1c585839d0c5506b611d81ac82d706cc0b54141828244c210ac14112cd08360a0888a8407050453f4077828201da0f9c14124dd03fe0a080fe83db05048a541df8282443a0ecc1410e65075e0a08a8683ab05047a141d382823d720e8c1411dcd07360a08eea8397050477641bd828214da012c141004906c60ba91651b3d03f677280fc835b14a40b5414784f2051a0d5c817171e168c5c341a98862161a033c067239629420d2c52d1a99068e890811c832f0b1c1e18f85080d0656000905a832700040c4c1a5034211bc816811c830b04943068615161a05420c1c141034a2c3a0bfc1f11a86186a0b5d061028505a60a0800102a605d40888ee682cf059c1fb83f91d15059e72d83f51ca105063b9811902ce05043ab879482cf00040b4815b20b6059a0b4d109032206343ad41418232050442587c9031e1e1a0a0c119218600040a9817520b6352c0a08e570f6a202c42381631049054e0008170829b39e475582fd1d11051e128811c828708fc13a811c8283129c20281450c22137a099c277048a0472097c12f14262d3c1e28b48825f04bc1e09094825f290c1e18a3482570edc1da8a20824f0d9c8f1411d857a04ac08e8519025e12741ee84970266234c0b5818d130225fc093897c82670f1430f8a890c7a1d34377872902662c848028b2882670b1c2fa86170bc104be099812b023a14641ee81411122238c0b588d3058e1714203874d0dde1ca42fa812e8283063c08e4133831a0472097c8df0bc2124c3d0411d8256047408c83dd1416253c24e8497140a049c503412d8c121cea08ec12d023a1eba096c3a70a31047609583dd023e047427085190a16187c000812d141617dc3838406825b3fc4822412b800204ac3f8812d130a2cdc0b588d30fea1fdc28c849d1186125c59287bf141d04b6000818d02573dbc50740c5818a03e2094c1572351049e28c88010b860a3408e411f80020c6208ec2bd023228240c482bd0a32046450483dd16660f1430f849d092e032459383251f76401208cc0011edd044e02b8334820f1914468410585862152062c0c51421040e0b0839482033cec79e87cb02e103f6932901c81bf17dc08587c081bb01bc93f40d9896e22da03dc3d50b8a01ea06aca73019f188406740d39e6e40d417740cf8742138a006c00d15e1030e01d80b2817f074c0e885271e5d02f62c785cc81770b6c1648a8e80f701ec76b40b98e4203e2059cf1106b502c60708dd0815f068c326405584120152054c0e70171029e1528da8813f00a470b409d840e366204dc00102e9024e1dc88d6810b07bc247408383b61e6a03fc1ef0a7501f68168dad04a101ee5428b3880f30f5462c4067877208ba024cf27011500de0c5891c8057064445a40238322256200dc40b0a12006a010c38d102d00662868018803b063c4ad401b884e1caa00cc40b09c217dc80d84ae8023182c1554001873600ac00080190036004424f802100fa01d402484972202008c00e803700f2025c06e84a300ce2ff46028d471789019e03c80dd1e0600dc0338f3b021201ec2d187f906ea1cdc6f78bea80f728bc5f44079982201e45fd4037948e29445228a4914962054527401d810a0072011c161075a0af42dc86c9186a04cc0544021893e270424b80ce8023006c010927b0042006c000802b0736008c00884a1006e0404155809300cf019c03d80971e0601fc04885a307220564194407f948a292c52685f70eaa28ba03dcbc3171e354c52740378942056c7f3816701a50046011802100360004015839b00fe01ec0388495089211040088037075e02c40de84530556020c049cc1118162e445288bc5012e3d5a041c067055601e478180830122168c3fc8195174d02465e08163102d020e5248a4d05b6241203ccbc3181a30246018069149d019e5fd8bfd0176291a01bc0111fca0b5c1d78147200221243b38841108a20ec4ff8836804700ac010801b061200041cd83ad057a30d4011849500ce01e40418091006e0cac48e80bd16560dd201bc39b075a0af461a806700f2024401b85b922a9024604b8bfd17d2032430f862f145e2cac5c34083857a30d42dc892718122fc45fd840b013e35fa03cca471166291452587d1149d019e1d685b91efe3f9c54e837f057e04a201bcc35181a24945fc8bef180e2cd4674402380020eb415e801b186a16e40b080210056128403f82cd0d92325c054402180360064000802b073626ec4e289c113861fe439b87410e7e3da43728729004230cc286874700460eb404180a68047006c00c80011376226401582bd2306037c8f740218736000400c89c5003626ec4e189c10ff21d0437e87371ed222644df84a30bee09644dc8021075a26ac0538b0313163e9c24a85be80430064000801b137626fc1cd87f90e821bf42fb825913720af424a81ac80371274000802b0036) (ReplayFast.packedGroup 6 0x7bc71140e98002369a04cc36b0c320da400080991abe3c84885851d20b608e40424015802a10ac79884a081331c2c0f98923212e03a463240978002025c133836b0359025e6ad8193000202640b5806f02d10126103909a802724a400081191166004c48f810f0092249447e89270656025c30183d70c3e1ce4251874901fa247424a892111c205e487a410f83020cac08c810e8303046445980130091043e493810f032a2432087c10f116505060a091330049043e49289290026247c0878069092a2482087c91d124a247c2d189290c3e0124195810f1e76037c0ad410f89c224a430f8109219d012649480010ece047c0ad804911fa188c82d890c809305940eb401389322474492892900021d9c24989271242187c2138def101e1b4c4768181065608ec08f809b02b6043c11f84e5100a1f9c00988fd1192076430481cf06ce0ddc1a48f070091060624989211252249c24c891d084e24946f786f50946138480988fd02023f740ad41658c1204c48a8915f1df5041e28e81d480b7041c0b2892f00b6273a057c0af21461c3a0b2c107160e01840ad40c782ca031c0c0424ba2f20e4a0fcc18f13ed05ce6a5817283c7331c1258cfc83c3078c71081e11a65078e0fc81e2849b37ec6df81ef19c505f61d3839d136904a69298a3481b3056c08c8dd9049a056c08c80010c420e7c0be88c10772024409488a906c60b6474483fb0c2a186435f8ea51eb621642bd87f90656036445a412986ce04a2126c15b023211fc0c68623118105f60c6815b914e22640abc8a50002056c0d8815702fa225408c888d078a0e9c136826f112e05841ed8cab1d4e124c44f85c31d523bbc12681a284df055c2498157114a06c4136849911360e9c44f85c310e6109c3a4874d1eb61bbc8ef920284db22940d88119111a0f141d381570c3e00042d085a50926227c2e1863d0e921d3435b86ef0932226c213847b09ee068c44b837b0442050a0bec17d112e18a408c888c82fb229486e874d0e52055c0d88493113e170c8d281a282af22940d8889d0b4600040ad83a70ff221d439b889f1ed2125486e889b112a006408c832b111a0f140ab816107b62a047534157914a06c444e87f90e6e3da430f90dd112a046444683c50c7a16f47da84c709a2182443a889f092a226c3a186c50e7e1ca435a866d0b4614340ad889702ae0dec1bc901502fa0884173844d0156124426d826d0bca0fec2bd834f0a2e223a136c3972229056e44c88a502b60e7c0ca889682b722944538001113206c444984070e9a1bbc3a48f5b0ff222740b884990926056c44d889f0bea2232135c5010e6a0742134c26902321d62134c77f0ef21da43c2861f078a09ac134876e84d71e143bc876907fa1004249876d0a1a168c23486e30e7e0e9c901426987fe10042e18fbb08f5098e2808152846b12941318687007a157428084a90956135c2fe861b06d63bda119c5951e81085e6af81b68073155c01c81b68133000482d813302e2140411a82330132085a0d6c17120b6057c0d64267832605460a88265824a05a20d6c1ad00f906961f38e5681cb14740d24085a3ee01d2016c02d010902a614280a88197032c0724075a05a04b2035c07500d608fe0e88170834f069c2f481bc826f08fc09b41e383c633d211bc143046e40b20d9cb9d1aad066e0d781b280cb066c34586bb0d1219442b280430a7e10cc365857f22ae019204fc64f0cae027a130ccb51245097e19c9220810f10c404341f383b61c2c62a8922817f0cbc05f41d38222074c58681f284bb17ac8b042598d1e1952128ca4f12ae28d40678a4a849f27dc4fa89f1019e253211dc1150831021629f8433010906c64e081190362258210dc3a7043506c60c78090819b056c7a58fe5208a0f8c06681d282d708ec0b5411d847606c2072c0e5023901f611d807c817302e408e424d84762b5a09bc23b026d007e00f811c849308ec437420d841a0472123c23b0d91091611d8322847f08ec6d64233847608ca11ac23b046908f611d9028846f08ec8b24231847642c2117c23b1e2908b611d8f08845716bc08e41af835e04720ddc23b037508a6135811c844f08ac08e41b5847606d20dbc23b036d085e11d823083ab08ec11b41b384f204720b7c5b1023904b6138811c8187089c08e40b38b6e209c08e4091800205bc010849d093e125c0598841181e2fe45f78c0d18020464288850d089e109c30f8a4d02a6416c0ba81550a021cc408481d50dea407460381d7012204b426440b382de06cc4f489e701860f144f3849d13aa143430f849713ba127c4e5800102a6416c0ba8155136604240ea839f0dea1cdc80e912f0c66278c08e85f1022a02cc04541b38366046417541b382de0634061811914e9030e2888497093e1274000861f0232054c82d817514ae29a45308155147e1cc4084850d089e0e7c0d980c303aa1bd439b901d0c66139c53741d59ed21c9a0d9c50d023a16e4873902f195a40ca0b7c16f0042228a0b7c925031a046445e412986be3a22010c1930042000408f8129181e303460385f70a16040440b809107ae3fec31781610e921d340b78ee50dde042425a84b324e213045f7849f093212544928bf9180211848a24101800218240804129823e000409488171e7a3cec08481d5042e06cc0c7832b1292086e28585f7078a)) (q (ReplayFast.packedGroup 6 0x363472d80451d6a0a2c02a8eb100f62a4c0fa81e903fe07f46fb8e1f1a5a3a2c09e851b018d0156000809f1cb6015470f80591a5a02a40ee8df704620042054c00100cb01940a340558002027c6578055028d027e00081470002396c04f8e1f00ca079c0f48d2d01072dfc7584065800203dc6c68e5b008a3ad414582950d2e1a7c032807b1af204041188f250c32059a032c00101ee36340228eb5052a1a5c34f85671cb60a2c070822305ca019404180a901fe34b2054c0011cb603dc6c680451d6a03842b380fd0445020e07b823101f101960008e5b008a3ad42b380e101ee36341118083000203dc6c680451d6a396c14580e11af2159c111822d1d5a00bc03282471a59027e0008e5b02860a6c75380a9013e038c1f98aae81c703dc6e4409f800235e407b8d8d008a01ec1048551163e10c42248d2d036a027c07140a98002076c72d849f163e3ac40ff81fd1a5a3a2c6d3874e808b000405280451c3e050c2b8829f1de604f48bd4045800201140a3407f854601fa022c0f701f22dfc000814300023ac40008e5b01ee363407586890cc20a1402280e11af2023405480b708f205ec75382a30ba5016602c810181f203de00080e11cb603dc69681430202356405381c3045e123477985611d623a9c70f81ff07e6010c14181c48203000407b8d2d1af200a40a181471cb603846578eb5020201ec2a881051c3e018c09f81391d1625046d84105853a0152031c1e700860a1c031410181c20242041c0831d6103fe107816681fb0004758802d081a3ab2074c00103ce07fc70f92471d6103760008142819b00046af40c7841e370a049c093000208dc0ba40bb8176024c00081328127024c05dc2490157000400a8d5f013305d46ca81708127000400a8099014a356c0ba905b18f6024a052c001028d02660a385530465025e6a280f31b0d024e813807c810b00d411e40838aa2085a03fc59b0e3901ee72d8eb10bb63ad203bd08113e101c6256832a80d707440b640118002068c0b885010a0a015c6af8001034605c428081890232074424b801101f2014c028804f093e038400a800107ce024426f86090c1e184410e81eb1cae2ac4559896b154e2aac54c8aa510090046000818902e20044885815d00ee0212008c0012216068c11c851d02e2057404d849d093e005400886130a9a045a008c1a3013600040b885010a0a015c88582390a5a45842ea82290312125c08c849f01c20f9c048806b00220764304841280d71b3403583f7014a3b0c2ee8ebe80d73a9c2ee8ea480af04b46a48146809b013470083011bc9013618b82ff1d0900860108ce119d60c0466e40218042346418b8d1680430bfc1828d30802b00040268193023e01c41b583690c32184430a80e900ae00840ca80d300220f940b88175238a05a4280850502be057408881450bde085426f85731e6210b400a807b026e083423b868700fe01ac558407f83c2093203dc00101090086000905b004201e60af81528043064c132807106d2015c1f280110042064c074804d0296044408682150486004a02bc07106d2064c0268001120e048c06380cc804301c41b480211a96054a010c02100e218440c982631e7205a2010c15300e2064c30880e90c2a18641b4836b0042013413d8161002205a4280811f0002049426f842500ae0e9c7558d771c3632a47528d29058a17dc03f857b086a2a6c563901313e901c60c980210002416c0b8811902ea05a4280815f0222049406e9257030a074c07f86090c0a183c12e8d4b002201c403c801105ee1a1c79192690e3232240d585a3206e2eea03cc3a7029901c60388b9717920f4c5f84071802201c403c857b159a27dc54f8629154501e60008ea507ea3a4a038cab1149e2e3c2bd83531b1501be5598ab1155a2a9c30f85f7128501ae0fc88ce809b01ec0008193023e008408c809900d6025c00980ab001201bc02580bb009a182430787ab00f2020c0f88f210f621b3482d83cc809b064c0108099012e00040358013015601bc05d804b00e2013408c8093023e01ec39a84fd18ca02b424881010f623c6c0bf80788157064c0b44099832601ec0a84097823201ec000815302c20692049c001221645ba03dc36b06d2186430a90eb01d2025c087807b074e03f42fb811907d2024c90d8932812700046558ea51a52248c0f78e1a80f7043c1b583690c2a43ac010809701320d3c03d8093020a2edc0df83bb0f7a1af4356832705d202aa082c96d0b8a0f0c27883fb099a1af436186e91ed21ca482c810515f9024e1b48021012e01ec087800116ee2d14049812880f7025c000839d015601ec094d05b169902ae000905b17cd01ee0008097073a043c1b583690c2a43ac0108099069e0f0c03d905b170101ee2e28ed7037e01ec3ba874b0e9a02ac358869d1fca0c9c14b83e9071e04a2087c36b06d218540108097021e2a7c5668a9512da0e941ce81a31545043e87583a701fa17dc54d8a9112da2b1a07ec001032a046400883e51d55026616c91b7058e2a3454b838d1521025e010861521d60da41b58079012e0b0c1678b5516b248cc2fb84970232068c2e980a507d20044763407995662ac45568a99013201e454740998bee0bb48d981a31541025e07480210c320da41b580990026125c24e81190ba6029404b83e9034600441308ebf1a6e) (ReplayFast.packedGroup 6 0x110401140678852008a02dc0150122038402d40658046127c00940638932008a02dc01303621f4c0c58a4c80af12540114055844e00b2026c3a101d1012e0258067025d012e178812b025d010e0d080cd01e500ee79c81de8073112c0114031817600c424e8d5a8063004c01880f50072004a018c05500e200c41298241000e01ec388804a807303bc02c403180aa096c0384021814a3c04016401181f20042004c073014a002400a809b00660084032805a8043005424c849d011100260a9850100720584282807300ae00b40af81190136002401880210076127402d403b80260f4406b849300b500c605c82a10021008603980a50a9600b40a98501007205842828057010a1c2c04d815f0326002428f91610aa6074401d802703be168400a8119021200c4121801301f2127c236802300de02640268021049e2a2c021818d00c50216185829d00230f44009400980e6029400a8009002201962a9855500c900460c9815300720574004801100e614040b085050232057c009802d00ae0f4406880a50b2a064c1018d6c8107089c101408181c20f9c05f8343015a0f3404b4073813603348ea8f21019a00542ae80658116000201cc16102be026c03e80cd007206dc08380dc8087020c0428433010100a60c58a34802704640098043005204d40c6819511620f9406c405b814a4534016404980e6008a021c0130232036c0c980150122056c13182bb031a0e9c1af8c63032e0cac4568101008622a402486150c32022c34380f7022602da024c0150326182402280e300f207b402d404383260c840ed8367038e024c0228065016e010c0e081650d0a117c32b8003009104060c9860904aa02da06dc029124e063408c88be80c31694080405f893a046424980da80b7008c02d81b300be01840ab41018752001a062c6831032175c4414037889e109c2bd85de8047008c01b8015139e063408c8a5a8057168c0034023832a040c08c8023018a041401b81010055041601b84970209031600a8037001a26b44ac89c7073e21d40c780c5092e226a011c015006e12742498023021a063c0ad410d806e04160c680228207005401b89cd031a046452c4101831a00de08c8a45006e2fa408080c517e62fc45f7880117da01a40ca8bb88203046452280151372062c24b891c806f046452280151372127401b40ff8746001a011c0ff116a005401140ff818a127452d8a5314ae21d41cf83a9034628da062c0c502322952062cbeb002a06344e440af82c202ba008c0c50021026672f8d0908663972000c001013103f6000905481f700040b940578002015a07bc00103c90086000802081e7000411f40f18002066a076c001023901f6000807c81a7000406940b9800202e2075c0010589007e000801e8167000405940e980020e62071c0010275030e0009268817f000472b40b78002075a057c001039502a60008ea4813f0004751409d80023962042c0011d5d020e0008d2e81030004759407b8002338203bc001191d01d60008d2880e3000466440658002385202cc0011ac501560008d068097000467f4049800235ba022c0011a3501060008c90806b0004081403189ba41dc03b402d800201d2003c001008a00b40038ea70062004a003c0010232001c75a819507ce0a8c0a1403180020fcc72d402d8002396c01680011cb6001c75a80dd0a8e03c4696402d81da3632006c0150361001e000800d1a5a396c07a8045000e3a2c09f8029802a056a003c001001a34b472d80f5000e02942de80450052357c0dc807b119900a6000800d1a5a396c07a8007014a16f410882051d6201ec70f8287102200b434b8ead0d3e00f42ae81bb05c5003600081430002396c00380a5005235e40208e1f0ace00c401a8d8d19de039c04686850cae003201ac001006a083c89b8eb7008a0664040844502923ab46d884bd01e601c2020c001014a35e401a8e5b000e16f40228caf040e012c04e91291b6e10c42228eb100f63ab429f90790d761a9417d8d8d0306048402a4031800200a46bc8e5b00821a1432b80311b1a039c046800c8063000405280291af2010434b869f1cb60a1c7458035000e16f4022804700623a9c1f782e100f6084c85440318002396c02280308083000472d82870ace3a2c003804504160a547538d8d00630a840b380f311d900a600080a5006a396c1188eb10ac600a410782071d16387c0208d8d00923adc0a787170d2e082c0188ea71cf60e2c1224049810a0292020c001014a03ac34586bb029e08f475b4029848e0292006c001014a0284001802f08be418c75640078002396c05280071a5a003474581fd0105003600080a5000e34b40638001014a01646c68e5b1af2039c0038d2d001a16f4022851b0aa23ac403d85ab1c3e02741b48048801b076c1234007800201646c68e5b1af2039c0a1828b03b6029402081fb03fe079c0148e8b1d62387c2a8856d0f1625040da80011b623a9c0ed879f00b236346bc808d014a011403280c3000e0cbc006400780023a9c02282691cf6067c07d80070cbe02dc0bb80ae80cb000405f824b030e02ba02cc00103b601646968e5b01d2050a02cc0a5000201140ed80350102011c6578e5b0286060c09080551c3e07a40414055853a19f2022c00100aa387c02281db00c9015602280e301490116000809f01ee))) (q (q (ReplayFast.packedGroup 6 0x352c198803c806f0dac004401b89c2029420580d70c420032000c615002a184400081190132098c0328073014a006c4e28c050052302c08580c48053022c25d8115004600ec03a401b802a01cc0528029137a02a400d803181e626fa014c61f002a01cc28680a501be00a41b38031171218bc52440318c3e03ec0798b8a805302940148bff155a02a401b4029811612ec08a8023005200c2039c09f0106023c04a861f01f602241b3809701ee03543694001802a0004041818b0033046404740018c220054000826300ae014401880230031014639a80d90135006630a808b0002015c08c8015001a0e84028818b138a00644df40018c2a000404580b9004601cc01840018136005481381191f3e01c4000803301d60e8400640c183160192053c18b0131028608180a700eb0eac003402d842200b202dc5530146032490384f30326039408a80e902be09ac0608010808f0ee402380a0805701d402d401d8056016a007c00f003902e600780b8806f00dc02d40c5818a016a081c00f1ab504063fc805a81ff003c644805a808f003c023406980d2016a07dc80500b503e60078a8081ef1f9c02d40f58bea016a079c80100b502ce00780b281df1fac02d40ed8d02016a074c00f0b25039e435805a81c70a3402d40dd93fe016a06dc00f1e6503566f7805a81a71d9402d40d1801e4342064c00f2279031e7d9805a8187434c02d40bb801e38aa058cd0100b502be581805a815b0b7402d40a98b86016a053c5a500b502962d1805a8147003c2d940a1801e299204fc00f17f9025e0078aa8812b003c5fa4091801e0322047c00f148d023600787968113003c5c34087801e20da042c00f17f5020e00789ba8103003c4ec407f801e275a03ec00f12b501ee2e3805a80d70b1c02d4067801e2d42031c00f14c50186007805b1ab60182013c109004d00c61d58030807f0ee41db803f01aa29e2029c0670071002e1b7800a80430dbc010404b86de012a028c36f04a1013e1b780d2808f0dbc63f403f86de0222006c1950019007e1b78714802f0dbc1f3400f80a2008c0568063002a007c0078017007e08ac22a8476802f0144011816f0185003e00b800f017500fe00f820302a6038404d401f801201ec0c9804f002a04642498051015a0294016816f0456080c00f803f012a03047cf8070807f011c006401f80a2013c052822b02de080c016849300461ff401f801f00d6049c0e4917d1e7203ec76e82b6808f03ac023818b01a1013e0d0801500a2008c0a980c3013603340e8816f0456004402780531f3e080c77d407b80a2068a03ac5a501fd017e00a801280a3054c0af819501da01f2024c0750151011e1b792530742293a017c7350175009e18a800c8047001401780730046009c022c02d010a00f2021c1311289009e03c8005004e06548b5802c80570e7c015401d8322007201ec219001100ee2aa8096806b140c0ae8140805f009c2aa8475083e03f403d4027800a0292009c0b108e1001600284230aba00f420f8687034201e405b809b0092359c00880510075001604d80430aba00f4343823508ea02b40a98195000a03740088f390342020c02f40058232068410380c7008e09ac06e825d0926020c04040039a0a11940018cfd000a004c6918229004e087c0044027800633f400280131a4608a466f80450c260c5c69340139a0a016c2ec85dd1a4a004c6904005998e011412b8d048007088404880050442000c01681a101ba163c2ab8119004e15c40de802f001a073401a820105520fa2017c04506de0dc41b98d1d1a2a0aa412f40278006004c10e8008800b08840018013005a0684022855b001208742b880dd0b1e069c0438d14800734946828221198e00b404780050d2a196c0508003005e117c68f8d6701b63482009cd05198e027c69180dd014a154402282570ad2356466880e7011a01fc68e83eb0512004c0138d670cb6347c35180a31e4a076c0d4401381ce117c00980030352196c0ed86a31e49027e6828045198e095c2b4858f01c603a4668848d014e027c2e88cfd005a11d4156808f1a3e096405740e99a0a331c07380ad013d038e2a580e2813f152c7154027808a095c04f8f2d1a3e009c7d040e388be38aa057cd1d1a0a011412b81f7045233f467683710339027e0178f2c810f02bc043407580ea10cc04f40e1806609aa06dc5db00b500ee0c984a503be00ec02486110439036601980ba81a300340be83a11385025e23a841e810f0dcc00640298e6a021a006c119001a00a406d8bc28053025c08c800d005203645e240298052026408c800d01c2034485b8bbc81c300a40568119001a38bc5dd40d180b6200457c8bbe812f00a4056805b0132003408c809701a200a40708096805300340c8800d023200a2070c00d0232036e0c68a4081b30634521406f80de137a06bc50b1ff1003600a800d136a035c08c895481af26ac1d3818f136e02644d880ad08a103461d382248017002c07881af005a478c8b5409781322ef402d8b69178602b4032828d177501b604b8010804b00cc03680248183129401d405b8232016a05dc0e10df102e60708d5c80e3038406b401380e2004a056c49d0025026624b801280db01b400940978182004a048c1e30061022657d89c480f710c420d40238886008a039c445004501c624d802280df) (ReplayFast.packedGroup 5 0x3e2003c00100c2008c06881190b7a02ec2c785530116003c00380bd01320054810800b000202b406387251eb61c8c7b491fd07da0402007c0570b99001e00580010b7a034405e8099015a031c3928ee51eb6407406180268007005400185530aaa022c08c800f000e0002007c00b0002005408c80a5001a026c032839f02120dd400b40038232028c2988003001e00340258012802f264c0c68a1a80270004030800d073e019408c801700460094024400f8002005408c80078322063c4a84003801600042ba80a30b2a034408c800d01da02b403281a9005a005c05f4001800230440018c0b002a00ac4e240038016000460880a5001a000c1d080070046022c306805a800700040508c108003002c00a8001001e26fc4e1801b0005003e00080150f2600642528013000602e400780b68027000400a899d0232005400c800d0002255c0b180128033002c08c800d0002006400a8957013226f403480308033000400a89c2800700044e18057003e26f2000c1190002000c0328019003e0304524401f801603740324019826a004a001c00b003200040018a4f180602c4377874d01de0032001c00b01721394052850d0c3e000c04d811b005e00cc5ff883b005218bc05b800d171201b40988017003e0d1a019c00b0a22113c05880d30dd6131c381815502a500be005861f014a037a00cc001032602e401240038016292405480e301e6292a000c135014e293c07f8057013200040018a4b094a03f4017860d0051000e527861f01fe037a000ca4f0c3e015c04c805d01fe000406f8a4a80031ecc52784a50002000c05b83550856010c512400b8016021408c800b00c60634005801500fd002e0058091003200ae067800c801700640058191001601840118193016e022c08c8065001a0094036839f0c26011c01940198016018400a808d0102008c08c807d078a026c00c8091016e022c309860d074e09540298049031e003403680168033002c00a8081023201f4084821a8017002c0448001002a020c006804f0099002e00580150105002e006800b020600aa005c039003200dc08c808f0236021c0a98099012a039c033806d00120744000800a80730064043802582a6026c004815f02ba009201bc0650033006400a818b010500ce00b8048801f10ac021400580021844007861500c2022c00280b2801f00dc00a82630136003c028803300dd003e0008061074e00dc00a86190136008c01d80390322063c08c800f12be006e2fb801a80773e7c03c826309b604640758af700e100ce0198cd2806f00dc00080610c32008c1d3809b0232064c032800d0156054c01f80e10092)) (q (ReplayFast.packedGroup 3 0x9200ec06500370464002400b889e002a001c00313d5006600189de802f000c4cb400187820002009c00314d500460018a1e801f000c53c400580be000e0058001000601ac286800f001a054c1cf80c30c4205540028736801f00040308022800f063400040038002002c001801d0019000e001800d00020194030802302a6000400580c30e6e18841cf80ad0a1a0554002c00b013a01dc020846300b1000e0008003000e02e40c9800d004a054c0368011000a074405f80cd0041001e000800b0006001c0308023014a02640078013001a0e7c0ac4013802a0464000818f1be1003e0008061019612e408a8193006a) (ReplayFast.packedGroup 2 0x930036005400081190006005c00380108007054c0c98009003e01b40e880cd01e2015406d8044800304640028001000602640094003800a0004005801c8003005400e80070002026400c80f500f602d437792010005002e005842700f611ec377874d001e02bc006401f8326))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28449 : (runProg 6 (evenMask 217) (s28449,get4 s28449 0) p28449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s28449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4408 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z5212 u96 96),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5770 u96 96) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u43 Z3016 43),Z7466,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z188,(R (R Z4714 u120 120) u126 126),Z188,Z188⟩,⟨Z1152,Z5319,Z1152,Z1152⟩,⟨(R Z2021 u40 40),Z6422,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3495,Z7708,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z440 65),Z4841,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1314 26),(R Z5463 u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 Z2324 109),Z6810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3718⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4962 u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1496,(R Z5661 u126 126),Z1496,Z1496⟩,⟨(R u124 Z2663 124),(R Z7031 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4512 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z5234 u127 127),Z1042,Z1042⟩,⟨Z1781,(R Z5805 u126 126),Z1781,Z1781⟩,⟨(R u45 Z3115 45),Z7541,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z268 u14 14),Z4745,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1188,(R Z5363 u96 96),Z1188,Z1188⟩,⟨(R (R u104 Z2098 104) u120 120),Z6538,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨Z3546,Z7763,Z3546,Z3546⟩⟩,⟨⟨(R u107 Z542 107),(R Z4861 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,(R Z5484 u120 120),Z1360,Z1360⟩,⟨(R u113 Z2509 113),Z6843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4994,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1526 26),(R Z5685 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2734,(R Z7228 u88 88),Z2734,Z2734⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4574 u96 96) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,(R Z5266 u126 126),Z1098,Z1098⟩,⟨(R u104 Z1870 104),(R Z5842 u127 127),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z3237,Z7627,Z3237,Z3237⟩⟩,⟨⟨Z332,(R Z4783 u127 127),Z332,Z332⟩,⟨Z1207,(R Z5401 u126 126),Z1207,Z1207⟩,⟨(R u43 Z2212 43),(R Z6716 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩,⟨⟨Z589,(R Z4890 u120 120),Z589,Z589⟩,⟨Z1404,Z5525,Z1404,Z1404⟩,⟨(R u49 Z2526 49),(R Z6891 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3878⟩,⟨⟨Z957,(R (R Z5017 u96 96) u120 120),Z957,Z957⟩,⟨Z1580,(R (R Z5713 u96 96) u120 120),Z1580,Z1580⟩,⟨Z2793,Z7406,Z2793,Z2793⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨Z161,(R Z4636 u120 120),Z161,Z161⟩,⟨Z1114,(R Z5288 u120 120),Z1114,Z1114⟩,⟨Z1949,(R Z6090 u70 70),Z1949,Z1949⟩,⟨Z3388,(R Z7663 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z353,Z4807,Z353,Z353⟩,⟨Z1223,(R Z5430 u127 127),Z1223,Z1223⟩,⟨(R u43 Z2244 43),Z6784,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3674⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4933 u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1427 26),Z5560,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2575,(R (R Z6972 u70 70) u88 88),Z2575,Z2575⟩,Z4002⟩,⟨⟨Z992,(R Z5041 u127 127),Z992,Z992⟩,⟨Z1615,(R Z5742 u127 127),Z1615,Z1615⟩,⟨(R (R Z2864 u40 40) u64 64),Z7434,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4474 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5216,Z1019,Z1019⟩,⟨Z1731,(R (R Z5777 u96 96) u126 126),Z1731,Z1731⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7502 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z192,(R (R Z4730 u126 126) u127 127),Z192,Z192⟩,⟨Z1156,(R Z5325 u126 126),Z1156,Z1156⟩,⟨(R u104 Z2028 104),Z6442,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z4847 u126 126),Z459,Z459⟩,⟨(R u26 Z1318 26),(R Z5467 u96 96),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2334 45),(R Z6821 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3735⟩,⟨⟨(R Z776 u111 111),Z4968,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1501,(R Z5665 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2682 49),(R Z7114 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1071,Z5250,Z1071,Z1071⟩,⟨(R u107 Z1819 107),(R (R Z5816 u126 126) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u109 Z3150 109),Z7561,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z273 u14 14),Z4768,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1192,(R Z5374 u96 96),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6569,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3564,Z7773,Z3564,Z3564⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4867 u96 96) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1382,(R Z5490 u120 120),Z1382,Z1382⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3829⟩,⟨⟨Z883,(R Z5001 u127 127),Z883,Z883⟩,⟨Z1534,(R Z5691 u126 126),Z1534,Z1534⟩,⟨Z2754,Z7248,Z2754,Z2754⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4586 u96 96) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5270 u96 96),Z1102,Z1102⟩,⟨(R u104 Z1882 104),(R (R Z5858 u120 120) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z3328,(R Z7641 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z341,(R Z4789 u96 96),Z341,Z341⟩,⟨Z1211,(R (R Z5413 u120 120) u126 126),Z1211,Z1211⟩,⟨(R u43 Z2218 43),(R Z6722 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3632,Z7843,Z3632,Z3632⟩⟩,⟨⟨Z605,(R (R Z4900 u120 120) u127 127),Z605,Z605⟩,⟨Z1410,(R Z5532 u96 96),Z1410,Z1410⟩,⟨(R u49 Z2531 49),(R (R Z6934 u70 70) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3882⟩,⟨⟨Z968,Z5022,Z968,Z968⟩,⟨Z1584,(R Z5723 u126 126),Z1584,Z1584⟩,⟨Z2807,Z7413,Z2807,Z2807⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z167,Z4650,Z167,Z167⟩,⟨Z1126,(R Z5294 u120 120),Z1126,Z1126⟩,⟨(R Z1964 u40 40),Z6202,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z3436,(R Z7682 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u16 Z358 16),Z4814,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1255 26),Z5446,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2299 45),Z6790,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3680⟩,⟨⟨(R u78 Z703 78),Z4940,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u124 Z1449 124),Z5566,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2602 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4011 u96 96)⟩,⟨⟨Z996,(R (R Z5053 u120 120) u127 127),Z996,Z996⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z5753 u96 96),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u113 Z2928 113),Z7442,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z5223,Z1030,Z1030⟩,⟨Z1756,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1756,Z1756⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7512,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u1 Z206 1),Z4736,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5334,Z1161,Z1161⟩,⟨(R Z2048 u111 111),(R Z6459 u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3519,Z7741,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z496 78),Z4851,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1322 26),Z5473,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6826 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3765⟩,⟨⟨(R u16 Z794 16),Z4972,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1514,(R (R Z5671 u96 96) u127 127),Z1514,Z1514⟩,⟨(R u113 Z2712 113),Z7164,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4552 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R Z5256 u126 126),Z1089,Z1089⟩,⟨Z1837,(R Z5824 u120 120),Z1837,Z1837⟩,⟨(R Z3180 u64 64),(R Z7570 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z310,Z4773,Z310,Z310⟩,⟨(R Z1196 u88 88),(R (R Z5380 u96 96) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,Z6613,Z2177,Z2177⟩,⟨Z3575,Z7787,Z3575,Z3575⟩⟩,⟨⟨(R u107 Z558 107),Z4876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1391,(R Z5497 u126 126),Z1391,Z1391⟩,⟨(R u113 Z2517 113),Z6854,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3861⟩,⟨⟨Z922,Z5005,Z922,Z922⟩,⟨Z1572,(R Z5697 u127 127),Z1572,Z1572⟩,⟨Z2779,Z7261,Z2779,Z2779⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,(R (R Z5276 u96 96) u127 127),Z1106,Z1106⟩,⟨(R u45 Z1904 45),Z5970,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z3357,(R Z7648 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z345,(R Z4798 u127 127),Z345,Z345⟩,⟨Z1215,Z5420,Z1215,Z1215⟩,⟨(R u43 Z2224 43),Z6738,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3641⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4923,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u26 Z1414 26),(R Z5543 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u113 Z2552 113),(R Z6942 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3886⟩,⟨⟨Z983,Z5029,Z983,Z983⟩,⟨Z1588,(R Z5730 u126 126),Z1588,Z1588⟩,⟨(R Z2836 u120 120),(R Z7423 u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩,Z4290⟩⟩,⟨⟨⟨Z176,(R Z4666 u126 126),Z176,Z176⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5301 u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u104 Z1970 104),Z6334,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z3464,Z7690,Z3464,Z3464⟩⟩,⟨⟨Z365,Z4819,Z365,Z365⟩,⟨(R Z1302 u90 90),(R Z5452 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2307 45),Z6796,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3686⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z4950 u126 126),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1468,(R Z5576 u127 127),Z1468,Z1468⟩,⟨(R u113 Z2614 113),(R Z6993 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4024⟩,⟨⟨Z1000,Z5197,Z1000,Z1000⟩,⟨(R u16 Z1631 16),(R (R Z5759 u96 96) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2946,Z7449,Z2946,Z2946⟩,(R Z4363 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4500 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5228,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1775,Z5796,Z1775,Z1775⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7526,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4741 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1173,(R Z5353 u96 96),Z1173,Z1173⟩,⟨(R u112 (R u104 Z2086 104) 112),(R Z6482 u88 88),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,⟨Z3531,Z7746,Z3531,Z3531⟩⟩,⟨⟨Z512,(R Z4857 u126 126),Z512,Z512⟩,⟨(R u26 Z1326 26),(R Z5479 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u49 Z2505 49),Z6837,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4978 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,(R Z5679 u127 127),Z1518,Z1518⟩,⟨(R u113 Z2719 113),Z7193,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4560 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1094,Z5260,Z1094,Z1094⟩,⟨(R Z1859 u40 40),(R (R Z5834 u120 120) u127 127),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z3232 u64 64),Z7593,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z323,Z4777,Z323,Z323⟩,⟨Z1200,Z5391,Z1200,Z1200⟩,⟨(R (R Z2203 u108 108) u110 110),Z6674,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z576 16),Z4883,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1397,(R (R Z5508 u126 126) u127 127),Z1397,Z1397⟩,⟨Z2522,Z6874,Z2522,Z2522⟩,Z3874⟩,⟨⟨(R Z933 u90 90),(R Z5012 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1576,(R Z5708 u96 96),Z1576,Z1576⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7399 u88 88),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z4226⟩⟩,⟨⟨⟨Z141,Z4624,Z141,Z141⟩,⟨Z1110,(R Z5283 u126 126),Z1110,Z1110⟩,⟨(R u109 Z1930 109),Z6010,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z3375,(R Z7653 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z349,(R Z4803 u96 96),Z349,Z349⟩,⟨Z1219,Z5424,Z1219,Z1219⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3656⟩,⟨⟨(R u45 Z638 45),Z4928,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1419,(R (R Z5549 u96 96) u126 126),Z1419,Z1419⟩,⟨(R u113 Z2556 113),(R Z6961 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3983⟩,⟨⟨Z988,(R Z5035 u127 127),Z988,Z988⟩,⟨Z1592,(R Z5736 u126 126),Z1592,Z1592⟩,⟨Z2844,(R Z7429 u88 88),Z2844,Z2844⟩,Z4324⟩⟩,⟨⟨⟨Z181,(R Z4680 u120 120),Z181,Z181⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5312 u126 126) u127 127),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1996,Z6406,Z1996,Z1996⟩,⟨Z3471,Z7697,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4825 u127 127),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1309 26),Z5456,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2311 45),Z6803,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3710⟩,⟨⟨(R u16 Z726 16),(R Z4956 u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1489,(R Z5653 u96 96),Z1489,Z1489⟩,⟨Z2640,(R Z7005 u70 70),Z2640,Z2640⟩,(R Z4035 u120 120)⟩,⟨⟨Z1005,(R Z5207 u127 127),Z1005,Z1005⟩,⟨(R u16 Z1642 16),(R (R Z5764 u96 96) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u124 Z2975 124),Z7459,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4414 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1014,Z5213,Z1014,Z1014⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5772 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u43 Z3018 43),Z7470,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z189,(R (R Z4716 u120 120) u126 126),Z189,Z189⟩,⟨Z1153,Z5320,Z1153,Z1153⟩,⟨(R u104 Z2023 104),Z6430,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z3498,Z7709,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z446 65),Z4842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1315 26),(R Z5464 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3719⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4964 u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1497,(R Z5662 u127 127),Z1497,Z1497⟩,⟨(R u124 Z2669 124),(R Z7070 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4514 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z5247,Z1063,Z1063⟩,⟨Z1782,(R Z5806 u127 127),Z1782,Z1782⟩,⟨(R u45 Z3117 45),Z7543,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4747 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1189,(R Z5371 u126 126),Z1189,Z1189⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6553,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩,⟨⟨(R u107 Z545 107),(R Z4862 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1362,(R Z5486 u126 126),Z1362,Z1362⟩,⟨(R u113 Z2510 113),Z6844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4995,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1528,(R Z5686 u127 127),Z1528,Z1528⟩,⟨Z2748,(R Z7234 u88 88),Z2748,Z2748⟩,(R Z4117 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4576 u96 96) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,(R Z5267 u127 127),Z1099,Z1099⟩,⟨(R u104 Z1875 104),(R (R Z5848 u120 120) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z3318,(R Z7633 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z334,Z4784,Z334,Z334⟩,⟨Z1208,(R Z5404 u120 120),Z1208,Z1208⟩,⟨(R u43 Z2213 43),(R Z6718 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3617,Z7812,Z3617,Z3617⟩⟩,⟨⟨Z593,(R Z4892 u126 126),Z593,Z593⟩,⟨Z1407,(R Z5528 u120 120),Z1407,Z1407⟩,⟨(R u49 Z2528 49),(R Z6892 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3879⟩,⟨⟨Z958,(R (R Z5019 u96 96) u126 126),Z958,Z958⟩,⟨Z1581,(R (R Z5715 u96 96) u126 126),Z1581,Z1581⟩,⟨Z2795,Z7408,Z2795,Z2795⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨Z162,(R Z4644 u126 126),Z162,Z162⟩,⟨Z1115,(R Z5290 u126 126),Z1115,Z1115⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨Z3432,(R Z7664 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z354,(R Z4809 u120 120),Z354,Z354⟩,⟨Z1224,Z5443,Z1224,Z1224⟩,⟨(R u43 Z2246 43),Z6785,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3675⟩,⟨⟨(R u109 Z657 109),(R Z4935 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1430,(R Z5562 u120 120),Z1430,Z1430⟩,⟨(R u49 Z2576 49),(R (R Z6973 u70 70) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4004⟩,⟨⟨Z993,(R Z5043 u120 120),Z993,Z993⟩,⟨(R (R Z1620 u96 96) u127 127),(R (R Z5748 u120 120) u126 126),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7435,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4476 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z5218 u120 120),Z1024,Z1024⟩,⟨Z1742,(R (R Z5778 u96 96) u127 127),Z1742,Z1742⟩,⟨(R u107 Z3041 107),(R Z7504 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z193,(R (R Z4732 u126 126) u127 127),Z193,Z193⟩,⟨Z1158,(R Z5326 u127 127),Z1158,Z1158⟩,⟨(R u104 Z2029 104),(R Z6450 u88 88),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z3506,Z7737,Z3506,Z3506⟩⟩,⟨⟨(R u26 Z475 26),(R Z4848 u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1319 26),(R (R Z5469 u96 96) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2335 45),(R Z6822 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3739⟩,⟨⟨(R u16 Z782 16),(R Z4969 u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1503,(R Z5666 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2688 49),Z7132,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z5251,Z1072,Z1072⟩,⟨(R u107 Z1828 107),Z5817,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u109 Z3151 109),(R Z7567 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z300,Z4769,Z300,Z300⟩,⟨Z1193,(R Z5375 u96 96),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6570,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3566,Z7774,Z3566,Z3566⟩⟩,⟨⟨(R u107 Z554 107),Z4870,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1383,(R Z5492 u126 126),Z1383,Z1383⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3830⟩,⟨⟨(R u26 Z894 26),(R Z5002 u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1537 26),(R Z5692 u127 127),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨Z2757,Z7249,Z2757,Z2757⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4588 u96 96) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,(R Z5271 u96 96),Z1103,Z1103⟩,⟨(R Z1887 u108 108),(R (R Z5859 u120 120) u127 127),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z3337,(R Z7643 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z342,Z4793,Z342,Z342⟩,⟨Z1212,(R (R Z5414 u120 120) u127 127),Z1212,Z1212⟩,⟨(R u43 Z2221 43),(R Z6723 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3633,Z7849,Z3633,Z3633⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4903 u126 126) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1411,(R Z5538 u120 120),Z1411,Z1411⟩,⟨(R u113 Z2549 113),(R Z6936 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3883⟩,⟨⟨Z970,(R Z5025 u120 120),Z970,Z970⟩,⟨Z1585,(R Z5724 u127 127),Z1585,Z1585⟩,⟨Z2809,Z7414,Z2809,Z2809⟩,Z4254⟩⟩,⟨⟨⟨Z172,Z4652,Z172,Z172⟩,⟨Z1128,(R Z5296 u126 126),Z1128,Z1128⟩,⟨(R Z1966 u40 40),Z6298,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z3437,(R Z7683 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z359,Z4815,Z359,Z359⟩,⟨(R u26 Z1261 26),Z5447,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 Z2300 45),Z6791,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3682⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4942 u96 96),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u124 Z1459 124),(R Z5570 u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2604 113),(R (R Z6979 u70 70) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4012 u96 96)⟩,⟨⟨Z997,(R (R Z5056 u126 126) u127 127),Z997,Z997⟩,⟨Z1627,(R Z5754 u96 96),Z1627,Z1627⟩,⟨(R u113 Z2934 113),Z7444,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5224,Z1031,Z1031⟩,⟨Z1768,Z5790,Z1768,Z1768⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7514,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z231 65),Z4737,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,(R Z5336 u120 120),Z1164,Z1164⟩,⟨(R u112 (R u104 Z2077 104) 112),(R Z6462 u88 88),(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨Z3521,Z7743,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z498 78),Z4852,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1323 26),Z5474,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6827 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3769⟩,⟨⟨(R (R u16 (R Z799 u14 14) 16) u48 48),Z4973,(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R u16 (R Z799 u14 14) 16) u48 48)⟩,⟨Z1515,Z5673,Z1515,Z1515⟩,⟨(R u113 Z2713 113),(R Z7190 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1090,(R Z5257 u127 127),Z1090,Z1090⟩,⟨Z1853,(R Z5826 u126 126),Z1853,Z1853⟩,⟨(R Z3181 u64 64),(R Z7574 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z318,(R Z4774 u96 96),Z318,Z318⟩,⟨(R Z1197 u88 88),(R (R Z5381 u96 96) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,Z6614,Z2178,Z2178⟩,⟨Z3579,Z7788,Z3579,Z3579⟩⟩,⟨⟨Z559,Z4877,Z559,Z559⟩,⟨Z1392,(R Z5498 u127 127),Z1392,Z1392⟩,⟨(R u113 Z2518 113),Z6858,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3866⟩,⟨⟨(R Z930 u90 90),(R Z5008 u120 120),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,(R (R Z5703 u120 120) u126 126),Z1573,Z1573⟩,⟨(R (R Z2781 u120 120) u126 126),Z7263,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4606 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5277,Z1107,Z1107⟩,⟨(R u45 Z1905 45),Z5978,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z3359,(R Z7649 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z346,Z4799,Z346,Z346⟩,⟨Z1216,(R Z5421 u96 96),Z1216,Z1216⟩,⟨(R u43 Z2225 43),Z6739,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3652⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4925,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u26 Z1415 26),(R Z5544 u96 96),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2553 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3973⟩,⟨⟨Z984,Z5030,Z984,Z984⟩,⟨Z1589,(R Z5731 u127 127),Z1589,Z1589⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z7424 u88 88),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩,(R Z4306 u126 126)⟩⟩,⟨⟨⟨Z177,(R Z4668 u126 126),Z177,Z177⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5302 u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u104 Z1972 104),Z6350,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z3465,Z7692,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z367 16),Z4820,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1304 u90 90),(R Z5453 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2308 45),Z6797,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3688⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4951 u127 127),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1471,(R (R Z5582 u120 120) u126 126),Z1471,Z1471⟩,⟨(R u113 Z2617 113),(R Z6997 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4026⟩,⟨⟨Z1001,(R Z5198 u96 96),Z1001,Z1001⟩,⟨(R u16 Z1633 16),(R (R Z5760 u96 96) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u26 Z2953 26),Z7451,(R u26 Z2953 26),(R u26 Z2953 26)⟩,(R Z4364 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4506 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,Z5229,Z1039,Z1039⟩,⟨Z1778,(R Z5800 u126 126),Z1778,Z1778⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7531,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4742,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,Z5357,Z1185,Z1185⟩,⟨(R u104 Z2088 104),Z6501,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z3536,Z7750,Z3536,Z3536⟩⟩,⟨⟨(R u43 Z519 43),(R Z4858 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),(R Z5480 u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2506 113),Z6839,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4991,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1519,Z5680,Z1519,Z1519⟩,⟨(R u113 Z2720 113),Z7200,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4562 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5261,Z1095,Z1095⟩,⟨(R Z1862 u40 40),(R (R Z5837 u126 126) u127 127),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z3234 u64 64),Z7601,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z328,Z4778,Z328,Z328⟩,⟨Z1203,(R Z5395 u126 126),Z1203,Z1203⟩,⟨(R (R Z2204 u108 108) u110 110),Z6678,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨Z3613,Z7800,Z3613,Z3613⟩⟩,⟨⟨(R u16 Z577 16),(R Z4885 u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1398,Z5521,Z1398,Z1398⟩,⟨(R u49 Z2523 49),Z6875,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3875⟩,⟨⟨(R Z934 u90 90),(R Z5013 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1577,(R Z5709 u96 96),Z1577,Z1577⟩,⟨(R (R Z2786 u120 120) u126 126),Z7401,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z4228⟩⟩,⟨⟨⟨Z158,Z4626,Z158,Z158⟩,⟨Z1111,(R Z5284 u127 127),Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z6050 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z3378,(R Z7656 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z350,Z4804,Z350,Z350⟩,⟨Z1220,Z5425,Z1220,Z1220⟩,⟨(R u107 Z2239 107),(R Z6781 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3658⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4929,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1421,(R (R Z5550 u96 96) u127 127),Z1421,Z1421⟩,⟨(R u113 Z2557 113),(R Z6962 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3984⟩,⟨⟨Z989,Z5036,Z989,Z989⟩,⟨Z1609,(R Z5737 u127 127),Z1609,Z1609⟩,⟨Z2847,(R Z7430 u88 88),Z2847,Z2847⟩,(R Z4330 u96 96)⟩⟩,⟨⟨⟨Z182,(R Z4688 u126 126),Z182,Z182⟩,⟨Z1148,Z5315,Z1148,Z1148⟩,⟨(R Z2017 u40 40),Z6410,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3488,Z7701,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z414 1),Z4838,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1310 26),Z5457,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2312 45),(R Z6806 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3712⟩,⟨⟨(R u16 Z732 16),Z4957,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨Z2647,(R Z7012 u70 70),Z2647,Z2647⟩,(R Z4036 u120 120)⟩,⟨⟨Z1006,Z5208,Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R (R Z5766 u96 96) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u124 Z2986 124),Z7463,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4382 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4420 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,Z5214,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5773 u96 96) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7480,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z190,(R (R Z4718 u120 120) u127 127),Z190,Z190⟩,⟨Z1154,Z5321,Z1154,Z1154⟩,⟨(R u104 Z2025 104),Z6434,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z449 65),Z4843,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1316 26),(R Z5465 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2327 109),(R Z6819 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3722⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4965 u127 127),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1498,(R Z5663 u96 96),Z1498,Z1498⟩,⟨(R u124 Z2674 124),(R Z7108 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4516 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R Z5248 u96 96),Z1065,Z1065⟩,⟨Z1784,(R (R Z5812 u120 120) u126 126),Z1784,Z1784⟩,⟨(R u45 Z3119 45),Z7544,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4749 u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1190,(R Z5372 u127 127),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6554,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3551,Z7771,Z3551,Z3551⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4864 u96 96) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1365,(R Z5487 u127 127),Z1365,Z1365⟩,⟨(R u113 Z2511 113),Z6845,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4998 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1530 26),Z5687,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2749,Z7238,Z2749,Z2749⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4582 u96 96) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1100,(R Z5268 u96 96),Z1100,Z1100⟩,⟨(R u104 Z1876 104),(R (R Z5849 u120 120) u127 127),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z3319,(R Z7639 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z336,Z4785,Z336,Z336⟩,⟨Z1209,(R Z5406 u126 126),Z1209,Z1209⟩,⟨(R u43 Z2214 43),(R (R Z6719 u70 70) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3619,Z7813,Z3619,Z3619⟩⟩,⟨⟨Z594,(R Z4893 u127 127),Z594,Z594⟩,⟨Z1408,(R Z5530 u126 126),Z1408,Z1408⟩,⟨(R u49 Z2529 49),(R Z6893 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3880⟩,⟨⟨Z959,(R (R Z5020 u96 96) u127 127),Z959,Z959⟩,⟨Z1582,(R (R Z5716 u96 96) u127 127),Z1582,Z1582⟩,⟨Z2796,(R Z7411 u88 88),Z2796,Z2796⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4646 u127 127),Z164,Z164⟩,⟨Z1119,(R Z5291 u127 127),Z1119,Z1119⟩,⟨Z1961,(R Z6122 u88 88),Z1961,Z1961⟩,⟨Z3433,(R Z7678 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u16 Z355 16),(R Z4811 u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1226,(R Z5444 u96 96),Z1226,Z1226⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3677⟩,⟨⟨(R u109 Z659 109),(R Z4936 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,(R Z5564 u126 126),Z1447,Z1447⟩,⟨(R u49 Z2579 49),(R (R Z6974 u70 70) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4008⟩,⟨⟨Z994,(R Z5046 u127 127),Z994,Z994⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5749 u120 120) u127 127),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7436,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5220 u126 126),Z1025,Z1025⟩,⟨Z1754,(R (R (R Z5784 u96 96) u120 120) u126 126),Z1754,Z1754⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7507 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u1 Z195 1),Z4734,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1159,Z5328,Z1159,Z1159⟩,⟨(R u104 Z2032 104),(R Z6454 u88 88),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z3510,Z7738,Z3510,Z3510⟩⟩,⟨⟨(R u78 Z486 78),(R Z4849 u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1320 26),(R (R Z5471 u96 96) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2337 45),(R Z6824 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3756⟩,⟨⟨(R u16 Z783 16),Z4970,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1507,(R (R Z5668 u96 96) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2694 49),Z7141,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4540 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,Z5252,Z1078,Z1078⟩,⟨(R u107 Z1830 107),(R Z5821 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7568 u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z308,Z4770,Z308,Z308⟩,⟨Z1194,(R Z5376 u96 96),Z1194,Z1194⟩,⟨Z2175,Z6585,Z2175,Z2175⟩,⟨Z3572,Z7778,Z3572,Z3572⟩⟩,⟨⟨(R u107 Z556 107),(R Z4874 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,(R Z5493 u127 127),Z1385,Z1385⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3831⟩,⟨⟨Z906,Z5003,Z906,Z906⟩,⟨(R u78 Z1553 78),(R Z5694 u120 120),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2759,Z7253,Z2759,Z2759⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4594,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,(R (R Z5273 u96 96) u120 120),Z1104,Z1104⟩,⟨Z1890,(R (R Z5862 u126 126) u127 127),Z1890,Z1890⟩,⟨Z3351,(R Z7644 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z343,(R Z4795 u120 120),Z343,Z343⟩,⟨Z1213,(R (R Z5417 u126 126) u127 127),Z1213,Z1213⟩,⟨(R u43 Z2222 43),(R Z6727 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3635⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4921,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1412,(R Z5540 u126 126),Z1412,Z1412⟩,⟨(R u113 Z2550 113),(R Z6937 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3884⟩,⟨⟨Z971,(R Z5027 u126 126),Z971,Z971⟩,⟨Z1586,Z5726,Z1586,Z1586⟩,⟨(R (R Z2834 u120 120) u127 127),Z7415,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,Z4256⟩⟩,⟨⟨⟨Z173,(R Z4658 u120 120),Z173,Z173⟩,⟨Z1130,(R Z5297 u127 127),Z1130,Z1130⟩,⟨(R Z1967 u40 40),(R Z6302 u88 88),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z3460,Z7688,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z361 16),(R Z4816 u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1293,Z5448,Z1293,Z1293⟩,⟨(R u45 Z2301 45),Z6793,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3683⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4944,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5573 u120 120),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u113 Z2605 113),(R Z6988 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4019⟩,⟨⟨Z998,Z5193,Z998,Z998⟩,⟨(R u16 Z1628 16),(R Z5755 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2937 113),Z7445,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4361 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R Z5225 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1772,(R Z5794 u126 126),Z1772,Z1772⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7522,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z4739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5338 u126 126),Z1167,Z1167⟩,⟨(R u112 (R u104 Z2080 104) 112),(R Z6477 u88 88),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,⟨Z3524,Z7744,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z503 78),Z4853,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1324 26),Z5475,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u49 Z2490 49),Z6829,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3774⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R Z4975 u120 120),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1516,(R Z5676 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2714 113),Z7191,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4556 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R Z5258 u96 96),Z1091,Z1091⟩,⟨Z1857,(R Z5827 u127 127),Z1857,Z1857⟩,⟨(R Z3182 u64 64),Z7584,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z320,Z4775,Z320,Z320⟩,⟨(R Z1198 u88 88),Z5384,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,Z6618,Z2180,Z2180⟩,⟨Z3589,Z7791,Z3589,Z3589⟩⟩,⟨⟨Z565,(R Z4881 u126 126),Z565,Z565⟩,⟨Z1394,(R (R Z5504 u120 120) u126 126),Z1394,Z1394⟩,⟨(R u113 Z2519 113),Z6859,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3868⟩,⟨⟨(R Z931 u90 90),(R Z5010 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1574,(R (R Z5704 u120 120) u127 127),Z1574,Z1574⟩,⟨(R (R Z2782 u120 120) u126 126),Z7267,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4608 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5278,Z1108,Z1108⟩,⟨(R u109 Z1924 109),(R Z5982 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z3372,(R Z7650 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z347,Z4801,Z347,Z347⟩,⟨Z1217,Z5422,Z1217,Z1217⟩,⟨(R u107 Z2232 107),Z6755,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3653⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u26 Z1416 26),(R Z5545 u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u113 Z2554 113),(R Z6949 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3975⟩,⟨⟨Z985,(R Z5032 u120 120),Z985,Z985⟩,⟨Z1590,Z5732,Z1590,Z1590⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z7425 u88 88),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z178,(R Z4672 u127 127),Z178,Z178⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5308 u120 120) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 Z1981 104),(R Z6354 u88 88),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z3467,Z7693,Z3467,Z3467⟩⟩,⟨⟨(R u16 Z370 16),(R Z4822 u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1305 u90 90),(R Z5454 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2309 45),Z6798,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3707⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4952,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1487,(R (R Z5583 u120 120) u127 127),Z1487,Z1487⟩,⟨Z2628,(R Z6998 u70 70),Z2628,Z2628⟩,Z4028⟩,⟨⟨Z1002,Z5202,Z1002,Z1002⟩,⟨(R u16 Z1637 16),(R Z5761 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u26 Z2964 26),Z7456,(R u26 Z2964 26),(R u26 Z2964 26)⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4508 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),(R Z5231 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1779,(R Z5801 u127 127),Z1779,Z1779⟩,⟨Z3105,Z7534,Z3105,Z3105⟩⟩,⟨⟨(R Z244 u70 70),Z4743,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1186,(R Z5359 u120 120),Z1186,Z1186⟩,⟨(R u112 (R u104 Z2090 104) 112),Z6502,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨Z3540,Z7751,Z3540,Z3540⟩⟩,⟨⟨(R u43 Z522 43),(R Z4859 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1330 26),Z5481,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4992 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1520 26),Z5681,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2725 113),Z7205,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4564 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,Z5262,Z1096,Z1096⟩,⟨(R Z1863 u40 40),(R Z5839 u120 120),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z3235 u64 64),Z7608,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z329,(R Z4780 u120 120),Z329,Z329⟩,⟨Z1204,(R Z5396 u127 127),Z1204,Z1204⟩,⟨(R Z2205 u108 108),Z6690,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3614,Z7808,Z3614,Z3614⟩⟩,⟨⟨Z579,(R Z4887 u126 126),Z579,Z579⟩,⟨Z1400,(R Z5522 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6878,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3876⟩,⟨⟨Z936,(R Z5014 u96 96),Z936,Z936⟩,⟨Z1578,(R Z5710 u96 96),Z1578,Z1578⟩,⟨Z2787,Z7402,Z2787,Z2787⟩,Z4232⟩⟩,⟨⟨⟨Z159,Z4628,Z159,Z159⟩,⟨Z1112,Z5285,Z1112,Z1112⟩,⟨Z1939,(R (R Z6054 u70 70) u88 88),Z1939,Z1939⟩,⟨Z3380,(R Z7660 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z351,Z4805,Z351,Z351⟩,⟨Z1221,(R Z5427 u120 120),Z1221,Z1221⟩,⟨(R u107 Z2240 107),Z6782,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3671⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4930,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1424 26),(R Z5557 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2558 113),(R Z6963 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3990⟩,⟨⟨Z990,(R Z5038 u120 120),Z990,Z990⟩,⟨Z1610,(R Z5739 u120 120),Z1610,Z1610⟩,⟨Z2853,(R Z7431 u88 88),Z2853,Z2853⟩,(R Z4332 u96 96)⟩⟩,⟨⟨⟨Z184,(R Z4690 u127 127),Z184,Z184⟩,⟨Z1149,(R Z5317 u96 96),Z1149,Z1149⟩,⟨(R Z2018 u40 40),Z6414,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3489,Z7703,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z434 65),(R Z4839 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R Z5460 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2322 109),Z6808,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3713⟩,⟨⟨Z750,Z4958,Z750,Z750⟩,⟨Z1493,Z5656,Z1493,Z1493⟩,⟨(R Z2650 u60 60),(R Z7013 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(R Z4042 u126 126)⟩,⟨⟨Z1007,Z5210,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5767 u96 96) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7464,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4384 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z5215,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5775 u96 96) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7483,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z191,(R (R Z4720 u120 120) u127 127),Z191,Z191⟩,⟨Z1155,(R Z5323 u120 120),Z1155,Z1155⟩,⟨(R u104 Z2026 104),Z6438,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z3501,Z7727,Z3501,Z3501⟩⟩,⟨⟨Z455,(R Z4845 u120 120),Z455,Z455⟩,⟨(R u26 Z1317 26),(R Z5466 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6820 u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3733⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4967,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1499,(R Z5664 u96 96),Z1499,Z1499⟩,⟨(R Z2677 u120 120),(R Z7110 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨Z35,Z4520,Z35,Z35⟩,⟨Z1070,Z5249,Z1070,Z1070⟩,⟨(R u43 Z1789 43),(R (R Z5813 u120 120) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u45 Z3121 45),Z7558,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4750 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1191,(R Z5373 u96 96),Z1191,Z1191⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6558,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3563,Z7772,Z3563,Z3563⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4866 u96 96) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1532 26),(R Z5689 u120 120),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨Z2750,Z7246,Z2750,Z2750⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4584 u96 96) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5269 u96 96),Z1101,Z1101⟩,⟨Z1879,(R (R Z5852 u126 126) u127 127),Z1879,Z1879⟩,⟨Z3322,(R Z7640 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z340,Z4788,Z340,Z340⟩,⟨Z1210,(R Z5407 u127 127),Z1210,Z1210⟩,⟨(R u43 Z2217 43),(R Z6721 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3620,Z7815,Z3620,Z3620⟩⟩,⟨⟨Z599,(R (R Z4899 u120 120) u126 126),Z599,Z599⟩,⟨Z1409,(R Z5531 u127 127),Z1409,Z1409⟩,⟨(R u49 Z2530 49),(R Z6933 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3881⟩,⟨⟨Z967,Z5021,Z967,Z967⟩,⟨Z1583,(R Z5721 u120 120),Z1583,Z1583⟩,⟨Z2797,Z7412,Z2797,Z2797⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4648 u127 127),Z166,Z166⟩,⟨Z1121,Z5292,Z1121,Z1121⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨Z3434,(R Z7680 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z356,(R Z4812 u127 127),Z356,Z356⟩,⟨Z1254,Z5445,Z1254,Z1254⟩,⟨(R u45 Z2298 45),Z6789,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3679⟩,⟨⟨(R u109 Z660 109),Z4937,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 Z1448 124),(R Z5565 u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2588 49),(R (R Z6977 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4010 u96 96)⟩,⟨⟨Z995,(R (R Z5052 u120 120) u126 126),Z995,Z995⟩,⟨(R (R Z1622 u96 96) u127 127),(R (R Z5752 u126 126) u127 127),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u113 Z2924 113),Z7440,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4484,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,(R Z5221 u127 127),Z1029,Z1029⟩,⟨Z1755,(R (R (R Z5785 u96 96) u120 120) u127 127),Z1755,Z1755⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7510 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,(R Z5330 u96 96),Z1160,Z1160⟩,⟨Z2035,(R Z6457 u88 88),Z2035,Z2035⟩,⟨Z3517,Z7739,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z492 78),Z4850,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1321 26),(R (R Z5472 u96 96) u127 127),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6825 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3763⟩,⟨⟨(R u16 Z785 16),Z4971,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1513,(R (R Z5670 u96 96) u126 126),Z1513,Z1513⟩,⟨(R u113 Z2708 113),Z7149,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4550 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5254 u120 120),Z1082,Z1082⟩,⟨Z1833,(R Z5822 u127 127),Z1833,Z1833⟩,⟨(R Z3179 u64 64),(R Z7569 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z309,Z4772,Z309,Z309⟩,⟨(R Z1195 u88 88),(R (R Z5378 u96 96) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,Z6586,Z2176,Z2176⟩,⟨Z3574,Z7779,Z3574,Z3574⟩⟩,⟨⟨(R u107 Z557 107),(R Z4875 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1388,(R Z5495 u120 120),Z1388,Z1388⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3854⟩,⟨⟨Z921,Z5004,Z921,Z921⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5696 u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨Z2770,Z7255,Z2770,Z2770⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R (R Z5275 u96 96) u126 126),Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z3352,(R Z7647 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z344,(R Z4797 u126 126),Z344,Z344⟩,⟨Z1214,Z5419,Z1214,Z1214⟩,⟨(R u43 Z2223 43),(R Z6736 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3639⟩,⟨⟨(R Z615 u108 108),Z4922,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,(R Z5541 u127 127),Z1413,Z1413⟩,⟨(R u113 Z2551 113),(R Z6938 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3885⟩,⟨⟨Z979,(R Z5028 u127 127),Z979,Z979⟩,⟨Z1587,(R Z5728 u120 120),Z1587,Z1587⟩,⟨(R (R Z2835 u120 120) u127 127),Z7419,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4274 u96 96)⟩⟩,⟨⟨⟨Z175,(R Z4660 u120 120),Z175,Z175⟩,⟨Z1139,(R Z5299 u120 120),Z1139,Z1139⟩,⟨(R Z1969 u40 40),Z6330,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩,⟨⟨(R u16 Z364 16),Z4818,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1301 u90 90),(R Z5450 u120 120),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2306 45),(R Z6794 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3684⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4945,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1466,(R Z5575 u126 126),Z1466,Z1466⟩,⟨(R u113 Z2613 113),(R Z6992 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4023⟩,⟨⟨Z999,Z5196,Z999,Z999⟩,⟨Z1630,(R (R Z5757 u96 96) u120 120),Z1630,Z1630⟩,⟨Z2942,Z7448,Z2942,Z2942⟩,(R Z4362 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4498 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),Z5226,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1774,(R Z5795 u127 127),Z1774,Z1774⟩,⟨(R u124 Z3093 124),Z7523,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4740,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,(R Z5339 u127 127),Z1170,Z1170⟩,⟨(R u112 (R u104 Z2084 104) 112),(R Z6478 u88 88),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨Z3525,Z7745,Z3525,Z3525⟩⟩,⟨⟨(R Z509 u90 90),(R Z4855 u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1325 26),(R Z5477 u120 120),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u49 Z2495 49),Z6830,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3793⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u48 48),(R Z4977 u126 126),(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1517,(R Z5678 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2718 113),Z7192,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4558 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z5259,Z1093,Z1093⟩,⟨(R Z1858 u40 40),(R (R Z5833 u120 120) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z3184 u64 64),Z7589,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z321,Z4776,Z321,Z321⟩,⟨(R Z1199 u88 88),(R Z5389 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2202 u108 108) u110 110),Z6622,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨Z3591,Z7792,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z570 16),(R Z4882 u127 127),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1395,(R (R Z5505 u120 120) u127 127),Z1395,Z1395⟩,⟨(R u113 Z2521 113),Z6860,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3873⟩,⟨⟨Z932,(R Z5011 u127 127),Z932,Z932⟩,⟨Z1575,(R (R Z5707 u126 126) u127 127),Z1575,Z1575⟩,⟨(R Z2783 u120 120),Z7269,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4618 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,(R Z5281 u120 120),Z1109,Z1109⟩,⟨(R u109 Z1925 109),Z5990,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z3373,(R Z7652 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z348,Z4802,Z348,Z348⟩,⟨Z1218,Z5423,Z1218,Z1218⟩,⟨(R u107 Z2233 107),Z6760,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3654⟩,⟨⟨(R u45 Z634 45),(R Z4927 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1418,(R (R Z5547 u96 96) u120 120),Z1418,Z1418⟩,⟨(R u113 Z2555 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3976⟩,⟨⟨Z986,(R Z5034 u126 126),Z986,Z986⟩,⟨Z1591,(R Z5734 u120 120),Z1591,Z1591⟩,⟨Z2841,(R Z7426 u88 88),Z2841,Z2841⟩,Z4322⟩⟩,⟨⟨⟨Z179,(R Z4678 u120 120),Z179,Z179⟩,⟨(R Z1146 u70 70),(R (R Z5309 u120 120) u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6402 u88 88),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z3470,Z7695,Z3470,Z3470⟩⟩,⟨⟨(R u104 Z386 104),(R Z4824 u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1308 26),Z5455,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 Z2310 45),Z6801,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3708⟩,⟨⟨Z724,Z4954,Z724,Z724⟩,⟨Z1488,(R (R Z5586 u126 126) u127 127),Z1488,Z1488⟩,⟨Z2634,(R Z7001 u70 70),Z2634,Z2634⟩,(R Z4034 u120 120)⟩,⟨⟨Z1004,(R Z5206 u126 126),Z1004,Z1004⟩,⟨(R u16 Z1639 16),(R Z5762 u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u26 Z2965 26),Z7457,(R u26 Z2965 26),(R u26 Z2965 26)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4510 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),(R Z5233 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1780,(R Z5803 u120 120),Z1780,Z1780⟩,⟨(R u45 Z3108 45),Z7535,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z263,Z4744,Z263,Z263⟩,⟨Z1187,(R Z5361 u126 126),Z1187,Z1187⟩,⟨(R u112 (R u104 Z2093 104) 112),Z6537,(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,⟨Z3545,Z7759,Z3545,Z3545⟩⟩,⟨⟨(R u43 Z531 43),(R Z4860 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1333 26),Z5482,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4993,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1523,(R Z5683 u120 120),Z1523,Z1523⟩,⟨(R u113 Z2726 113),(R Z7227 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4568 u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1097,(R Z5264 u120 120),Z1097,Z1097⟩,⟨(R u104 Z1864 104),(R Z5841 u126 126),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R Z3236 u64 64),Z7609,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z331,(R Z4782 u126 126),Z331,Z331⟩,⟨Z1206,Z5397,Z1206,Z1206⟩,⟨(R u43 Z2210 43),(R Z6713 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3615,Z7809,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z582 16),(R Z4888 u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1403,Z5524,Z1403,Z1403⟩,⟨(R u49 Z2525 49),(R (R Z6889 u70 70) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3877⟩,⟨⟨Z941,(R Z5015 u96 96),Z941,Z941⟩,⟨Z1579,(R Z5711 u96 96),Z1579,Z1579⟩,⟨Z2789,Z7403,Z2789,Z2789⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨Z160,(R Z4634 u120 120),Z160,Z160⟩,⟨Z1113,Z5286,Z1113,Z1113⟩,⟨Z1943,(R Z6086 u70 70),Z1943,Z1943⟩,⟨Z3384,(R Z7662 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z352,Z4806,Z352,Z352⟩,⟨Z1222,(R Z5429 u126 126),Z1222,Z1222⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6783,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3672⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4931,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1425 26),(R Z5558 u127 127),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2574,(R Z6967 u70 70),Z2574,Z2574⟩,Z3992⟩,⟨⟨Z991,(R Z5040 u126 126),Z991,Z991⟩,⟨Z1612,(R Z5741 u126 126),Z1612,Z1612⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7432 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4334⟩⟩,⟨⟨⟨Z187,(R Z4692 u127 127),Z187,Z187⟩,⟨Z1150,Z5318,Z1150,Z1150⟩,⟨(R Z2020 u40 40),Z6418,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z3491,Z7707,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z437 65),Z4840,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1312 26),(R Z5462 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 Z2323 109),Z6809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3715⟩,⟨⟨Z764,Z4959,Z764,Z764⟩,⟨Z1494,(R Z5659 u120 120),Z1494,Z1494⟩,⟨Z2651,(R Z7018 u70 70),Z2651,Z2651⟩,(R Z4043 u126 126)⟩,⟨⟨Z1008,Z5211,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5768 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2999,Z7465,Z2999,Z2999⟩,(R Z4406 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28449 ok28449)
