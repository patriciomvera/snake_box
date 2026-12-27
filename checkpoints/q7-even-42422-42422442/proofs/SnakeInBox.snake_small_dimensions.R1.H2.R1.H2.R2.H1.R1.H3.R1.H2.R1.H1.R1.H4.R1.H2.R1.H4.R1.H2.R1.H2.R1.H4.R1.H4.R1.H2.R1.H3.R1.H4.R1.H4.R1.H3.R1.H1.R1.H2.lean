import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s40318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889492541) (lf 1062939679261163556) (lf 57349)) (node (lf 1351139265865973802) (lf 12886237248) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8412670172895966150788) (lf 8855274908481676066840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 950363986388828202) (lf 7852564517) (lf 7852564517))) (node (node (lf 109961364447366) (lf 141303419248833) (lf 7010555475006696325162) (lf 109961364447366)) (node (lf 131954281685166) (lf 878304193596047406) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323589) (lf 8855446048566051340318) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 7231862342004387381256) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3506487) (lf 1153018270220517424) (lf 10268893331)) (node (lf 35737953443865) (lf 112160387203096) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 9298059828740921819182) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184976) (lf 8707800026287440527368) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1400995) (lf 3195235) (lf 1099008059235991612) (lf 1400995)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 9298077857433082495048) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513108) (lf 9445498659048394145812) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1335435) (lf 1153060609606975724) (lf 9003074047650059616292) (lf 1335435)) (node (lf 61026049777679) (lf 16107044931) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 9150539907251877609496) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 950373882530496562) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3211529) (lf 8707691958588081111082) (lf 1171471)) (node (lf 16443187379) (lf 954870335869190202) (lf 16443187379) (lf 16443187379)) (node (lf 100949364644899552838074382) (lf 954863182198259752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152652) (lf 8781397851398063046664) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84628054252196339615170568) (lf 3506497) (lf 9445804919216218685488) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 123155906297886) (lf 16711622809) (lf 16711622809)) (node (lf 974871) (lf 9150449851752004452406) (lf 974871) (lf 974871)) (node (lf 141303419347177) (lf 6272631653468280750094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 127005875298439) (lf 3342703) (lf 9445777908613570691140) (lf 127005875298439)) (node (lf 70922862583869) (lf 136353133035596) (lf 70922862583869) (lf 70922862583869)) (node (lf 16980353237) (lf 9298167932724164952142) (lf 16980353237) (lf 16980353237)) (node (lf 70926621139049) (lf 9445777882225291624468) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1220741) (lf 140753999085758) (lf 9445525690541763067942) (lf 1220741)) (node (lf 96218744414351) (lf 1080971123154092056) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 6715398556030482104350) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 140746078969916) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1204243) (lf 3473695) (lf 9002866885365735079978) (lf 1204243)) (node (lf 34638441930791) (lf 1135014321366990912) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412361) (lf 1117002666804314152) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 7674638242969750470664) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 3440973) (lf 1098979471933276216) (lf 1302683)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 8265042167208377647162) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 9445498655749859262478) (lf 1990771) (lf 1990771))) (node (node (lf 31339370061861) (lf 3473785) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691389105) (lf 138555109113976) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589619408) (lf 936823495659749384) (lf 140752589619408) (lf 140752589619408)) (node (lf 141303956299961) (lf 7010528450110397169700) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 11208351879) (lf 17249050817) (lf 1071947978161750054) (lf 11208351879)) (node (lf 3288719401) (lf 1135014319085289502) (lf 3288719401) (lf 3288719401)) (node (lf 15772278987) (lf 7527109338470707314718) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621449416) (lf 6272532570977943535624) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10268876947) (lf 3244331) (lf 801737494722134064) (lf 10268876947)) (node (lf 135802102669479) (lf 1080987066810892384) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 7084369475098456277038) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 936823494652952584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014031999119) (lf 3359063) (lf 936856480001851452) (lf 105014031999119)) (node (lf 35738356146207) (lf 116560447045686) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564270233) (lf 9150485886046581620800) (lf 14564270233) (lf 14564270233)) (node (lf 13724936103172250566740) (lf 1071934784022216718) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 837765199679471754) (lf 10201096216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1613893) (lf 6862972505321892069400) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 90165524004900) (lf 1990891) (lf 1990891)) (node (lf 2056315) (lf 9445525689442251440164) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548883) (lf 114852675792889672658288700) (lf 7674701308757696561188) (lf 548883)) (node (lf 26941189349391) (lf 13423370312) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503794375) (lf 7822320290746845429784) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1062965521945559082) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171595) (lf 3219847) (lf 8781442906086034505770) (lf 1171595)) (node (lf 11289668611578869858322) (lf 1135002774548742190) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130306960629957) (lf 9298239963929923944478) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 8781388844198808289288) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671546515) (lf 3309881) (lf 8781505959779352690736) (lf 10671546515)) (node (lf 11511056563710617518104) (lf 131951596797976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974708232082422267924) (lf 9150593962542034059310) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111225898279995991730552880) (lf 8707908112678497615880) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10773348921001831055364) (lf 3178857) (lf 1153055653616320572) (lf 10773348921001831055364)) (node (lf 12819325111) (lf 138551351017536) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 8855446071655795523656) (lf 1810525) (lf 1810525)) (node (lf 8121147447) (lf 828743699323617300) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609204256988) (lf 6789167522324991524902) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 16644595832) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135754527527676485877828) (lf 9150666008041444212760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 950363987328352312) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3162383) (lf 855777391849996330) (lf 96217938911371)) (node (lf 12416491669) (lf 1080971125435793466) (lf 12416491669) (lf 12416491669)) (node (lf 113813078204559) (lf 1135007169977434152) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 765686707470549000) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 3195205) (lf 1044932977064640562) (lf 101715094446217)) (node (lf 34638710399027) (lf 11677319208) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 8855392018564662329398) (lf 2023641) (lf 2023641)) (node (lf 141303419347121) (lf 738668408241160206) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1035927981061849222) (lf 3482023) (lf 8781713156148537688168) (lf 1035927981061849222)) (node (lf 4362592305) (lf 131955220676686) (lf 4362592305) (lf 4362592305)) (node (lf 2072797) (lf 9298239993616737894484) (lf 2072797) (lf 2072797)) (node (lf 66528306077753) (lf 6789149506826970382372) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 70926889590881) (lf 8707664934791293583398) (lf 13221666949)) (node (lf 131403384971407) (lf 107212987236382) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 7527055295275178770462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 1062965523287736382) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013723795) (lf 3227941) (lf 8707800044979138199594) (lf 12013723795)) (node (lf 34638307581975) (lf 1008916280780783688) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 1080977167783411752) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 7674647250169005228040) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671579283) (lf 3408207) (lf 8707908139066776682552) (lf 10671579283)) (node (lf 1126004372998013082) (lf 112161863598126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 8265060181606887161914) (lf 6510288921) (lf 6510288921)) (node (lf 16846332147) (lf 7231916388498450808846) (lf 16846332147) (lf 16846332147))) (node (node (lf 57728185999397) (lf 3219847) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624272048) (lf 7526983234382605828120) (lf 106115624272048) (lf 106115624272048)) (node (lf 942183) (lf 950360685974847502) (lf 942183) (lf 942183)) (node (lf 136905641238745) (lf 8781415881189735350308) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7305658333200028598407) (lf 17248952545) (lf 8707718977986822127654) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 107214866432040) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388921925) (lf 7527136360068471586846) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 7674485120582419595272) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253525) (lf 3457325) (lf 828759092486406192) (lf 1253525)) (node (lf 9076653869361651925158) (lf 1135030264486920288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823360118984) (lf 7084387489496965791790) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 1098953083654209544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 104464276177038) (lf 3490135) (lf 1098986069003108412) (lf 104464276177038)) (node (lf 34638307647519) (lf 105565599039546) (lf 34638307647519) (lf 34638307647519)) (node (lf 761931) (lf 8265069192104676802624) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 8707800029585975410702) (lf 16980549875) (lf 16980549875))) (node (node (lf 8633913991695749628042) (lf 13087522846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 97926681079912863791333380) (lf 8855220865286147522584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 950373881590972452) (lf 1990819) (lf 1990819)) (node (lf 16980599027) (lf 8560090981101837107236) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1204357) (lf 141304224768245) (lf 7674728330355460833316) (lf 1204357)) (node (lf 61026184060967) (lf 13825065027) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486430125394151096454) (lf 8265060162915189489688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 116010288382000) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 3293443) (lf 8707664936990316838954) (lf 10403045515)) (node (lf 12550856883) (lf 878307492667850806) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132676) (lf 1008901980485435432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 6494001586253917896712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159239) (lf 3522875) (lf 8707800048277673082928) (lf 12282159239)) (node (lf 12953526455) (lf 95668115193886) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 9298276001523035996206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 8781713103371979554824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88858040197222780681601030) (lf 3342697) (lf 8707800055974254477374) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 123158724870216) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820749) (lf 9298239987019668127816) (lf 6241820749) (lf 6241820749)) (node (lf 16712130743) (lf 936830091722719252) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 8560054953404329705510) (lf 4630585349)) (node (lf 131403519221931) (lf 878288798956634136) (lf 131403519221931) (lf 131403519221931)) (node (lf 110514274869385) (lf 819741997224230942) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 116012436029500) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3195157) (lf 1062942977796046890) (lf 113810124955783)) (node (lf 101167016476820) (lf 927847081589628992) (lf 101167016476820) (lf 101167016476820)) (node (lf 936862535504150670) (lf 954868679756480552) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13503521126143666995246) (lf 8560054936911655288840) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 828746454143238280) (lf 3342661) (lf 8707718984583891894322) (lf 828746454143238280)) (node (lf 67624059232307) (lf 13422362664) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728663) (lf 9298276005921082507318) (lf 1728663) (lf 1728663)) (node (lf 132506789224625) (lf 747675607495917582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 22542605918217) (lf 3195253) (lf 9445831971600308535400) (lf 22542605918217)) (node (lf 70922862567481) (lf 131955623329876) (lf 70922862567481) (lf 70922862567481)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 113643749955258445950943288) (lf 8560036937906308562980) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617319431) (lf 70926889394241) (lf 8707691956389057855526) (lf 2617319431)) (node (lf 131404458745999) (lf 878307491057238046) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443769480) (lf 6863008537417445982238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 1153037516237963332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46730922074131) (lf 3162407) (lf 8781695107665167712298) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 1135017068199903304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 1117009263874179112) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 7674674271766769500168) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627467) (lf 3244369) (lf 9445795916415010439224) (lf 12550627467)) (node (lf 8389107771) (lf 131953073193006) (lf 8389107771) (lf 8389107771)) (node (lf 15101272277) (lf 8855446063959214129210) (lf 15101272277) (lf 15101272277)) (node (lf 9224480056519836713138) (lf 9002803819577788989454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727649128457) (lf 3441021) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 9297870665461944008728) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 950356288330924052) (lf 1925349) (lf 1925349)) (node (lf 141303956054201) (lf 6789194542823244169252) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 9740205143286557491204) (lf 141304224751841) (lf 8707908129171172032550) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 109964249595944) (lf 7583834161) (lf 7583834161)) (node (lf 12249052440094493458500) (lf 8855301933377975222302) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220741) (lf 3211569) (lf 9445561724836340236336) (lf 1220741)) (node (lf 9076653868811560468630) (lf 1135043458626453624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728595) (lf 7527136368864564609070) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 8560145008904202862600) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6510092319) (lf 3318163) (lf 1071971067906097212) (lf 6510092319)) (node (lf 106115691405495) (lf 116560715481146) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980582645) (lf 6493992585651732906004) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093992997) (lf 11677491246) (lf 4093992997) (lf 4093992997)) (node (lf 125907840344261) (lf 7822239225953552613400) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 8560118002699601379364) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 141304224719069) (lf 8707908128071660404772) (lf 1204359)) (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 8265069170114444247064) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1062965522348212272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624500363) (lf 3482023) (lf 7010591503803715354666) (lf 13624500363)) (node (lf 133603213631667) (lf 1008913531129298998) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 837769590141796392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 7010510420318724866056) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677893641) (lf 3375425) (lf 9445777897618454413360) (lf 1677893641)) (node (lf 136902151184567) (lf 109961766567966) (lf 136902151184567) (lf 136902151184567)) (node (lf 778329) (lf 8855274924974350483510) (lf 778329) (lf 778329)) (node (lf 132507192074417) (lf 6272559595874242691086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952352403462) (lf 3211631) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 7084410014100092207262) (lf 113263388508236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 2023607) (lf 1098959680723976212) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1122437) (lf 16577847487) (lf 792724797909237798) (lf 1122437)) (node (lf 105015240155279) (lf 900827138058944536) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 927828389891735582) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 129756532932668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394254614662) (lf 3490073) (lf 7674701312056231444522) (lf 927828394254614662)) (node (lf 134152767963284) (lf 1080969474624847936) (lf 134152767963284) (lf 134152767963284)) (node (lf 1712209) (lf 1135012667535654952) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 9445498652451324379144) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850667656) (lf 3424585) (lf 882806686598266936) (lf 972878684850667656)) (node (lf 105015911276715) (lf 15033172008) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108004269683425430) (lf 7822284280641524072506) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8892402629997261095088) (lf 7231889366900686536718) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727649128487) (lf 3375481) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862534705) (lf 136354475212896) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214430691536) (lf 950352988990685192) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 113643749955257345633878072) (lf 6494019616045590200356) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10134560903) (lf 70926084087873) (lf 882796790993616934) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 1008895937332641822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7181295691) (lf 8855256897381701435422) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465828) (lf 1099008065611399276) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981044251920580612) (lf 3309863) (lf 9003074050948594499626) (lf 10182981044251920580612)) (node (lf 135802102669491) (lf 1008922877850550356) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595529) (lf 1117024657037197352) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302559) (lf 3424597) (lf 1062953972912341052) (lf 1302559)) (node (lf 35738356244527) (lf 105565330604086) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272265) (lf 9298239979323086733370) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867093) (lf 882783596854083598) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959808043) (lf 3383707) (lf 3959808043) (lf 3959808043)) (node (lf 614467) (lf 954846689523728408) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 950350791846445092) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812229816) (lf 8560081973902582349860) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 110511187370117) (lf 141304224555201) (lf 9003074048749571244070) (lf 110511187370117)) (node (lf 12886352046) (lf 131954482479144) (lf 12886352046) (lf 12886352046)) (node (lf 14027432139) (lf 8265060166213724373022) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 6493992579054663139336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3227955) (lf 1044931877553012784) (lf 1237015)) (node (lf 66524816023607) (lf 100065759117336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728707) (lf 8855301942174068244526) (lf 1728707) (lf 1728707)) (node (lf 70926084153425) (lf 8707745983091911983112) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 352291) (lf 3473761) (lf 1071984262045827132) (lf 352291)) (node (lf 106115691372719) (lf 138550948364346) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810587) (lf 7600977402648716738632) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 747678906030800916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7315267621) (lf 13087719478) (lf 7315267621) (lf 7315267621)) (node (lf 8412670172896167502018) (lf 7379535382582227583000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 950356289807319082) (lf 7852630117) (lf 7852630117)) (node (lf 2072701) (lf 855774093315112996) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 90117) (lf 68727329366077) (lf 1071946878650122276) (lf 90117)) (node (lf 1351139265865973796) (lf 12885450816) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 5302198343) (lf 9150422813661565763608) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 950367284923760682) (lf 6778560549) (lf 6778560549))) (node (node (lf 109961364447364) (lf 9482761497348356702400) (lf 7674638261661448142890) (lf 109961364447364)) (node (lf 16107700401) (lf 864786796906020910) (lf 16107700401) (lf 16107700401)) (node (lf 14027432133) (lf 9150593953745941037086) (lf 14027432133) (lf 14027432133)) (node (lf 8389501035) (lf 7674584199774221926408) (lf 8389501035) (lf 8389501035))) (node (node (lf 10671562903) (lf 3178809) (lf 7231979457584931782704) (lf 10671562903)) (node (lf 66524816023593) (lf 113259898847256) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632900) (lf 8265060175009817395246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184944) (lf 8781587002582412951560) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1466531) (lf 3228003) (lf 1153051255569743932) (lf 1466531)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 8855365006862502707272) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 792714902304587796) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 1153060609606975708) (lf 9445795905419894161444) (lf 1597579)) (node (lf 61027123585039) (lf 16107724912) (lf 61027123585039) (lf 61027123585039)) (node (lf 48933166948361) (lf 9298113859841822457880) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1062965522482430002) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 3227913) (lf 8781478934883053535274) (lf 43433863667727)) (node (lf 12013838485) (lf 1008908582051905594) (lf 12013838485) (lf 12013838485)) (node (lf 131405666967755) (lf 1008906378532012072) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399416012) (lf 9445480638052814864392) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 84122774184073) (lf 3522881) (lf 828760191998033970) (lf 84122774184073)) (node (lf 136902151184537) (lf 131951999451166) (lf 136902151184537) (lf 136902151184537)) (node (lf 103367511432038938879508502) (lf 7822320307239519846454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 6493992582353198022670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 819750800901554310) (lf 3408241) (lf 9445831951809099235396) (lf 819750800901554310)) (node (lf 35738356228145) (lf 138552156323916) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 9298276019115222040654) (lf 1810645) (lf 1810645)) (node (lf 66528440295481) (lf 9445795896623801139220) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1351813) (lf 137455464202430) (lf 6789203551122010554406) (lf 1351813)) (node (lf 131403384971431) (lf 1116999920173121560) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013001) (lf 6862972508620426952734) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 140751649374268) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3490079) (lf 9445588743135569625130) (lf 3422724115)) (node (lf 31339772698647) (lf 918844288233209928) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434569) (lf 1135017065582231592) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 8560081958509419560968) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269907) (lf 3457357) (lf 1153022668267028536) (lf 1269907)) (node (lf 855786745484361882) (lf 102266258800686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 8855337977568157040698) (lf 5973385241) (lf 5973385241)) (node (lf 7852679219) (lf 6567833601843698991118) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786647049) (lf 3506553) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744825) (lf 6715326495137909162008) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 950349690858405902) (lf 843877) (lf 843877)) (node (lf 136905775456441) (lf 7674611236765148987428) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355835527) (lf 17249018097) (lf 1098969576328626214) (lf 13355835527)) (node (lf 4362477615) (lf 95668450738216) (lf 4362477615) (lf 4362477615)) (node (lf 13893197963) (lf 7822257243650597011486) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 6493893499862860808200) (lf 1925227) (lf 1925227))) (node (node (lf 1220755) (lf 3260715) (lf 7010564485504485965872) (lf 1220755)) (node (lf 105015642841255) (lf 1080987068958376032) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 8264961095818015064110) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 1044909887320457224) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421510402190) (lf 3408215) (lf 1044942872669356092) (lf 87421510402190)) (node (lf 34638576148527) (lf 123157516910646) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711884953) (lf 8265060184905422045248) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028083) (lf 1098956382189092878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1053944579064422562) (lf 13087473688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734412161093) (lf 7084333434206809341976) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 116009483075620) (lf 1925315) (lf 1925315)) (node (lf 8389615731) (lf 801730897652367396) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852675792889672121417788) (lf 8560145024297365651492) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 13691543628) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512007) (lf 8855337958876459368472) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1071972721200316458) (lf 15638241445) (lf 15638241445))) (node (node (lf 1269899) (lf 3227907) (lf 9002803834970951778346) (lf 1269899)) (node (lf 11289920815357227327522) (lf 1135014320159031342) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832738501) (lf 9298275992726942973982) (lf 14832738501) (lf 14832738501)) (node (lf 8389501005) (lf 9002749773083725561864) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282159251) (lf 3359035) (lf 9002866888664269963312) (lf 12282159251)) (node (lf 11511308769138242404392) (lf 136349643374616) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704738771141) (lf 9298167915131978907694) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225898279994892218925104) (lf 8781695088973470040072) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125355399856260) (lf 3211625) (lf 7674728344649111994430) (lf 125355399856260)) (node (lf 105015911243935) (lf 112163608428616) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321749) (lf 9150593976835685220424) (lf 6510321749) (lf 6510321749)) (node (lf 16712130803) (lf 8707691946493453205524) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 17249034479) (lf 765703200144965670) (lf 1089541)) (node (lf 97318524510375) (lf 16912769148) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135164195684672269221896) (lf 9298239960631389061144) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1062965522885083192) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3260687) (lf 882798990016872490) (lf 113810124955787)) (node (lf 16443187365) (lf 1116994973108994106) (lf 16443187365) (lf 16443187365)) (node (lf 131405532717199) (lf 864793387331960872) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 7010528434717234380808) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119307280490633) (lf 3227973) (lf 1062947375842558002) (lf 119307280490633)) (node (lf 34638710399019) (lf 12214255656) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 8855446061760190873654) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 8560027918612425900046) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8486322024707295297670) (lf 3506545) (lf 9003074085033454960744) (lf 8486322024707295297670)) (node (lf 70922862583857) (lf 136353267253326) (lf 70922862583857) (lf 70922862583857)) (node (lf 794719) (lf 9298276022413756923988) (lf 794719) (lf 794719)) (node (lf 70926621024345) (lf 747687702123823140) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 13221798021) (lf 70926889590849) (lf 828753594928267302) (lf 13221798021)) (node (lf 105015105872015) (lf 819744752982736926) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7822203200455068467230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 1153025966802100286) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013756563) (lf 3260709) (lf 8781587021274110623786) (lf 12013756563)) (node (lf 65425170161703) (lf 1080973874818842696) (lf 65425170161703) (lf 65425170161703)) (node (lf 62128917192781) (lf 1135020364117164072) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 8560090965708674318344) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671579275) (lf 3440975) (lf 9445777902016500924472) (lf 10671579275)) (node (lf 1126002723126591642) (lf 113261375242286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901705) (lf 8265069188806141919290) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 8560081961807954444302) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112224777) (lf 3375485) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 7822131139562495524888) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 116008006680590) (lf 942187) (lf 942187)) (node (lf 136905641238713) (lf 9002776810074652622884) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1122313) (lf 17248952513) (lf 9445588740936546369574) (lf 1122313)) (node (lf 62126769446959) (lf 105564055535656) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551710789) (lf 7600923336363444011038) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 6051198663690790535176) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295441557) (lf 3506477) (lf 7010591507102250238000) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 1117024662070427760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670284) (lf 8264979110216524578862) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084202577) (lf 1152996279987961864) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 855771350710796430) (lf 3359067) (lf 1153029265336860732) (lf 855771350710796430)) (node (lf 96111964126363120197550110) (lf 109963645616186) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1007709) (lf 9150539929242110165056) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 8781713106670514438158) (lf 16443662549) (lf 16443662549))) (node (node (lf 3288686629) (lf 1335336) (lf 3288686629) (lf 3288686629)) (node (lf 97926681115941660810297348) (lf 7084369463003828371480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 1044951123033391140) (lf 1597603) (lf 1597603)) (node (lf 16980599019) (lf 828752495416639524) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335429) (lf 141304224768237) (lf 8560226089090658467876) (lf 1335429)) (node (lf 61026184060943) (lf 13826023502) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 8855355973274968883224) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 950363986791481392) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3318163) (lf 8781451913285289263146) (lf 11476787339)) (node (lf 12282388627) (lf 900819991971561526) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 1080959575597105192) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 6567788562548890320904) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 3244351) (lf 8707908134668730171440) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 100066161770526) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 7084387493895012302902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 9003074032256896827400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88859811120685952419553314) (lf 3195245) (lf 8707908142365311565886) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 131954818023496) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 2023667) (lf 1044916484390223892) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2483200005) (lf 17248936127) (lf 8707628905994274553894) (lf 2483200005)) (node (lf 105015240155303) (lf 89620398538776) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 864777994169024542) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 127550328823868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198697607) (lf 3277077) (lf 1071950177185005610) (lf 113811198697607)) (node (lf 134152768077988) (lf 954870336271843392) (lf 134152768077988) (lf 134152768077988)) (node (lf 1071971074416656526) (lf 1008911876090232872) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 110620845065368920025317422) (lf 8707628889501600137224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972861642219094152) (lf 3211591) (lf 8560226096787239862322) (lf 972861642219094152)) (node (lf 34638576115755) (lf 13690830888) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 7379562422871689527354) (lf 2023623) (lf 2023623)) (node (lf 141303419117745) (lf 8707610878401625505806) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57727112241189) (lf 3277173) (lf 9445804952201567518828) (lf 57727112241189)) (node (lf 4362575921) (lf 136353669906516) (lf 4362575921) (lf 4362575921)) (node (lf 8657838161) (lf 9298276037806919712880) (lf 8657838161) (lf 8657838161)) (node (lf 113643749955258445950812216) (lf 8707610890496253411364) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2617368583) (lf 70926621089889) (lf 9002839861568947552294) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 900827138461597726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443753096) (lf 7084369466302363254814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 1044951125986181200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46730922074117) (lf 3211559) (lf 9003056036550084984874) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 1135017070347386952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 1080987063388209192) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269909) (lf 3342673) (lf 882809985133166652) (lf 1269909)) (node (lf 8389140541) (lf 136351119769646) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 9150593969139103825978) (lf 14564368585) (lf 14564368585)) (node (lf 2007157) (lf 801718803024461838) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999369) (lf 3473789) (lf 57728185999369) (lf 57728185999369)) (node (lf 140750441873584) (lf 819738698689347608) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990885) (lf 116008409333780) (lf 1990885) (lf 1990885)) (node (lf 136904835801273) (lf 792723698397610020) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9740205152082650513412) (lf 141304224751809) (lf 8781695105466144456742) (lf 9740205152082650513412)) (node (lf 62126769446953) (lf 113260637044776) (lf 62126769446953) (lf 62126769446953)) (node (lf 12249124497688531386436) (lf 7822320294045380313118) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 8707529810309797806088) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 3244337) (lf 855780690384879664) (lf 14295408773)) (node (lf 1515577) (lf 86871619387416) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 7600923345159537033262) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 8707718961494147710984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6510092313) (lf 3375457) (lf 1098992666072973372) (lf 6510092313)) (node (lf 106115691405487) (lf 123157785346106) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810643) (lf 9150666030031676768320) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 738671706776043540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7315218469) (lf 13087653934) (lf 7315218469) (lf 7315218469)) (node (lf 117111478853765) (lf 8264961083723387158552) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 116009617293350) (lf 7852597349) (lf 7852597349)) (node (lf 2056379) (lf 8707691955289546227748) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 8781695104366632828964) (lf 1335431)) (node (lf 61027123585067) (lf 15033172035) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729259986953) (lf 8855364980474223640600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1071972721602969648) (lf 1892455) (lf 1892455))) (node (node (lf 1679499) (lf 3514795) (lf 7231952432688632627242) (lf 1679499)) (node (lf 8929061901273685835922) (lf 864793393975787578) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 864791188308672552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 7674593206973476683784) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410069) (lf 3408193) (lf 8781713125362212110384) (lf 3825410069)) (node (lf 136901614297241) (lf 112160789856286) (lf 136901614297241) (lf 136901614297241)) (node (lf 974937) (lf 9150422830154240180278) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 6493920524759159963662) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100617059360903) (lf 3244399) (lf 9445669822222513602628) (lf 100617059360903)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 9298167931624653324364) (lf 16980386013) (lf 16980386013)) (node (lf 16577781943) (lf 1153002877057728532) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 140754267586798) (lf 7010555472807673069606) (lf 10000343173)) (node (lf 131404458762415) (lf 1008895936929988632) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 1008893184392364062) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 129749620613180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190347636870) (lf 3522841) (lf 8560145027595900534826) (lf 927837190347636870)) (node (lf 1499191) (lf 1080971125838446656) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 918844280247222312) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 6567833598545164107784) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850651272) (lf 3457353) (lf 936849882932019256) (lf 972878684850651272)) (node (lf 105015911211163) (lf 16107044904) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 9150449853951027707962) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 7674611224670521081870) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31338833174537) (lf 3408249) (lf 31338833174537) (lf 31338833174537)) (node (lf 8657575993) (lf 138553498501216) (lf 8657575993) (lf 8657575993)) (node (lf 123709823844560) (lf 116007604027400) (lf 123709823844560) (lf 123709823844560)) (node (lf 141303956300021) (lf 6567806592340562624548) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 11208302727) (lf 17249050873) (lf 936839987327369254) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 1008913529518686238) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214411) (lf 9297978755151535980574) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 1153051261139943532) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1243039678052057092) (lf 3326247) (lf 9445795908718429044778) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 1080980471888609364) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353743) (lf 1135039055815114792) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 9445561702846107680776) (lf 1974385) (lf 1974385))) (node (node (lf 4228112399) (lf 3473749) (lf 1071961172301299772) (lf 4228112399)) (node (lf 35738356244511) (lf 109963377180726) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711950553) (lf 9298276008120105762874) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 936826793187835918) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 90068884532267569981440010) (lf 1335363) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1614019) (lf 1008889885857480728) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 950352990869733412) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 8707655926492527198244) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 83572078723204) (lf 141303956250849) (lf 9445795906519405789222) (lf 83572078723204)) (node (lf 131954281685166) (lf 136350381572136) (lf 131954281685166) (lf 131954281685166)) (node (lf 130305886871749) (lf 8855355976573503766558) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6789140484234552836104) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 3277107) (lf 1062946276330930224) (lf 2080579607)) (node (lf 31339772715033) (lf 102264782405656) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990867) (lf 9150449847353957941294) (lf 1990867) (lf 1990867)) (node (lf 70926084153393) (lf 8781532959386884407304) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 417827) (lf 3490145) (lf 1099005860212703292) (lf 417827)) (node (lf 106115691372703) (lf 109964048269376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 8265060189303468556360) (lf 1728715) (lf 1728715)) (node (lf 16980549861) (lf 6494019607249497178132) (lf 16980549861) (lf 16980549861))) (node (node (lf 7315365937) (lf 12483584058) (lf 7315365937) (lf 7315365937)) (node (lf 7822338331541218279556) (lf 7527109335172172431384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 950357389318963242) (lf 7315693637) (lf 7315693637)) (node (lf 70926889607277) (lf 882795691481989156) (lf 70926889607277) (lf 70926889607277)))))) (node (node (node (node (node (lf 90119) (lf 114852675792889672658419804) (lf 1098968476816998436) (lf 90119)) (node (lf 1433647) (lf 13087801408) (lf 1433647) (lf 1433647)) (node (lf 98531217785703672605851654) (lf 8265006119719660945432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 950373881993625642) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3162371) (lf 8560081977201117233194) (lf 1138699)) (node (lf 1466419) (lf 864786790463569966) (lf 1466419) (lf 1466419)) (node (lf 14832771277) (lf 9298167906335885885470) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893319) (lf 3211577) (lf 8560145030894435418160) (lf 10268893319)) (node (lf 66524816023577) (lf 116558433779736) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762089264516544363790356) (lf 8265069182209072152622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225344864161882050265136) (lf 9002947931467330224136) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1351717) (lf 3260771) (lf 1099009158747635772) (lf 1351717)) (node (lf 105015911309487) (lf 131954281152576) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056347) (lf 8265096218100487585864) (lf 2056347) (lf 2056347)) (node (lf 8121147507) (lf 7010555462912068419604) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1335443) (lf 1153060609606910172) (lf 9445831934216913190948) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 16644333688) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259970569) (lf 8855446045267516456984) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1071972721737187378) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105863866925062) (lf 3293449) (lf 9002839863767970807850) (lf 9961593105863866925062)) (node (lf 16443138213) (lf 1008913531397734458) (lf 16443138213) (lf 16443138213)) (node (lf 114912858300559) (lf 1080963973643681832) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930598604) (lf 6494019600652427411464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094462613) (lf 3547567) (lf 8707691962986127622194) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 136350046027806) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777875) (lf 8265042165009354391606) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 6567779558648170446862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1035927981531652258) (lf 3441009) (lf 8707908152260916215888) (lf 1035927981531652258)) (node (lf 4362592313) (lf 116562057658446) (lf 4362592313) (lf 4362592313)) (node (lf 16980353229) (lf 8855446078252865290324) (lf 16980353229) (lf 16980353229)) (node (lf 70926621122665) (lf 6272640672762163413028) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1613957) (lf 2105473) (lf 801731997163995174) (lf 1613957)) (node (lf 105015105904783) (lf 1135014318682636312) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035209) (lf 7084333437505344225310) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 140746079068220) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3178789) (lf 9445615764733333897258) (lf 10134659219)) (node (lf 65424767508519) (lf 927851487487967304) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192783) (lf 1008918473160097832) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 8707655911099364409352) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 3490125) (lf 8707718987882426777656) (lf 1269899)) (node (lf 1126004372998078634) (lf 105564793733166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 9150485882748046737466) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395719213236274) (lf 792711603769704462) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727649128485) (lf 3539321) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 6862900447727854010392) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 950352989393338382) (lf 876645) (lf 876645)) (node (lf 141303956283625) (lf 8560054952304818077732) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208417415) (lf 17249018081) (lf 1153012772662378534) (lf 11208417415)) (node (lf 7583703087) (lf 100066497314856) (lf 7583703087) (lf 7583703087)) (node (lf 8634004080183119200394) (lf 8264979101420431556638) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 6789041405042750504968) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 3309867) (lf 8560090987698906873904) (lf 14295408787)) (node (lf 105015642742935) (lf 1117015865977405536) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906966728) (lf 9150404811357684154414) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084202601) (lf 1062924286098374664) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 104464276209814) (lf 3424599) (lf 1062957271447273532) (lf 104464276209814)) (node (lf 34638576148511) (lf 131953610063926) (lf 34638576148511) (lf 34638576148511)) (node (lf 9150593986187708924056) (lf 8855355995265201438784) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114419) (lf 1152999578522845198) (lf 16712114419) (lf 16712114419))) (node (node (lf 1053937981793255562) (lf 10940039198) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 55531042054213) (lf 7379481339386699038744) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925283) (lf 90166329311268) (lf 1925283) (lf 1925283)) (node (lf 8389615675) (lf 7010564478907416199204) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 8707718976887310499876) (lf 1106053)) (node (lf 34637904994343) (lf 13691805772) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503843527) (lf 9150485864056349065240) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1098994318964588586) (lf 16443613413) (lf 16443613413))) (node (node (lf 1400971) (lf 3252619) (lf 9445525692740786323498) (lf 1400971)) (node (lf 11289920813158002606098) (lf 837769597188259894) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15906480325) (lf 864786790262095912) (lf 15906480325) (lf 15906480325)) (node (lf 110016824881924623630630988) (lf 9445471630853560107016) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546503) (lf 3440955) (lf 9445588746434104508464) (lf 10671546503)) (node (lf 11511308769138242404376) (lf 138548666662936) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 134704470204565) (lf 9150666020136072118318) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 9003056017858387312648) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368103) (lf 3228009) (lf 8560172060188781084734) (lf 1368103)) (node (lf 12819325103) (lf 113263120072776) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 2040055) (lf 855765297222090772) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409359877) (lf 17249034431) (lf 7010528451209908797478) (lf 1409359877)) (node (lf 105015240155307) (lf 16912449603) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877768) (lf 9298275989428408090648) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1071972722139840568) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697611) (lf 3293455) (lf 936842186350624810) (lf 113811198697611)) (node (lf 16443187349) (lf 1116999922454822970) (lf 16443187349) (lf 16443187349)) (node (lf 131405532684431) (lf 1008908577555300392) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856929839) (lf 7231889363602151653384) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119309428007061) (lf 3260741) (lf 1098976173398392882) (lf 119309428007061)) (node (lf 33539064487979) (lf 12482723880) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 9150593966940080570422) (lf 1728711) (lf 1728711)) (node (lf 141303419314385) (lf 8707601871202370748430) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26940786663461) (lf 3391859) (lf 9445795942803289505896) (lf 26940786663461)) (node (lf 8657575999) (lf 138552290541646) (lf 8657575999) (lf 8657575999)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 70926621024313) (lf 7010510435711887654948) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1105927) (lf 70926889525345) (lf 7010591501604692099110) (lf 1105927)) (node (lf 131404458746023) (lf 878301993499017246) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 8264925058224903012382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 1153037515835310142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3309861) (lf 9445669807928862441514) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1117002669690388552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 1008922871206674472) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 828737102253850632) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550660251) (lf 3457359) (lf 8781713129760258621496) (lf 12550660251)) (node (lf 4362575931) (lf 116559910174766) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 8855364999165921312826) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 8707655914397899292686) (lf 16577880243) (lf 16577880243))) (node (node (lf 31339370061833) (lf 3391869) (lf 31339370061833) (lf 31339370061833)) (node (lf 140750441922744) (lf 8264852997332330070040) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 1062965520066510862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185305) (lf 9445498667844487168036) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 40134926082057) (lf 17248821441) (lf 8560226090190170095654) (lf 40134926082057)) (node (lf 4362477609) (lf 107215269134376) (lf 4362477609) (lf 4362477609)) (node (lf 59928820162629) (lf 7822284265248361283614) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 6272559592575707807752) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 3457327) (lf 8560118009296671146032) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 1135039058432458864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898670280) (lf 9150422825756193669166) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202545) (lf 7231979435594699227144) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 4362330137) (lf 3391835) (lf 1044949469739221052) (lf 4362330137)) (node (lf 11732417495893935570990) (lf 112162668904506) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 680011) (lf 8855446067257749012544) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 6125057704176870785044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 4094042155) (lf 1597480) (lf 4094042155) (lf 4094042155)) (node (lf 97926681115943859833552900) (lf 7379517368183718068248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1062965521542905892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980598971) (lf 7010591500505180471332) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597573) (lf 139105067245805) (lf 8707800041680603316260) (lf 1597573)) (node (lf 34637770743847) (lf 14228414548) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535120453701) (lf 9150503878454858579992) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 950367285326413872) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3326211) (lf 9445534699940041080874) (lf 13624270987)) (node (lf 16308953267) (lf 900827140072210486) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 1116988373152940072) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 6789149491433807593480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3277119) (lf 8781695110963702595632) (lf 1253401)) (node (lf 16711622839) (lf 102265185058846) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 7379535399074901999670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 9445795890026731372552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88859811084653856798556166) (lf 3309933) (lf 9003074061943710777406) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 136352864600136) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 8855365009061525962828) (lf 8389369933) (lf 8389369933)) (node (lf 16577880247) (lf 1062930883168141332) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 16846348479) (lf 9002776811174164250662) (lf 4630683653)) (node (lf 97318524477583) (lf 878304192119652376) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 900806791724859422) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 127557509644348) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3293461) (lf 1098971775351881770) (lf 113811198828687)) (node (lf 134152768077972) (lf 1008911880586788928) (lf 134152768077972) (lf 134152768077972)) (node (lf 1071971074416623758) (lf 1080969471201902632) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13503521126143666798638) (lf 8781415865796572561416) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 972878684850667668) (lf 3375433) (lf 8707800049377184710706) (lf 972878684850667668)) (node (lf 94905178124558541550665754) (lf 13825065000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 7527136375461634375738) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014928) (lf 6494019603950962294798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31339370061863) (lf 3309941) (lf 9445831973799331790956) (lf 31339370061863)) (node (lf 8657575997) (lf 138552693194836) (lf 8657575997) (lf 8657575997)) (node (lf 106390194929471084095537232) (lf 116009886015530) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 113643491687329514818043960) (lf 8781397866791225835556) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4765048839) (lf 70926621089857) (lf 9445561719338782097446) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 918841536971112478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 7822239229252087496734) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1062965524495695952) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1243006692703223812) (lf 3227943) (lf 9445777894319919530026) (lf 1243006692703223812)) (node (lf 105015777091763) (lf 927853686511222860) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595533) (lf 1117015860944044072) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407143362735) (lf 8707691939896383438856) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1810581) (lf 3375445) (lf 936853181466918972) (lf 1810581)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 9298167921729048674362) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867123) (lf 828740400788733966) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 89462576903014139050622984) (lf 3506557) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 565315) (lf 864774695634141208) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1062965520469164052) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360920) (lf 7010555471708161441828) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 79791760605869319544422404) (lf 141304224686305) (lf 9445777892120896274470) (lf 79791760605869319544422404)) (node (lf 11216124835161333678120) (lf 123156241842216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12249124504285802504266) (lf 8855337962174994251806) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 1745045) (lf 3162419) (lf 882802288551755824) (lf 1745045)) (node (lf 35737953558569) (lf 10200875032) (lf 35737953558569) (lf 35737953558569)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 62129722695729) (lf 7674728314962298044424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 3408225) (lf 1153035862406725692) (lf 303139)) (node (lf 106115691405471) (lf 131953878499386) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 9298239982621621616704) (lf 1810635) (lf 1810635)) (node (lf 16712114405) (lf 7674584206371291693076) (lf 16712114405) (lf 16712114405))) (node (node (lf 7315365931) (lf 12215148598) (lf 7315365931) (lf 7315365931)) (node (lf 125908377247941) (lf 8855256894083166552088) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1062965521677123622) (lf 7047258181) (lf 7047258181)) (node (lf 16846315707) (lf 8781478931584518651940) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597575) (lf 139104664527069) (lf 9445777891021384646692) (lf 1597575)) (node (lf 61026049810447) (lf 15033983072) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874309) (lf 8265096191712208519192) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1098994319367241776) (lf 7449944167) (lf 7449944167))) (node (node (lf 1679493) (lf 3547567) (lf 7674674290458467172394) (lf 1679493)) (node (lf 12416606373) (lf 878307492936286266) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644900102929465358) (lf 900819985864507432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 8560036922513145774088) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825410057) (lf 3440961) (lf 9003074054247129382960) (lf 3825410057)) (node (lf 12953526425) (lf 113260301500446) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 7600923349557583544374) (lf 974919) (lf 974919)) (node (lf 141303419363505) (lf 666610814203101198) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 127005875364007) (lf 3285391) (lf 8707908145663846449220) (lf 127005875364007)) (node (lf 35738356260921) (lf 123158993305676) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843421) (lf 9150666036628746534988) (lf 1843421) (lf 1843421)) (node (lf 2039929) (lf 8707800032884510294036) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 140754267586750) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 131403519221903) (lf 1008913529116033048) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 1080950779504033822) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 130856044576828) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927837191354310794) (lf 3359007) (lf 8707718980185845383210) (lf 927837191354310794)) (node (lf 34638441930803) (lf 1116999922857476160) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412365) (lf 1008916274136809512) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 792708305234821128) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 3375437) (lf 1044936275599523896) (lf 1269787)) (node (lf 138001528610987) (lf 16643981352) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 9298023806540972556346) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 8707628892800135020558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 57728185999399) (lf 3424633) (lf 57728185999399) (lf 57728185999399)) (node (lf 8657575985) (lf 136355548954736) (lf 8657575985) (lf 8657575985)) (node (lf 140752589652184) (lf 936823494854443016) (lf 140752589652184) (lf 140752589652184)) (node (lf 136905775554793) (lf 6789167521225479897124) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355786375) (lf 17249050865) (lf 1044926379994873894) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1080953531370700830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7084387480700872769566) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 1153055659186454644) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1243039678253408260) (lf 3424553) (lf 9003083058147849257002) (lf 1243039678253408260)) (node (lf 135802505339063) (lf 1117009268907638868) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 1135043453861691432) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 855758700152324104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86441664369572064459407374) (lf 3490133) (lf 1098982770468175932) (lf 86441664369572064459407374)) (node (lf 35738356211759) (lf 112162400469046) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272217) (lf 7600959383852160712768) (lf 15101272217) (lf 15101272217)) (node (lf 13724918087124272316500) (lf 1044913185855340558) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 102816082649227) (lf 10200834072) (lf 102816082649227) (lf 102816082649227)) (node (lf 1630403) (lf 1080947480969150488) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 950356289404665892) (lf 1892547) (lf 1892547)) (node (lf 9445854497302006923448) (lf 8781442902787499622436) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 900803497552822404) (lf 141303956250817) (lf 6789194546121779052586) (lf 900803497552822404)) (node (lf 16107577518) (lf 136352529055784) (lf 16107577518) (lf 16107577518)) (node (lf 13758980293) (lf 9298077834343338311710) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 738665109706276872) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 3359031) (lf 1071953475719888944) (lf 3691192343)) (node (lf 66524279136297) (lf 105563317338136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728659) (lf 9298023799943902789678) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 9445615746041636225032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1351843) (lf 3514795) (lf 1153049056546455612) (lf 1351843)) (node (lf 12953575607) (lf 112163071557696) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 8855355999663247949896) (lf 2056403) (lf 2056403)) (node (lf 16980549845) (lf 6789167512429386874900) (lf 16980549845) (lf 16980549845))) (node (node (lf 7315365925) (lf 12482797626) (lf 7315365925) (lf 7315365925)) (node (lf 8412634141899923931268) (lf 7822257240352062128152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 950360687853895722) (lf 7315693605) (lf 7315693605)) (node (lf 70926889558125) (lf 936838887815741476) (lf 70926889558125) (lf 70926889558125)))))) (node (node (node (node (node (lf 155655) (lf 114852675792889672658419772) (lf 1153011673150750756) (lf 155655)) (node (lf 26941189349415) (lf 13422362691) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893181639) (lf 9150449835259330035736) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1044951123436044330) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3187075) (lf 8707655929791062081578) (lf 2885804043)) (node (lf 63225878470707) (lf 1008901984982138926) (lf 63225878470707) (lf 63225878470707)) (node (lf 15906513101) (lf 9150666011339979096094) (lf 15906513101) (lf 15906513101)) (node (lf 8389533805) (lf 8707601867903835865096) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282175639) (lf 3277113) (lf 8707718983484380266544) (lf 12282175639)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974726248130400632852) (lf 8855446057362144362542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991998988336) (lf 9445669789237164769288) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2751766533) (lf 3309923) (lf 1153052355081388092) (lf 2751766533)) (node (lf 105015911309471) (lf 136352327729216) (lf 105015911309471) (lf 105015911309471)) (node (lf 1126020867216195738) (lf 8855392028460266979400) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 8121147495) (lf 8560081965106489327636) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 1139548161054703836) (lf 6494019617145101828134) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 16643981379) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874249) (lf 9298167903037351002136) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 116010825252920) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044522893318) (lf 3326217) (lf 9445561721537805353002) (lf 81605370723245044522893318)) (node (lf 16443138197) (lf 1080966176089964602) (lf 16443138197) (lf 16443138197)) (node (lf 131405666967695) (lf 1116992771199516712) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399366860) (lf 6789167505832317108232) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 101715094462601) (lf 3178821) (lf 936846584397135922) (lf 101715094462601)) (node (lf 1531963) (lf 138549069316126) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 8265060179407863906358) (lf 1777863) (lf 1777863)) (node (lf 141303419347153) (lf 6789140487533087719438) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1035923583015338118) (lf 3457393) (lf 9445777915210640457808) (lf 1035923583015338118)) (node (lf 70922862583865) (lf 123159127523406) (lf 70922862583865) (lf 70922862583865)) (node (lf 1810637) (lf 9150593983432754987092) (lf 1810637) (lf 1810637)) (node (lf 70926621122617) (lf 6494001601647080685604) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11074183301) (lf 70926889590897) (lf 8560090982201348735014) (lf 11074183301)) (node (lf 131404458746027) (lf 89620801191966) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906121) (lf 7379481342685233922078) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 950373883335802942) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3195173) (lf 8560226092389193351210) (lf 12013707411)) (node (lf 34638307680295) (lf 954873085252239432) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395977) (lf 1080976068271767592) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 801715504489578504) (lf 16175194319) (lf 16175194319))) (node (node (lf 1532059) (lf 3359055) (lf 8707800052675719594040) (lf 1532059)) (node (lf 1126004372998078618) (lf 109962840309806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120967257) (lf 9298059835337991585850) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 7010555459613533536270) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338833158153) (lf 3187075) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 7379409281792660979736) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 950356287928270862) (lf 876647) (lf 876647)) (node (lf 141303956283577) (lf 8707628904894762926116) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13356032135) (lf 17249018049) (lf 8560145025396877279270) (lf 13356032135)) (node (lf 35737416622121) (lf 102265520603176) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 7379562407478526738462) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 639585917903945736) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 3391789) (lf 9002812845468741419056) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 1135030262339436640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 9297978763947629002798) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 1071931485487333384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 104464276209806) (lf 3473751) (lf 1071964470836232252) (lf 104464276209806)) (node (lf 34638576082975) (lf 138550679928886) (lf 34638576082975) (lf 34638576082975)) (node (lf 778333) (lf 9298077853035035983936) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 9445588727742406836238) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1053944578863022218) (lf 10603749406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734412128261) (lf 8264925054926368129048) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 950367284521107492) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 7674647265562168016932) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 114852675792886373586534460) (lf 9445588739837034741796) (lf 1138821)) (node (lf 26941189316623) (lf 13825761358) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165191) (lf 9298059816646293913624) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1153037514493132842) (lf 15906676933) (lf 15906676933))) (node (node (lf 1663115) (lf 3285391) (lf 8560090984400371990570) (lf 1663115)) (node (lf 11289920815357025861650) (lf 878304194132918326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15906611405) (lf 918829986595848232) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 6272640657369000624136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282224791) (lf 3473723) (lf 8560172052492199690288) (lf 12282224791)) (node (lf 11511308769138242289688) (lf 10603528222) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9003002018649834406084) (lf 9298239972726016966702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 9445777875628221857800) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30239724216359) (lf 3309929) (lf 8560226103384309628990) (lf 30239724216359)) (node (lf 12819325087) (lf 116561655005256) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 9150666034429723279432) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 882786895388966932) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 17249001711) (lf 7674611237864660615206) (lf 2483101701)) (node (lf 97318524510351) (lf 16913031292) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485861384) (lf 783713199668396062) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 116011630624828) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3178773) (lf 1044928579018129450) (lf 96217938911367)) (node (lf 16443023509) (lf 1135014320964337722) (lf 16443023509) (lf 16443023509)) (node (lf 1071971074416656582) (lf 927847081589604392) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856700463) (lf 7674611221371986198536) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119309428007049) (lf 3293509) (lf 1153019369732145202) (lf 119309428007049)) (node (lf 33539064487963) (lf 12885426216) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023635) (lf 9298167919530025418806) (lf 2023635) (lf 2023635)) (node (lf 141303419314353) (lf 6494001589552452780046) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31338833174565) (lf 3178869) (lf 9445804950002544263272) (lf 31338833174565)) (node (lf 4362575929) (lf 123159530176596) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 9298240000213807661152) (lf 778271) (lf 778271)) (node (lf 113643749955258445950943320) (lf 7674593222366639472676) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1006706695) (lf 70926889525313) (lf 8560118003799113007142) (lf 1006706695)) (node (lf 131403384938639) (lf 864780749256523806) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 9297942726354516951070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 1062965523690389572) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3326245) (lf 8707908131370195288106) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1117002671837872200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396716465226540220488) (lf 1080980466318344232) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040943791) (lf 7010591485112017682440) (lf 16040943791) (lf 16040943791))) (node (node (lf 12550627475) (lf 3490127) (lf 9003074058645175894072) (lf 12550627475)) (node (lf 68723839311931) (lf 123156980039726) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901657) (lf 8265096210403906191418) (lf 8120901657) (lf 8120901657)) (node (lf 16846315699) (lf 8781442890692871716878) (lf 16846315699) (lf 16846315699))) (node (node (lf 57728186064937) (lf 3416479) (lf 57728186064937) (lf 57728186064937)) (node (lf 140750441922736) (lf 8855148807692109463576) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892581) (lf 950352989795991572) (lf 1892581) (lf 1892581)) (node (lf 141303956185273) (lf 6567833613938326896676) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740061028098481635332) (lf 141304224751857) (lf 8707800042780114944038) (lf 9740061028098481635332)) (node (lf 7583703081) (lf 109962102112296) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114947140) (lf 8265006123018195828766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 666607515668217864) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 3178801) (lf 8707691961886615994416) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 1135039060579942512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898653896) (lf 7379562416274619760686) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856716849) (lf 7674701293364533772296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509813785) (lf 3490139) (lf 1062963868517138492) (lf 6509813785)) (node (lf 11732417495893935505438) (lf 113262180548666) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1007691) (lf 9150593972437638709312) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 6272631656766815633428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7315267627) (lf 11678277678) (lf 7315267627) (lf 7315267627)) (node (lf 117111747322053) (lf 7527091320773662916632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1071972720797663268) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 7674674287159932289060) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 141304224719085) (lf 9445669804630327558180) (lf 1138823)) (node (lf 25841409253391) (lf 14228676692) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 9298077831044803428376) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1044951123838697520) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3449251) (lf 828755793951522858) (lf 11476885643)) (node (lf 16308986035) (lf 918841538581725238) (lf 16308986035) (lf 16308986035)) (node (lf 61028197523471) (lf 1135002771930857512) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 747672308961034248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825410071) (lf 3350935) (lf 9003056039848619868208) (lf 3825410071)) (node (lf 106115288719513) (lf 105563719991326) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 8264979114614571089974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 9445831918823750402056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811120682653817520134) (lf 3162479) (lf 9445795919713545322558) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 138551887888456) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 8855446073854818779212) (lf 15101305045) (lf 15101305045)) (node (lf 2023655) (lf 1071938082557100052) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630814725) (lf 16846282943) (lf 6789194543922755797030) (lf 4630814725)) (node (lf 131403519221927) (lf 900809545872900120) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 918821190502776862) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 129749620514876) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 783713206178758790) (lf 3375385) (lf 1153014971685634090) (lf 783713206178758790)) (node (lf 134152365310100) (lf 1008913531800387648) (lf 134152365310100) (lf 134152365310100)) (node (lf 1071970524325265550) (lf 1116998268757737512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503521126143398363182) (lf 9002776794681489833992) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7969822186296669536392) (lf 3408201) (lf 855785088431390776) (lf 7969822186296669536392)) (node (lf 94905178124558541550600218) (lf 14227767336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 7600923351756606799930) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014896) (lf 765690006005432334) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26940786663433) (lf 3252619) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362543153) (lf 131956428636256) (lf 4362543153) (lf 4362543153)) (node (lf 141302345441489) (lf 950349690455752712) (lf 141302345441489) (lf 141302345441489)) (node (lf 113643749955258445145505848) (lf 9445480653445977653284) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9597689991) (lf 70926620958785) (lf 855775192826740774) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 954870333990141982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302231115) (lf 8264961087021922041886) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 1062977069569114216) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243039678253408274) (lf 3260711) (lf 8781713122063677227050) (lf 1243039678253408274)) (node (lf 101717107957927) (lf 1008918479804039244) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 1135030259721961512) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 8781478916191355863048) (lf 16040714415) (lf 16040714415))) (node (node (lf 14765211796) (lf 3391829) (lf 1044939574134423612) (lf 14765211796)) (node (lf 35738356244535) (lf 102266795671606) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 9150666026733141884986) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 8707691943194918322190) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 900803493189976088) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1153037513016737812) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360888) (lf 7674638258362913259556) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 110511187370119) (lf 141304224686273) (lf 8781713119864653971494) (lf 110511187370119)) (node (lf 132504104607919) (lf 131952334995496) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249124504285802504260) (lf 9150485867354883948574) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 6272631650169745866760) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 3195187) (lf 936845484885508144) (lf 14295408773)) (node (lf 35737953558553) (lf 95667712540696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745107) (lf 8265006131814288850990) (lf 1745107) (lf 1745107)) (node (lf 70926084186161) (lf 8560172030501967134728) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 319523) (lf 3440993) (lf 1062977062656868412) (lf 319523)) (node (lf 12953575611) (lf 136351925076026) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 9298276011418640646208) (lf 2056413) (lf 2056413)) (node (lf 16712114389) (lf 9445471637450629873684) (lf 16712114389) (lf 16712114389))) (node (node (lf 4094042149) (lf 12214362166) (lf 4094042149) (lf 4094042149)) (node (lf 117111747289221) (lf 9150404799263056248856) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1071972720931880998) (lf 7047258149) (lf 7047258149)) (node (lf 16846250171) (lf 9445561718239270469668) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204363) (lf 9445872513900345131228) (lf 8781713118765142343716) (lf 1204363)) (node (lf 61027123585063) (lf 16107462768) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 8855392002071987912728) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1153037514895786032) (lf 7047274535) (lf 7047274535))) (node (node (lf 13691338884) (lf 3178761) (lf 8560118005998136262698) (lf 13691338884)) (node (lf 12416606357) (lf 900822190994817082) (lf 12416606357) (lf 12416606357)) (node (lf 100949364644900102929432590) (lf 927841584031383592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 8707610875103090622472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5973155865) (lf 3473729) (lf 9445795912016963928112) (lf 5973155865)) (node (lf 16711688377) (lf 116558836432926) (lf 16711688377) (lf 16711688377)) (node (lf 581655) (lf 8265006136212335362102) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 6125057700878335901710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 127005338427527) (lf 3309935) (lf 9003056050843736145988) (lf 127005338427527)) (node (lf 4362592317) (lf 131955086458956) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 9298276018015710412876) (lf 14832804045) (lf 14832804045)) (node (lf 70926621139061) (lf 8707908119275567382548) (lf 70926621139061) (lf 70926621139061)))) (node (node (node (lf 13221568645) (lf 140754267521214) (lf 8707655927592038826022) (lf 13221568645)) (node (lf 105015105904807) (lf 1080953530968047640) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595131529) (lf 1116979577059868702) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 134154579509308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354310790) (lf 3408159) (lf 8781505956480817807402) (lf 927837191354310790)) (node (lf 31339772796967) (lf 1135012670153392192) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843434573) (lf 1080973869248479272) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090799) (lf 7010555456314998652936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3959676955) (lf 3391821) (lf 1062950674377441336) (lf 3959676955)) (node (lf 102816351084699) (lf 16912449576) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 7600959380553625829434) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 9002776797980024717326) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 57727112241161) (lf 3449251) (lf 57727112241161) (lf 57727112241161)) (node (lf 96718788228421268288241712) (lf 138554572243056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589652176) (lf 950373879711924232) (lf 140752589652176) (lf 140752589652176)) (node (lf 141303956300009) (lf 765702100633337892) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10134610055) (lf 17249050849) (lf 1062940778772791334) (lf 10134610055)) (node (lf 1450033) (lf 1080971123556745246) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 7379535385880762466334) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465800) (lf 6051171642093026263048) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10268876947) (lf 3195179) (lf 9445831937515448074282) (lf 10268876947)) (node (lf 101717107859607) (lf 1135023667417153620) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 6863008546213539004462) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202605) (lf 882780298319200264) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 105014032031887) (lf 3539285) (lf 1153025966801928252) (lf 105014032031887)) (node (lf 35738356211743) (lf 113261912113206) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885001) (lf 8265042170506912530496) (lf 16711885001) (lf 16711885001)) (node (lf 13724936101522781798484) (lf 1062927584633257998) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 129205167055019) (lf 10939990040) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663171) (lf 1116976278524985368) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 950360687451242532) (lf 1892515) (lf 1892515)) (node (lf 9445854496202495295672) (lf 9002803831672416895012) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 109960357789828) (lf 141303956119745) (lf 792726996932493354) (lf 109960357789828)) (node (lf 131954281685166) (lf 138551552344104) (lf 131954281685166) (lf 131954281685166)) (node (lf 15906480331) (lf 8265096195010743402526) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 7010501413119470108680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 3473719) (lf 1098975073886765104) (lf 3691241495)) (node (lf 66524279136281) (lf 109961363914776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1744981) (lf 9150485876150976970798) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 8560226073697495678984) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1368227) (lf 3162467) (lf 1071986461069115452) (lf 1368227)) (node (lf 106115691307167) (lf 113262583201856) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 9150503904843137646664) (lf 1728667) (lf 1728667)) (node (lf 16443547861) (lf 765693304540315668) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351139265060618276) (lf 13087752250) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 8412670170696942895236) (lf 8264979098121896673304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 116009885728810) (lf 7852564549) (lf 7852564549)) (node (lf 70926889558077) (lf 1044925280483246116) (lf 70926889558077) (lf 70926889558077)))))))
set_option maxRecDepth 524288 in
private def p40318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d424d7c6250cb12426496899d1365237e03081a6911b068c0d280170bb207a2444c9c711a1221644688d48ebb19bc2fcc6710b0d0e7646889c711dd06862f68029034217b4014879b02220bba186c9c911bd0b0e161830d1dde08cc0be92370bf239c430a8f050586488c305844d121248947688eff0f5217bc2e78dbd1d5e30fc77a803507aa05f40d281a7009a01847348087111226bc77782e31d92030c3a1800b0eba0e744424889857617e473886151e0a0b0c911860b089a24249128ed11dfe1ea42f78c3f061a3bbc17188889b7b05f411589b10316173c2e8922e987f05f40bc817b1d5e3b2411589b10316173c2e881a5052224124d8c00d001e069c2ec81e4935f0cac77049058456078a186c5f924463bd43ad8f05244a3b440be80430316182c3088eff1e021ea461f830d1dc122267648743116a1d7447a839d938e26ba186ce710a0217fc768839d10061d844d88889120a46e41864c3f8c223c042e782c302fa0aec0d2822b1d5e07d477048b581860a22447c88f11f5225e0a38346910f05f40c542c385863c143adc615084305f491b42c39d3605f445a82c324723bfa161d2251da20b047778ee102ee187c0de82c30ff2200c3ff8f011e0e18441e287290d3e198c33686731e063abc10c82c51cd2021c45e88d31112237c1a881da858b08e413f42c3a44a3b440de861f0f5217cc2fc8e710eb6191c20989090ec226bc44388d1244a3b443d485f30bf239c40de861f0eb6191c20989090ec226cc447892d0c860b1416192350d72108477a46b987b6012c30b83fc884317e473884131212489476881bd0be637046de83d507c200d4210841707da148c4b2889712961ae43448f008d73265c36d861f1b82184435086630cda19cc7818eaf187e22f435c8457093548d62fc8e7108ce48d477a83d5006a0fb291ad2251da20b047779235091a3c0291ac6f10dba3c1c4198f02921313fc2808ef507b6012c30b83fe8eb7489476887a90be60b0477792351d9217e4738817d131622244c989b10ec21d6c27f85010b963bd41ed804b0c2e10042338ee1091a3c0434681f50dba3abc781808d067208b41a248b59d3617e473892251da2488c77a83d50bfe00d4280923b1dfe1ea430f81bd247a1d843fc88b511a2221c493898907da190c23386db0d0a1a8c78048b59da206f430f81771ce2064c2298205000e22d436d86431316222445891b901b122d67388ed104f60e6c18591b912120364449c893116948f60de861f02ee26bc4d8888711122344482898b03260c2c321820507361b6c13d523b82fa48e630592378086062a91ac1770bf239c49128ed101861d0c15f828d11ea221c49389af24463bd41ea85ff006a14043ae83eb0f3a1ea43d384131dfe3c1c397865e8bf305f402385f91e0218440c5523191a6272447b45f9808e4894768817d05460abc7708ec91e0a200c0bd87430bf2062c2e785d10c163bfc3d4875b135e221c46888f524623a6c91a828b064e0cb4757808d03cd48d615d82bd034a08cc777523182f606f415f9230a467155c09c523188a6001c146522f834e005c0f2522d8a560bba915c5532453168c289492b936e24aa912c17d24463bd4912800f0056011c738829d05563b247828ee102f6030c3a1850101b622bc44388f5051e0c9c19683291d5e3bbc913c22d03c148969118ef502fa062c154829d055617442f786111ce23b247828ee11e02030c280817b0e86200c3af89af110e23d41478327065a0ca47578eef045a078a911c17d0096185c0c548c9936e2322910c67d0132079a90fc88d1306173290ec093243719e40f246a78b2e15442dd46a38d46174435348bd82f2014c10b8194817f276445e40bd817a005c05f5217a436485c26484bb1751486e90b8b93097e2e325e9c30305f20c145e94beb85fa0c1c5f55219899218e48d2521797322e7c2618b8aa4231e94908521580a2187c0ca521395fe2dec0b68b18999f336c66c8759199d484637887fd1b65483e2928145241b02642c3520b8e96181c3c0493b8bda1b0c35048b9812a161a44dc9bd137e2472330c661186a31dc31d8c74913327044e18899113624ec45c842d0a3e0482904c9c11df726a449d4c3f987e0864781841d1df530fe757841d1d5919863308c3f0c7230f2330c63d0c7e321a32fc6610b9e197a903c7330501481627b85510a71480e0dc81ad1d0948062ad887b0b7947fe269845b096147f60a08162a3f705dc0ba81791f4947e612191f78cf21b6270ace150a7147d633d81e4a3e71fdc3fa85eca3e3052c01444538c3e065a226c4530a4e11328f7c3db0a1a184c200467787b6120c30b80f5080119d633b86750b0d47b62b08136a3d7050c0a28028a3d3158409c51e792ea47964e78956a3c7273c4ba447188ae11c28f0c463096d477e29c88350b0d253e44d894ea3bb101c22d84d10961476e20384b4a3b31fcc41f51d789ba47562cc85b8a3a71fb441351d188b612428e7c7990fe6210c1248348868b19e40f4413b83c207940a3867b0cfa161a098c13b0a5604c21a1c3450b0a0d0a8e6c61d0cd21aca8e5c24f035547263038656a38f1a4c8e2c69b0bd9470e0a68164a383153c17f87b2a37f1b9c3709176a37b2e1c5dc81711649146627985190ace141a8ddc14102c946e6738811b1da146de045808f0b0d) (ReplayFast.packedGroup 6 0x4a1e0a09286a5c703a409852e18a8a13342da52df89f6161a920c385068e0d2414c9240a5bb18ac32d52db89ee4a8296cd1b700514b5e0548028a5ab158c3ec853725a703a409a52d18fd2208a967c55b24494b363c887d8a597166427085b8a593193c2f6868f0fd6207a963c537258b0dd48e152c38b42144a92fc4f724bd4b062c28822a57f1e3c3c585eca57b039401452bb8b524ae63f68822a56f1b1c25752b5870620f42c28164a5670e0c8dd52b18fe21fbc2f649b389f626ca957c6050cb54ab610e90fca5571fcc1c78842a55313dc289450f87de143a953c6050d3d4a9627b850e92f725f44bd52a38b52207a950c0eb0a254a7e336870d00114a761cb80838d922102040c081001a020a94dc59b10453b263278ec8a46f18943029236a5331b3c36985eca52f1d943ba85ec8edb218c3c687630eda1f9c946529585220d0a949c7e5069e2022948c5a910494a3e1488346a51b20ec945c6bb0d8217b2944c56302694a1e1bd810f02c94a162b18ec0a50716740ab52818abe19543ee51ef8ab647ba93fc67303c9495e2d28699104949460748156a49f0f3c3e383c8a48f03ac0ab524183be17b291fc0e701be00a291cc59d2463156c43285bca44b16742de521b939e27324acc959101226fc4e851ef8b3a21fc2de442f885e255e4ab8937939e24da8f1c9bf12b13c161c3810f23853c0e3f9878d10ce0ddc41e4e9b8ab63a6a780c10302693bd6312883a9da3478c4e64ec98f1a19242f687f10d7620ea760c10702693abe3b1876d0bd9230e4be88c29d37166c43885bc9cd325ec4be89c285d7041c3cc82ea9b7f040c8e149838aa6168c28848fb8b3e0fbc28848f9811a090c90d48f780e6234646889c7113d238e318862f0a7123863f988d58f3220f230dc5f30f4a190a2e5c17f0c6247ba002c2c31d06001476044538c0a1962015c6070cb1002630286a0800b48fc77792411d92491c9208ec900563c143a182c31d06180491f8eef040a05d46df85cb1d5e001474d817f046e08d42298f031cd2021c0ed88e1136e23e44c1828b051e0aec15e80091da217340f9861b0c3a3c040d48eff24d6019c03287c30fa614e2002c5cb1d5e4904764802b1e0a1d0c1618e83247e3bbc1028175058e0a2c47d899d11ae238c46a8e69047a3c0c334862100092356043805324ae076a2e5d2411d9200ac782874305863a0c91f8eef040a05d4117822b046239a474d8f03058e014c310828b24620662015c2c31d06172c01585ef0c0617f42fb8ef51e023bfc39292510ce6123435045cb8b963c0c11892508b974904764923f1dde491c10282c31d0605d42298e9b0b8e4904764923f1dde0b1c3348eaf045e39a4029819911a6272447b85cb0515114e1158237244a3aba015d23f1dde490476482c31d0600ac22982c7057a3a6c768822b046e3abc781861d1dfe1f2c93581f31e01114e30d923f1dde08149208ec905863a0c0ba84531e0608c411b823d1d5e3a6c73483330c3e014c0438eff03b6181c38c88e1136e23540c881af24721962229c5c9247e3bbc10292411d920b0c74181750c423a6c11582351d5e39a4199808703b623844db88f9051500ae01584531e01491e1948ee088a70b0c9238e82805700ac9278eff08a63b8293ec6e50d6106260ba8188a4b323544db899b0d61114e91f8eef24823b241618e8302ea07c4757822f045639a474d8053058e06cc22992550311493e91f8eef040a490476482c31d0605d43928ee1065207c4757822f045639a474d8053058e066446a89b71226493c1414005833200140ed523f9dc248fc92c8eaea47f0b0c741822d1d8348fc760527b808200a293cc47f095d49de04b8586a4eb08b433981e2a44f0234913524f8736493a939c115061d49c62af8538a4df1e3429c49058ce62412936c537026d49ae39286050c561962934c5630f1a1f6a481c1751206241c4e3899d11a2232c0c981910b8600040c45267846a18ac46f52658ee24982931cb3b1672213459f52618fce208a92fc5970a2549762ce85bea4a7024c929525b8b52208a92cc2c303e23a0a92bc5c70331493e0ad836aa4830b0c74192411e02491e0fe8ee0a483491c92781472481493e92382c31d060d0492752419b7e492c920492f92e224ba929c22f03c949060c192510ce6490404681e4a483491c339833924820b0c7418175040a08ac118822f1d363c0c734862100a6494c35085ef0c1e181477a8eff006e06cc0c4819524ab222446252538e524762928c2c31d06493e75781f11dc149361e0823304f5492e23f848f0b0d49260d98e9aa48f060c1618e831dc207c40fe8eaf1e024916046867303cd490e24585869ce3102c014440187aa14041f5402b8c1a0b0c741802b006e00cc77a8e7107b6143420052419d820b0c741923f83ee3b8291ec5530a7148e63e58ed0a46f1c3432d51ef80ce06a23efc04923dd1f5e3eb85290fbd26364db898ca46b19b434f414f82a2053c014522f93b226e2912c6691e0546e6120806103ca17640d5416182c202da783c67b0b0d0e761ce8274936b0f6c200c48d080112261ea85ff0a020fb223dc48908f6161a161c17d246e0b0c76086111e0207ec77048f5915e22ee4e388f4913b227445d40db8ebe036c449c893136920864108577105137060318538987f0f6c20049b38fde)) (q (ReplayFast.packedGroup 6 0x17429c49c987ea4a924e3c60d0c1e1f544dfc533089126f62cb85b8936f042c01449b18c924b224d6c863273524ee336893a9133163c4e6454d8a9a226209dc181027526a64318ec89343187493e4677808619da4cec4d926bd265e43092f2920b05fc482488d830222324c9c181237126460c09274930f0c0c5f548b5836e480a0bdc17b116926160df921492fb06044d8419182ee0642492c17f23950a360bd828c851705ec145428f82f60a3a144c17b051106560bb8194833305dc0cc419382ee064a0edc17903b50fa61ea83e887d70f541f543ed87aa0fb2284c4f30a11126e2d6849a8a0f13cc283450389e6140a2dac5ab0b6905762d7815c894316b4250449f8b5a127a24cc5ad093112762d6849c92232494488457192fa15c2499c97d1265222e4db888a914726dc4514969939225a2494c9c9125122c64e488b0918f272446349819392264a4a1c9a9128523a64d488e892c726fc4b148dd937e23724bfc9bf13791d164e7874492cb273c4b2493f939e24fa473c9cf11cd259e4ec8966921727644854917922e26824b8c9171321254e48b89529263245c49848ad92e222b2452c971114924564ce8914920f267448348b3933a22ca4b6c9c712d925be4e389969153271c4544745935a1d122e6c9850b9925b64bf85cc92d7261c2e64969930217322b8c96f0ae1259e4b5857092cb25b42b8452392ce148a4b1c9650a4524ce4b48522912b258c291440592661012005c8950015222e445800aa7b3187c0cbc177032d4b862d592e08a1f154c2cf850ea7af05049cac10302c947063c491c0a6ff158c9bf53558fce4d52942c31b2509260e27b8982891300d424452538302494a46fc17f11bd23e60c088f8a3f318b48fc51f5830247d21a2c18106890fe61ed83f887ff0f6c1ff475189f61d42066c4fd019906a60bf81a8835705fc0d541e1830207820d3c17f034d06960bf81a4834705fc0d1451789ee145a288c4f70a21145627b851488cb0f7c23243fb87b60fea1fec3db07f910461ee841083d306040f441e38302078a0f3c18103cd07960c081e49d070b0c741429b83060a6a9a2c55927290e1e1c39344a6971f9c9a5533786fa4cda4d9c793136549160c09244a4cf05fc9335221830248828ebc55923ad4f56014923f020204ca9e9c59d27a315642de53cf8ab616f29e6c59d2797156427185baa793015c03d800f01714f1e3f887ef0d823b2494b87d6a78b05049e1c10f072205aa9e0c78d0fb9144e2aa85a309ee03d428953bf8aee055a289c7770a2549962d49264a77b19543ea53bb829a0e2c0b353b9807201ea9dbc6070f024ed62ed86589deb1e5c77a47798ef21d9c94553b38fce23529d8c829275a20929d7c76925154cae2d184f701ea4caa9d6c68f26114eae313865c90531a543bd8828a75314dc09a53a7880e14e29d2c1bf1f554da621b853892734da449c53a393aa25164be8944a74325744ea4937926e24fa9cfc60b0cb54e760c79064a7371f643ee87651d914e664ab8428a72f138c2e053958b3213742dd49cd8a8e21244e6539385fa1e243d953918b32134c24849cd939a20229c7c9bb0f5d4cd61899334a71b226c1df522f8ee21f624a3d22f128d4e2e3f587e90bd94e262bc93878b0a209a9c2c9bf12714e0e34a9382a6af166c9ab53838d1e17b29c0c59b10ea16f29bfc79106361f729bec3210fad4dee17e93798f121eda9bbc4df0e694a862ab92a091ab0e5446a5375a6b224d2282c4f30a094dce3369308a6e30f8c8d0536f880610b29b6c70b26d726f49b4c9bf13494b0e2aa92c2a6cf05f4159536590b64d8e3c687d883170acc0c582b49123002c4b88890a69f0e249a752a18efa4a829b0c1d31d19062e023818aa6bf101c95b535d8a6a04ca4aec97d12b94d6e2ae85bc9d433c2c74481b31d414d664ec8946a4ff060493f535790ea4c0a961c4f72585143e27b850e91f713dc47d535590ba4d4e364883e934f26a44d353518a5614dc3ec534f85224d1a9a6c77b104d4d2e42d878d1079473e3cc91cf255536fe1c78dbea5871dbc96152a189ee16849505349831e0b4a476c9a911d94d1e18982ea939b1ecc174c2e91399487690d891aa39f1fcc1c4814d268a0d248e7921ca57b4c8c3d9527b81c649ea07bc0f725794d160879343829a05aa9a0c45b0b0d4cfe31c8428a67b1b24441533b85720b5c15b530589ee168c07a930485d3273c4dd42e785ce14dc174533990d60f3299bc79926614cd607581072667155c09a533190c24bea997c5770af20d1a996c4f30eb2141a995c77d0a2523861c488e0a6531574993c10706264b4a992c4a701794c8e8f289baa643050498fc10f072a0592915c4f724554c762b08134a63713cc1f18502a62b157498a53198072027a987d30f05a123f64ec88fca62f167498ac86d0b79491e2d19246a6271b3c98452b98b52051c95c9311855a055a987d22f11f94c36074930b828e4bf24b0c9d912c2148a984c7930f2e17b2983d2b3070614dc41e522989ee48a2982c5570a254c0e27185590b71248e4928922a603033c0ab52ff81d24bf62d48156929b26a44a652fb8fce20f297cc77d0b42208a97bc31d02614bd618e83d2a5e70ddc1e752f190f24baa977c38f23854bb642f92eb8b3616f2974c54b25cf18e43db52e580ba01fa920d1f32481) (q (ReplayFast.packedGroup 6 0x14d42c1816a91f7154c47d553d8aa61142a9dc5d90cad54e64358383079d51a602094689ef73a9408c8f7a8ef31f9c9d68778a3e305240b48167021a47c2a9bd309108154d62d191bb02920504295810d02ce14440448045005154ce3f28808aa63022405d552fa5624c4e41e9313107d54b626c86c70e7954ae4b888ceaa5305042d38156aa4f16a4a688822aa4b1604248552386ea05341a35521829a059aa8fc52b0a6a113a0b2c87724ad05260a4810902c95476345951b8f660ba440755198b52545e0a08156a38b19b48e255158c8a01cca89c8a5131d54463f992c71079543e25384eaaa1b115c24e550b8b0220fa149c10d052554262a0854b1811541e43695030b7a5416294852b256924ce49987b6aa0715e42bb8383283254061c1883ca9ff1b2439b54d38b32534a216c5ad080610b2a7ec7e50d0a202a9cbc559272d53ee05a8166a9f3178435054b9a9720572a7bc14702ad250e2c883e3128515c62b889d4a9eb1e24a6b48b783c2079c12487f110852276345880a8a3307ac0fc81f7216114260f881f321f5106e0628112882f151ca7a412189e6105c4aa895f23ca258444e89bb0242106c3da441789e6146428494f7024222dc44e8961138a105aa7bc419084a25844dc87b4a9eb15042a78c1ca9e716442834433888210cc29c54f18c52189c29c54ef8962094425754ed82de321aa60c607298153ae0f881f7211953a634c809ea9cf162ca1254e58b225092282c3e30a09538e4bd85b4a9c31ecc734ce690b69537e5858b2502de2ee2a6ec34723ea0d0aa6dc3e308e1536626d85be991705bc64554d78a8253563ac85932849534e27085bea9a316140ab53bf8b0a4efaa67c1472911260e1f980f3130552b632a831f29421f5c299877508a252b422454cd8ef62082a65c5a50d321242a64c7590f654f1e3c6883d278e2102a63c00f00f94b3618c92cc801724c400554c5812600a24c9c0931325530e3b887d6a983181441054bf92da249aa5ec67904860792a5dc72b0b7152e6a03849ea95f52bc41054b7811a0792a5ac6cb2967135425954b180b64ee2a57c7250fad4a369d6928ca95b00fc61f54aba92616a443087e7104a18340a3837723b20d24998866d030214bc98494a987be161aa53c6150f0152961bb94a38d92476220bc4170f69528643e9280a93f0e0436b8840a93b1e44433936306fa1f7441e88410eea1894958549b8a6e05aaa4cc1dd033600a2a4bd2b1107552561b8928f828e1fb49475373a9261f9c43085a9104a18349989373107d524e43087e724b5524633685eca6c7219c9b1548f828e522a4b5c96b125e0fa2a46c7990da251faa45c29129131fcc1a35487846e1b62a42c3070c761ee2a41c1df069152062d38586a8ff0df4958883ca8fb24ac1f4547b801a06a2a3cc931119d51de2ae92248d9b1b4436685eca8eb183c1fe5473894a058aa38c55d25d951be4e588049287140c4a1847688e3164423889430a05259e3f28966926724cc4e1546d866a244648889d6a8d7041403f5469808a1442a33c7f31085519620384aea8c7041c09c546192fe4e148e554138d0a504c23753ad8d2a4eb2a2fc45712cd51763c58750a8b714a429b8132a8b316a43a98822a8af01141fd5455808a514e30983fea8a3100c76453ed8b1614f426383e327d9513e0b5944d815202bc01453878b524e1a492c061124951269eb91fd072e02ea3b6c76d28914e1e9c392fca89718fc9bd54498b4a1a6443787e7103d511e2d391eb02ad51162b183211359474626a91d0a783218c9e049ad8f1a26b2a21c85b0fce51063c6883a85330a643a8543f88b612daa1ec617187d50ee08191fca87315cc0ab54378562482c15c54358a6e04e2a19c94d12f150c60228c3ea85303a4a14456f8ade11d29eac10527a950be2978586a85b101c275542b8cda1a82a14c32102614ece42f93b2a84f14cc25b442f87c616442178504a84b4af4283542381ea1442a10c04507f9507e9d08804a83b02c48fe541b8112027aa0cc53702c94fde26c93f6a82f043c8fe541588ea504e2b78804a82300fc03e540f8f320e544215405828e1fb4a02540d80ae01f2a05c38f28131fcc41e53ef828e1fcc9f75407929a2302a02c8251046161c30686710d41500e3408476a80314cc3ee53ff8f2a0a543a84523a36e027a216c5231df610b24dec55113791af623086bd095d4ff63f9858692af181c8e485db0f01042e4ab8502819b042c06653fba61220ea9fcc039013e005c03e46758cea12ac232537985fe4de29fbc40709614fd6201849aa7e7183434f53f188ba161a4dbc5350961044608889b690e3156c43885b8a3cf479c28149439286256a9f7c83b0946161a9cdd39b23f94fb628291e512ea16d29ccc59107c64e6428253eb8aa24bb29f4c4990e02253e4a789aaa7cf03d43c04937885224dc2374293821200a2066c29301994f9630983fc8a9b15343db53e3a646140a9f0c59b10be16fa9efc45b095d4f762ce85baa7b7162c42487590b6a479c283539b8142126a9afc5170d720ae2198c33112cd4b9e3f3883ea5934794282527d90a64b9a901c85f240549d630483fca397472c3d7521590921d648e052038f324bea8e5c51d085146e63f3883a8ef31de441d4ec988ae12625f5c29105cd276630483f8939f00ec01f8510939b) (ReplayFast.packedGroup 6 0x1d1444a55a3823a01baad0c3130271567e3108194ab3b022405c559b81260d12accc7dd0fb2192494b558f832a562e322958592e2236aac1c05701714b4e18e92d2aafb2c3c876cb3902de2bd2290c62d11bd106e31d826905fa43b2167c5630fb90b3616785210599048e091841a8a1b0acc28682b0aaf7024c12081e4aaf3019c03084b0aaef19cc929557184920792ab3c0731262229a917c873245d365620184c109350b9629b883b107a18b412682e50355360e6c18d7d098236526bcc4cb098a13346bc4d83897a131c6c1555f8cda1a72aaec4ef095d1b0e361840d095d4dce21f8609007e0ffa998c535086e04ca4a1c53f12854716302860d0fa942e62a284c10b69423e2a290758b1e16d2827c10f06f605a23dac7890c7e1ed2823c54b0c72518265ec63b0c7232f22b6c8610fce15b49485043846207922b6c5a90ad93c9614d82b68adb3c949b985e30baa21843f3883f0ada55727f4c7130d413f9607585109da7265c7f88fb103763a124cbc997035e071c74e49979da606c4827456d8fce2184792937307be4cc429785870baa20fc2b69579067e265a2b6c7e710c2208cabd87e710c2495c79293732662208c00a801d0ada1e5c294934b266e121c2dc83cd03520a841a19307063a559403d956b13da2ab45338fe29e4b21843f38f250026008404f85a9091a2092792d3310f2e21843f3883f269642e40be80130042060c2b693310f2e1e4c299852910c21f9c41f934b1fd2027c98385a924ae209424385b908920f341e78661063a09f411e904720863f940ad8f24a08f29ecac79582a0873fa4009817f0306006c0d98aad039201ec18e90429fd306040c1817d1fd244a4816c1f1211d3eee307861310413a4674881c50372074473a4e919f76072c0d98e909f77557c73c4fa79f4e42bc7ff81eb21f13e9e7d381ed03ee3f127d3cfd903e24212765c679296d3a4e36384e70e7d346e2d2869b10492ab655681cb03663a4a556d04703623b2a553c2b9151b031c14d4a6982b61982533cfe506563eea40ec611104115b69988797266e15b40bf81a9003a4dca2b6c81d10c21f9c41f82852b2a19b42b683ce903b4d2c43087e7107e4cc43cb95952b2e19b4ac28d1b151a0a143c985330a520d0c40e86c90dae2a045338aa71556355c5569309238a18f43bd860f1f4e3512533cd1b14d2299c9b94aa78dae1b2433687970f2614cc29487e710c218fc31d8d4315522a9c98491c50ef6183c7d3c8230892166c2754a81a0ba3ec40f89030903b0a141a1934b10c21f9c41f93310f2e5654acb866d2b0a346c5468529103a29a45568a8104c240b43899027207207c47d3502d8baa19b435086d915521694ab7863b205a2a9240ed493050a0d0c9a588610fce20fc99887972b2a565c3368d1b151a14a43bd881d2612299c55590752abb1a8438983cea0eb495c36c8aa72ade18ec551902d90a641d268dc8610fce20fcaca866d151a4cc43cb9337064e40b4ac595790352346a816c5d50bae4dca807c547099655da68dd57d205a0ca48154a8d90c21f9c94893310f2e21843f3883f2696565c99888610fce20fc3369585201e0b1c0c682850a524d2c99b95710e2615b41a192f1151a55d468d955d2ace329686a81f120392a361638a8d06660ca485b8fbf0366329c652885319452a365468c98aab706cc0dc8fd2951b2a345478d1b275a18ec68c500fa6621e5c43087e7107e4d2c80795950cda556cac2959722ae44140fb900aab2f1c34229555ba01e565443087e7107e19b414293310f2e4d2c389856d2b2e556cacc5597a9821844acb5599aaca221cacbd0bb201607c48ab5579830219e4abc81e6ab2b2184ac4c7e7252142e6ab28719079d403e43087e725220a143f38861107e55c4336856d06861c4c99885292172562436b95851ff2403c7e0832d2b2a1be4804848725e213aaacacaa9154e4dcaac9cae50c722b222b6c2310ada558a85cc1b310c21f9c41f95710e264cc429b85292b121b5c11e92f1079a05a418e90b92b232edc5ee816f187942e685c915f0df256448aa50b983e2430c37c90b92b23121c275558f8c72198465e816f17ad563631a801d002a0f6c53c8a7d00f6113c31c8a70ab17006c00e9308ab1321843f3883f2ae2561e389827cab0b1844aad8886ab0729dc53c91c4ab035604ac1900d03f63fe2ac1c1f703f24562ac0cfd5220e07f4879557f8c22221aabec32d0666415aabdc2ab079955e60119308aaef214ca705575aaea0ccc19490aeaaeb455c19690baaae7090c0d2557190c20f3aab7c4d30b7155b631c917caad72dccab4cafb02de2c52ab3d17d20ba455c163955caacb530432c499790c21f9c41f83470686054433c81e50462265aaaed55d1a2d558e11895609cd339a43db55618cf2078aaafc1bf1f4d55764298d18804b00940139308aab7004c00a9308924b18b449255598b2e15442de55579612132c58047798ef22092084c83f10821e5c95840ab8a6a042408680ab096155562c685b4aaa7163426585b4816302c4055c0ab00515546273873f094e1cdaaa7c5dd0bc61b62aa6c5d10db1552e2d192a4aa93168ca7b456d86860d1c0a881e4893315b424c52d7829254d48dd814102ce03cc08692d6aa8f15dc2bc8348aa8b238c0d5554389da23ec275554188c600a2a9fc4b50966)))) (q (q (ReplayFast.packedGroup 6 0x2ebab56c5612c8e03ac21d8132ab43132c25f8ba6911f13cc2c889648217042c21445cd911e17323d8c1072b41146e3d8851b0f7110be2648639085d5aae3659464ad5316442a0863907c65a9e9f187b892cf04fc4b3541f8a82507ab50c35b069e5a82b52c2b905621d2c14d56a3815a4782b50d4fd2d3f275cb4ec9232d095a6e5158bb5145e260c8f54b5f9762287c5118983005115c62d78b5716be2d945b3965f0fca04fc22b8570ad330d6c1af8b56ad2f041403b8132ad2b5a44309946907f95a4e0a39250ad2303ac9145403a8064e1ab47d2eb0a525a2ab46c38b23855a2e3f38397107949ee93d92fcad13168c0a3968781ea055ab42c34d04e20efab3fd30b008259fab41c55909ae16eab40c59507c64af2b3fc7ed069259f60ee809ea51f0e14947567b8ea659de2ce9676a74316543ac83e325264e8428156798a4e16eab3bc55101ea4aa2b3ac10f072246eab39c5910a0959c608680c500512f5e31d863917ad59be579966d82e22c1aad9c17f2b651ed617e87b4a9fb1654a7e48b7812622daa42c54f290949f62a2927c885f14fc21753998a7e4e624e3c605138d360e33986a0833f05fc0cf4d799af2360a998c527266154461c795108a1307ac284548b8712522a9bcc54f26f110161eb8404ac2f162cb0b55978c4a565aab9c62d2ae555be2cc956e85cb0194172412380b2048a821c679208554262a79508a91f0e24a4752278302489ab09c5512c2559ae2ae92f090e3166c4385541896a12cc2079540acd3269c385566790d60f2ab32c7970f264ac4945883ea47b13dc91e52bd8eb24af428146758b0e025433a566385720ac43a58780acc305340b1542387b6168ca11526f89f20f742b1926eacbf0d3ca7e565d8ee22082b2dc8611049538ea7189d492b314f42c987591092256428356598b2a5052b2bc5552a9559560a383772911594e18e83c8aca3195c55e91aaac9703a494256478b463f92b1dc12107b6179c2ea91ef2c8e0484517859d2c9658ec43693d0ac9747bc514563ba3de17542ee8657144658ecb258687141218e48d5539187b60f7c9c8564f8c7221b48d8564d8ab2135c9ee564b87b659243ac8a16ac9315442cb92a4ac8f590c3c0564587b6590e2a88597284559063ac91b094fb18f453e4a798c7e29e2785c23b07993a867858ea1037e072c7da563f86461e3443382ceac7b0f6c7f2563b8baa178c090869ea83f1d64a0f50738646158c9b1412190c216a456083df0bc6179c01385eb07ba008c2ee85d5003a0564090935b25ea03a418e825f02ae53dc8398131079a1614511806b104a044c34086a1090e58ec158829b264e0de429d8561016e12c45148a09142618e449c563b802a58e62ea8886824316a480d80150b7e008c09081570b0a2094243809e8243406c2d493d125e214ec06780f50fce208c3a989e3158216bc07d8a1714522824090933713f104863c482ff0241406e80d8a1cab270f4c39585bea0e716a400a802302ae1614a748824a03705bc4f1500f8b0a20927d8c7e71049290e521863914713c2e78590730362406a74ec58d201d2af6ac98ae2916b3a4455e88b51f62070c74e563787b60f742b0844eac6b547c8f456338676161ab15c7ed104958963cc962aac4716a41ef84f915ab051c3f68586958b2b5425e84c715892b5656a84c11585532e1ed83df29953f962ab8fe4ac3b1f9c1ef84f90b5249960a08586a07b0f7c1ee92b6957b3a447618fd9036240f2089c8450bda5874b11884d10b2044cb129265157958962f68a2915831dc4a49411395e22b043c681130a56158c522816f256a2982089c31f0f1a005427c802707ba007429c9631063e0f341be9625022603a444382b0ac630e0c1e6562f8b461442b16c56309f20f743c8962b820e14e2b14c10f05dd589eb06834aa6cb1dc42b1832126c95896781837d0535588e50e85ecac430c7c42283ccac3f0994843561d90a62872b0dc1f3212e4dbe04681e69273130c9b789390e1558664319440aabf557c34e866f1075585e29e85b4a83f164ca0f8506ac2b0a941a156138b2e1442407c38d2811201e403856b101d58463438706a7b7151c9ed5571812619e4ab8560f87fe1242b06c08d24fe0dcc922560b8c0e1f1432e5609801a005c04f49b5808a183c4da56078d8a1afc2f64cb1996e32c43ac8cb895170d44ab54a8995122a2c2f6560585460d1ab01c1e103c6003caf75601811a49faaffc18303020d2aafec67f0bd926160bb8984abf7109456355f9887e1242afbc05b00f557d62ec81e4abe70aa40ab55f18302079c2f18028aaff010cabf55ef8ba2221aaf6c08d03c157ae16d95e98c560692af3c743051d579630595e3807a221aa95c6432a560622af0c96f1311577e2ec86a0abbb1cc414155db8e4a0a0aaecc4951751575e195956aabab18acae755d380b6574631681a8ab9f1c8422955cd888a01faae5c30705fa2be2ae4c3790791067e2ee819f0051571e31581a8ab8b016c02b825698cf31b41f18c66ab8718acae0c05b035156fe31681a4ab7b01840d155bb85560f4aadcc495239956de02d81a6ab6b016c0d152558c56069a917c31f245d0cc692a95a6865f0cbc19855b3834e00742f655b180a2567aad7c62d034d56b6243950eab571ba4ad4c61d0c89569e02982212b3d569602d80288e8b) (q (ReplayFast.packedGroup 6 0xa6aab4c5472ad255542638b18aad325dc4bf9379163218fc587552d8b46145a458c16f0a8e1634a9685b52e5622c43a99493161954b62638afe916305bca96858d116225d2a96c86b2e66316cb9387590a521d4c9148b04880b4f8c0559729080a2bca9fdc99d2a5a1604230865127f5549e1bb91d8880b151c2028a4d23821d4ca938b26949b270c4bd9555097a27944f48b27163a21dc2d48a4c880b163420291c12e3e26ec458d21b113a55a2202c7530eb248ac58f43e789e653cc281896101860f9c02a862301aa22c4202572982de5ca4b988753161a549e43b9526ae674c2c586572982de5ca4b98c16f0a8e5cacaaa84bd16062674b97c5752e5b160c0ab572b8a8e25dc4bf939315e95ca63a9875924562c12b93c54710d60ddc8ec86c72e4e555425e8b02ae4f25dc4bf939321d95c960ec90b6ae471024319572190d623823bcc7e70ef1599e1be9666ae2b22741a881d92e2922763f2889ca7c74f8c055522d8a5248b2749ce930e6d03360a180ccae3f53dcb8ec57710d60ddc41f95472e371b2476553e3a6724f8ab8cd6d5219d5c564888336ae2705bc582533986220df499c489d86a22272b7ec31106e20a441a182b12def0234b55c043013d4f8e589928d82de2be262dc3772811293636387e7276220ea525c86b1496293462d8da58b52524c3f388290ed24a344124a3f89b25aaa055ca3f01562e14612c103256502ae51f8b85250e02acb7b8c251a5636242a782ff2e26033c9438d2b0f1203d4b7e8da51b5e16449f19424ae274a1c6958789028254646d796811b4a168c0ab56f7adee5c4cb8a56f7ae260504b7b8156ae275c4c06793ed17255c4e2a3858d2a322e4c8f395358eb22efa055c0ab184a5c4c6d280f515c22b8c1c19534ae274a1c695878905fe153c2c89713019e5bf4a1293e31b5d5c5ea0d91fcae274a1c695878905fe16442a78ae115c60504233951902ae36bc2bb92bd07c205041c192b30292059c29585350a6e043404488430052543cb8940abae2e5c54b8b80ab0ea648ac5d8571781561d643a99493177d59c60a09671237502ae05596f72e2d59c60b380892ce15c5e0a081572e2b03d45d856f78b462ec2055c5470b1a02aca8c80cf2dee141a055cbbf0a8e163405580cf265a5bde8f289bb2dee470458456f7a50e2d92055c5470b1a050423381570aea5bdcaaa84bd0972151c943955716ca287c5118ba905fe1e2420392bd07c24acc29580ab2e2700e422556f7a50e25d44bb897f08ce2d948e095572ded50b6227942d08995c460ce8632947f28fc5c2570fa65626d422657038a52502251fca3f2e025c0c591570d8ac24c9a97bc0e925ed5c2e3cc837d020e0c5c09881352e131584b84570381d20c7409893a92e06041c993856106fa5c2601c82ef2e0f016c03f570381d20c7409880390b5e119cb7a970715c62b846958d51027e1f944478da50a821d6423589bb2726334a447c0e92e0511ae90d91e50b2a15043ac850308d6223ab83d6f5063a03a4098803908ce288c5ba8b65143e5c1cb818bb0ae0f1e243f2875916760bf41a88898a3cf131c1f191e70b695c161c083c8ae07155cb4a92472d2e47aab80d6e916455bfe25984b7080e13bab7ec0cf01ea535c6d256fb8fe648341a456f98d16201a9afd35f255111ae2358804a6bf154c9af56f7a43624fc2ca868b282928fe51f8bbeadeb0ddc0a387f3069203a418e93a9079202348219466ade71ae428b4a3f947e119cb78c0e925fe0c7409896ef828a4c6262cc17d0561306e2638b9297eb1d4c9824a3f947e2c8a5f4c3810ad928fe62c85a9266e5bbc51f8a41184a2fd42a3878901fe52ac600813f06ca2184a4987e70ada20943a9860d07022fa4b7887b31372270c05f897b02ba555405080a30972306c8ed87690d995bc617e8bdcaddf4cdc07d816f1a561e2417f94ab1aa20d94a49856d0ea60e048e08d07137223f4169818f19a54cae2a9932aa5f3076419b4c59a5f22f3c6408c750a9e163426385b512ee25fc99b8c592ddb47049f1c75329254be699b96ed0a9e05bc6c48d2b10c2524c3f392f90ea636948e0859107c64f8ab76cc25181616342a384c70b6a25d48f2886129261f9c97c87532636307ab75c5a901ea1df49af56e9976e05bc58456e784e62cfab72c2e90a355b8e31c863b16615b86357950cadbf003400780b68adf4db43db456b8ad615bab6ec38517d5480e1c99202a5f7217c97d56db8f5e5b661748804adaf06040468028a26313245bd50879fb61424843512ba27e428419691249e7b43648c081f120413cb67af8f2d03e23cf2848d091217a44c41969158a12344ac8588329212144ae199832b22555b5685087a921b15b4e3448706ad4f1504b5356d188a61814aef56cf846e08cc42153d58a564f52b66c5250a6204cab65c5d10bb21972b64c5250a6204d29d4c5292751067e0cf81a8ad8f041403456c587c618fc8d056c3830605fc176535da6ba0ea41cf96c1a1ea43fc2808f82a6bb454c1d9910b1f0a140488151539f1a454c280915ca1d7149c9ae43a5a1d60ebc1d283b721e543aeb6090eb076644dab60c3a9073e43a2b5fc0572d7b00e403f5695ac8e168c2ab9694ad770e34407933d28cd5ae63f386c910ba20eab5bc14303060a6c2f391eaad6b2eecb59c171164d5ac658f96af82e2) (ReplayFast.packedGroup 6 0x2fc46008759183e1a2c17f91509803119c3fc86a318012f36461839b02b210142ce88810b7e0f4c3958731179a30043d4917d100646b2600c68b2369230e1cd8159080a033c3fc84670f3a03d4156886d079a0df41bb88c327f62f345f882ff18021f947b44bf1ae561f9468c48c390da0f341be859d0b7a14a42df83d30e3e1cac41d8bcd0fc25cdc4618bd997b20bf45f8573785fe0c1c595572b918634a27b4c8c3183d2f3634591509497119c5258bcd1ed21a142ce87f90f3a1a8c43693d10cbe5d12b90c05700f53da65e6859d14961e747b481570b0a0c4443685bd27a214a432f883d10760f040a284672d565cda7b4cf69179a16740ab814508ce5c827b4cbcd0b3a3da452587f908ce1e749fd81570b0a5cac18882ab276e5cf43429745078e0f0cba15745a7a25b8c8d6574390da0f3aba0c5d10bc21e02b9ec59d10da16f49e8852910765cdcb9dc3c110795cde1e783812b7e020445a8b3aae6715042a78c1eae572f347b4875b0b3a1e743fc8157028653dcb3182b10ba60a6c1be972790da0f32b6cd1491fe6072c76a4e738236047473953af82363e527d1c86d07a52f361cd815909421a147b48a4b0b2a1fe42338bcd1f465b6c9d786a323694ebeb6d8fa3078e575c88e826f21d94ce6aa394f69f471fe43ce93fb276e3e8c99c91ac9f470a841e194cf2db12f361cd815909421a147b48a4b0ff2119c5e693af0d4645447d191b502361d6460e53af8d0a1fe4233879d27f645447d183cd2306046c1bb8a4c979b119c5e693af29ee0ddcaa3808d2e43027c02182b8a75f119c5258f69073605642508685179a575c58393af2db71d645d753afae42453a5e6c79d0ff2292c1cd815909421a147b4846727f650c49d794f706ee533c2ba954707920a94905808d117e410cb31803928ce1744294853324a60794a1684b7045613bc5e6921717b632f44cb9014a75f1e7423387f927f61d4cb6d83c5275e2c1a100c1d904014ebe233879d0ff24fec3428159275e5c860ac956b02361f94a0f8baea75f3e2c9d796fd807222fa5e6c46709de2f3408e811b175e10bc5c856db8d0a105c2ca815907920df4419935f21de4534ab58b630dd21f943c496daa863184ca1853fba7f628eab79c63b23593da67b496ed90da55629d1c59508ee4e8c4024da18b460aac6d0546f8f32210290cc7e512ce51ba7b4c39b02b212843428a4b0b2a119c3ce8f692a92575cb6c922b09de197c90c8b90adb30bcc3a981592ad643b43f2863b2dca2012aebc7f90d4553ce910808d29cf161ca72c7f103cd4d7e9af973b17e55266306860f0a2d4fee2e985e10d393da61cd815909421a1452587f908ce3da29d7d13f228a575c850535f85fe0c1c6514f698b464d7c3b5877f02ae05140a185852a920564351809f001a004c00a804328d2260c15885290a5613bc14d837d0792210c17796cf0d9a02dc90b8f6902b646427c5cf8b02323b5299cc63b21d92f368a384c9172129361a88bfe94970e6c0ac86db080a22042ce85bf0b7a14a40ab8585149622042ce8157028a16142de85290b7e53dc233809f008620f441d838107820d14388868b2306421c0f690da94970f4c38f883a92cf16bc4b347798a82152c6c2440581561014250877915e62f345258547164e2934b76528d8ea653ca525d3391495392e1e09142979b2f345798789019e0bfca6b80f5163d369633981e2979b4ce45894779819e2f342a78da50f120bfc7258c8514b62964a4987790ea6539463f4e4b85fe1e2406794d701ea31fa6d2cc571b4a4cdc6424da598ae5c840678c650fca03d463f88c38d16507a250c4050942230c72580cf02de03d45868b0502de151c3c494930ea63694a735197897a5552725c0cf02de1e2407a8b0529ae369617e8af49187230c2504c1990d65292250c4a1251a4ce40554a7fadb21eca45fc08d013d147e0c08c9714fe5262250c5af015636945f9886b2e420df43cc933717fe020c420883d184e04fc5f386a90d8e1f842ca83671832392c22b80a312ca22fc4a4815d0a3e12826d2c0ab1b4a5c845b14da59b4a2d8c188972a9b4b2d8c18891972e4d10162028da516413d9e9d7883a9b4b5bf420288c38156230c43583772a4e1b2436380bd169e0da47b380a3174d368691596f2947718343c048c3ae66230c51e8a3b1b42309a461c8c31aaa2a945518da190ee3692461c365027e21acb9e838111860f0448048c3a1da230c5a7490185fe0f4c5a792272e6d230e43582ff01fe1e240c782d3120223f446189b902ba4de48e080a30c7e1d4ca498ae915ce36846c686c727f55cfe85b908d03ee3f32b9ec56d17755cceb998b06ae770bf45ed5739881e12dab99d56b10d60bfcb99838106a2450c1e0910121da09845a7573386ca0d448af47798b5221dc3bc9492adfb101405596fd18ae5ccc1b88291265e53dab9bc1d9214d5cce5e683112e655cd62d18586ae675c9c1838c3aadfb1014b7e8b06a32f0bcc1839196ae575c9c183972aad4f18fc2c883e32d4d5cc63408942adfb10140558b630622119cb7e9727060e43b2b95d33719ad5ca61889666ae4f0df443587992cce21048a195630e2655a685381f522a14f8e049825aa32f0df443587992cce21040418c91195a1c4c1b3868b232d22c60598028880b4f8c0558405116255a4579571f8ba6))) (q (ReplayFast.packedGroup 6 0x2e04b548b7a9053217c3f3859d10522092ba3c7e714022814b348b8490532814500882917095bce0b696f2ae8b1e641c98842ae7b1e641c98082ae6f21a404156f3ade62e22b95c7e50b2a2e04b9584f30eb225548f1896713a2115c4028b7f0d0a2e14b99c86929b15cae2ca8b8116f61d6498d541392822744a0957158f3220eab79d6f3060e2cbab79d6f30b2a16745b48b8109e61d6423589bb0a365c549e59683170a2dfc342921988ae4862b8acb7b2e0718fc59756f38d4e590cb3b84b907c21d4caac886916d22e149d1c7e50d0a4e8ab78c1eb200d4836906813aadc322cc06a56c58f120be43d954d7880a535cb6256db8c0a195ab62c1592cde301244ec595113959a62d4885d104a20a69d68828acb35964683827319215966133826b19a5535e0b694d6a45303d491455d785721834b3153b18eb220227b3c7e710ba4ec4b5c48298fce16a442e88291ece496aa7cc77b0ed24a62914c77f24514cf641e933d1085535e2028b82a90b1f942ca9714a8b31e64b5d52a38fce5ae442e93ad254550f631c84c90e1150961c99354a80f12fc051815d280e5b824a6c94d12b54dae28d936b0e0134a60888d28a7cb1a14b2c537191c606a29afc5d50bba1962987d019229206bc8384e738baa177432b441787be118c91f4405880a119cb7884169847175c2ef8658981f1504a124c0b801a027a5eec0890a19105e202831d082e101407492f72dea5c2c5ee82b5057200e4233809f003e0a6c2e9888697bb4bdc3ce8467007203a404f801f17ba18544434be78ac201fa5eed6632e3e0ac2480c10705dd11ae2d7813f0fca11aa286c057016d11de1c08082882f101407595490b4658f42ab964708ce105c23396950809105e4c19697248e0c7499a888f2d6e05f4286440588ce1e742028477082e16745ee86db17ce303c97888790a5214ec2ac85bf120212e499b94930fce1d4c412883b0d021aa45eb865f0e0226944bf851b0f5e2f643c48c0b17d9303e2028477082e2f9c5ee86db0b3a119c3ce8c2310da4f4460794570cbe302a5f3cbdd0db616742338be725e221e429494930fce1dec412942b10752f9e5ee86db0b3a1e7443693d10102197c5f34c1f809650f2605c63926e12f9e59f8be7172d2f762ce84670f3a39cc58692f110f214a42ac8901261e307c5ee8c0aa61f16fc3f3882524eb1c4441d4bfd87c62ff25eecbdd0cbe5b12739c59d08ce39cc97888790a5216fca4987e70ef6209441d8711285539ce5df8881279a020459f8467176a515c5cb83e300da3bf25f3c63f00da3c3a480cfbb07f1128643c83d2882f10141cd81590942105c4808c270ada0f047398be917cd39ce5ed863b0db61e7413488610fce4464666cef52ac92406202890117d22eea480c41705e60e6c0ac84a1080a2eec48090ed266e524c3a99485137223f407d8b63199a2d3a5ffc1470b524c2c14f8e7297e717442ec865892030d542b6441788ee24049f292750b52105ca558861266e15b43f38bff28b220945f98355132203fc9af87892286429c3d9832d261d240693a8be924ea52ac9f2927502b215b41e2956b266e24045b15403819e1d4ca0153fb888a197a9f2d27510c20f4a553caa705654cb604480b6a647168c28b922b2932508293ac405177511deb768476a2a3068c0d2806511c544ae8c0911d03ee4082812c55124be4f94b0949cf8876273c1fe4f8b82a6161a7b4c613284139ce3f6834b068e58341e188249b0f02640f44d29881648f268cc5d329f12f3633981e688ef10145dd877d292511ce239856908ed292e7398f8a918721847d8440594962f3446184051a51328643683772e0616f25eccbd9060e0bfc65044058b3a1d6420286850db61e7468c886d27a2197cb798b3693a759a44e94d4f86ee0f22694cbcd11865b6a666c789269132761be83c8983b10e493a4bcd9496230c5e68c1d0b3a101436d879d10da4f4432f96e3236130762ce84050d0a1b6c3fc84670f3a4fec9db82ad10da4f441e69151235a2f5c1be86390c760bfc64e4bf18a824cb25e6c5951496033c20288c30d0a2fc43f28c1d179a0ddc14f94ce983b105c6a78bff195a4cb4991948497e3507c4028c1d199a27444bf9484979b2f3446184171496101434280cf0b2a34a48a7935f17e2523c996941f23ca1f944dd8bff290a32b2694ca4b1a33101436d84672bad30060a387f306912fc660e830719992f364618a4b080a1a1436d87f908ce1e749fd93b72e820a9c1568bf106fa0ddc1c0935f179a078c8954bf194961014342879d08ce1fe446186db27f64edc15682a72e82533c5e6936f21212f365ff8cad0c760c1c8a448c381ea292a252c4a50b0d153630286570bb21a72202c0cf0ff20e6c0ac879d080a167407a8bcd05e62fc4b9988c30eb2333c1888c1f1a521e2443685bf27a212e42a68d8691872f3407a839b02b210144618bf10b3a119c3ce82a910da4f44812865f28ae46c48d180811e2e072c2128cbe8a9b18fc036854c97e30e6c0ac84050b3a22042de8529279a03d40408c5b1a321d645828bf1180134661cd8159080a22042ce85bd0a52316c9e680f5179a0bcc46180cf08ce4624a2b831123462fc4a6b83e30f122d6a600cb8f166e01b47754bf186a22dc25e6c0f511860e6c0ac8405019e1fe42338bcd0d4621b41e6837d06ee) (q (ReplayFast.packedGroup 6 0x2cea760c3131d81500e2ce9692a7d708dc13d53e58b3a53da9d1c061016d4e8625d9450a6db4a64ba2525f95ee09ac5844bf18b262fc290cc3ef2c8d35f62a58639080613cc4994d29a71a146a4e2c8fb01362712673c593252532a6075813296df2dbc6be863f198d2dbe31d863919752d7e2cc84d32cf24f7a53fc4d30b750fd61fa9648938b260c69480f6929f17b434881df88ba077c33f494586c20d7c67347b98b1e1c262a394e08ae31b24ba244bf8e12253c24f449790d2534a217c2712c21101626484be87cf12f45b7432f8d8e247a05fc42f017e4a842178497017e119c19784052d2a157407584672c8e16742dd925f0c26273c099810502621d4c1f083db09724f344c19693262247ac54d8ab927462afa05fc405017e2e04197c0bf085e125c2ae859d0b76119c0749693065e591c9f5925f2d2a58f44c196ad08761d4c9e696832d2e04040989311028a47ac5af969b13f62514507432f885e125ca38842f092e4ca405f8571085e125ca3b859d017e4ca4b49832f07ce2d843c48bb5171e2dc4974834f05d253f22b8c2f916c10f9e4348bb0865f10bc24b9329017e2d8417c80bf092e10bc2ce9693279a2ec45da96a116e10b460a3967e817f0b4421784970b3a5a4c99480bf28ee21a442f854109fe10145c48b8516b22da43ac868505fa4864b9542d1885e125c2ce9693265202fca3b886910be10142c8854117122e145ac8b690eb21a143c487e514fd02fe24b842f28ee217c9b682d10eb202fc18182f9195102fe21784970b3a51dc42f886926da0b4405f95352d261d642a08b972d322d9c5bc86390f121edcb4e89c4817f10bc24b859d28ee217c434936d05a25a4c3ac854109e65a0c1978bbf2d322de45d6878901fe02fa168d36d092e10bca3b886910be15742ce85bb09724e8425f969305a20be45ad832f8b2213ccb41857085a310bc24b859d0aba16ec25c93a1097e1504168832f0d0a1ee4598432f85a210bc24b859d0aba16ec25c93a1097e51dc42f8b9685a310bc24b859d2d2615742dd84b9274212fc9b6947710d2217c2c8854109e604542d796830ae25a643c480ff0f6626e44dd89c511fa24fc8f2921b12460b4416993e507ce2de4b738457065e0efa9d0c42f092e4db4a3b886910be16445df859d2d262d94b4c8b75167603fc4d247b984e618ec3dc52198b3a5a4c2c884f32d0632ac90c8cae897f16441f18639097d4db624b9329085d48f63f396688f734db43dc51edac9a161a77dc63b0155247e3cc838928cd125e21784051706286450e891f0b521f9c77d8baf0a82125c5b182f906be59a45db8b390c764dec4e289232d265a145b94efb923e4a84217491f880a2e0c5dd8595123e2ebc2a0875916720c0c24b8b630f120d4ca8e4497885e5c3424b491f9776165421784970ac210145c1846709ee591c2d180eb2d22260c3a98b39123e2d8c1af80ff134a2dcc3f98522934b1e24181834f2526272c4e889d711fa25fc49182d30a3606e41df491f820e1e64189923d086247b224bca1d143210145c1842f08ce1e745c884970b521f9c59c83030c7e4a845d783e32d4e1d4cb348827176e13bc32f84c923320fe630783f8897f152c77d449797762e442a584051706125c5d793a116e6523ca098b62892f269421740bf827e12fc2d7968504e2246448f80bf12c2269c0ae84972da548763f3885d2d720e6441e519ba43a0efa4ecc7892a35269623396948a0b1dec3b485ec885f1014a6b9751085e1674ba685051606217c4d28b09097e4fac58289d927a22bfa4ecc467082618e41f184e9234e27648cd49a58fce278c4ef96688a0b5d4421797551612217c3f3859d2d064bb4aac85bf15fe14a429d8b05097218e41f1883b0b221aa436b8af704d650f44d189a5127e4794a3094030a095d56ba8859d10ea5362ba6c4052e9a535aba8c42f08e22c32ba3c55909ae16e2b7dc6cb0965472e3cc83932e6d3bee281895b23ca3bec4dd91caad0318ec28d564d8fe65bec1a484658cfa1192238c4712e9a10bcba38b050a821d64b268b03279a2c2425f894515f6523cb408af8ae8f11c4ba6842f2c9a2c0cb3d93cd16122514b448afa928b12fc34284570b2a2514949564dac9a11c2b40c78905f25d42a09c78905f25a02238c42f08e25d1ca848595160a2bfc1f187590c721324a30941288e311c42178b08aea70f84b214471885e5d3cba39509160a2bfc58183e30eb212ec238574f8b3a5ccaba6c42f15f95d1e2339748928b27544a28474adf314bc41d54a3871a528a898c55124bd39c61ee8e70885f05b4217494186a65be2217c42f128244c2a0ac93f243650524a0c59d27961fcc2ac814708ce2e14b41815725da16ec5c48b7f019e010425c85950d0a115c23a894123c62fc45c084f70a4511ce1f08472a26310bca47974f2e8e10bc89884672e925d345bd57518b221a143ac87b314fe26ec49f856aae9b051c2a7859d17024c049cc5747885e523cba3974d2e9f0bfc5ac574d88ce10bcba4948f17022dec2a78b590f125a045c453998b2218e4282939923ca14744dd92e8ae9758041a5574981ea5bce2ce90258aa251a481256a990d22382217c16d085d20a63078605089110beb79859d2d524fac42f882927a2056408d811d242610bc5c056a9ade6167442f87e727d6496c3a9882927a2) (ReplayFast.packedGroup 6 0x39a62a38e68af4f024c0f44d2b9092211c6954d57909a355a95ac10310ce1e3495a57a5812607820aec13f01fe0d940ae57a38fce217446a57a18be2187c21386f30c895e7e2fa89852f3b0fa4bcdc92911a55e663019208af2f015c03e800f017547b63f991eca93719d4a4d53e383c64f8c0f35795829a1fcc955957106914b6e2ab92daaf270504b43c5a32d0d52be3b894aead5b16a43b888230b0a4bfa073c1310272039c29881052d59589e0a39626af230504a5447b38a9e0c143d9578f86f65e3618883ccaf1716140a192d8af13156c2e05787895e12cc20780b68fb3158c3ec578580a6083c0ca57838282059abc0c7e70b36217c411577f8cf6078ab15c5a92c55517e2d6858d28bd274e3c482fd13a55df63cc8842aef723843cc81e90cf620eabb3c86b2ecd5de60818168aeef1fcc41d5775884a0fa2bb9c323059d5dc633e81e4aedf1fb4bae54a7a94e0ad2bb6c0e92e155dae06793e4a9bb051c04d94dc8ca733f44268cf8816702ccb9c4251a3ba57bc127825105dd1936329864d25615da600d8021016d5ade2c7884d0f0927263b9855513915a3e42f968ead23051cb5b565f909e597a3dac54b0f69271e2af89c6a6a70e049a947958a7a5a4214cc79505311de62a38778ace714fcb3956978ac25a5a6c3c67d1b0d56361ee958ca95b157ca5654058b5250124d8c86f1361527618f949ca78f218c9e3547f8f3251fab2fc5952cbd11de3c6886708ed5d9e1c093530d9209dc04187f10e761a5c9845427a84e2102a00c52728015d965c38859177957feb1181470fda57fc2d3852f0f261e5c2c391c708ba209c3bd9308a58703ac961576388121122bb0c38d28cd5d7e3649618885f1314217575da41a0d22badc77125755d666bb884d1ae55d5e5de884d17815d568ee823d2bdd5ce622d9738995f32340518caea6a721ac9a95751803a008c1ee80b709615d363048738acf30c7c1e55241870a59e4920456b899615aab95c7e70b522174b3488250042004ca74534d808a4d32b69c6512da5344e1b38d12adcf1fcc0a38349241a3b2c2979466ada7192c2f654a989f252a2b5cc58f101552ce36394b2a94f529c15856ada3d6161ab50d6a116f51c0631c8700ad4f460485a81ef21fd49d62608b7e8e4f1c9c93a56a1899a2e12b4ec19b2db931660c18c58ad372e249508b80ad33116c259492d916624b2b48c58b0a055a0e27e84fb05351e163f286870f0952ce22d94b2aad355a48a154b588b652d2b3fc0a3175949e692588269163121c93c40ad815a22c2b3cc19d04b55996494898aac9b044417740cd81c60332b08c6d72bdf116c268946491830e349894227844e23b446054c98bda47cc96f53238f320df442052b788b6135495b506d8efa03d499188209dff3bfc80981b120d952f61c996cf05dd4b66298810525b150cea1985b4936726cc94554b986264b8aa1ac52928694e164a5938508554dee31d937a81c304040708132a8a31f9c42e9256a897599441e44bf84ca12fa946c18302fa0ac415980cf25194d3661f934d0c1e30faa1ec1472bfd4e66906809703c94d3e01785fd03113bd677a96db2392207a0a8c34302a252f4173534986be5142909c91711b52ff69ff91c7104d2fee5fe8bfaa21344344179108a413231c0c45047830605fc1784d4d836e56c2694c2730c7634a26a1c18303020d0a214c42924124ba269fc577107910ae20184bb085532ae1c691d893bb01840d449d381fe0da49a449a58c1e183495244bf8806028c35784be8f0f130c20180a30f0d24ce2a782ff0f1224ca287c8fb055a143a488ccab06ce3232447c5d90d3d1f863f084cd098235323f0cd3f098a350a19bc13f0fca0d9c0ec83510d0e0cdc488880a8f5f179434f478786ce1abca5c478586a2202a335c76b27fd1736397888288e313249cc440580ae00a21f0c54129910cd63ac8404851b0f8419a855d051a05c42ce9403017e16ec25c969908e24d14a1e85cd0cd603fc3c2835305f20efc48e897f0f121e1c59d92e916611e1e3c396e305f20efc694891d0eb225fc1f28b8e8f0f2ec45ba85930eb226923c2c55d287a504a335cb6516b62d841a982710d0e18e43ac89d3100d17362ae859d0b76120cb234471941a2d745b68a0b07e62e6c2a085930eb25b14174929287e7591cb4a83f3111d0f962a5944a866b0f84146817102b203a405f8b63173a0be41af946116e60d3c59c826d077e24744bf83e52d62150419a43e5a60a23ec3a98b910a964e4a1f0c28d2bde05b41cd815908e22be45809611092e0be41af93451612484c31c827106a634a219ac7592d890a36146932902e20a3499a839b0f3a0564b5885930eb24d3c5b9813f06b60d3c3f292931396242c3f0833703b22d3a146d5ef057605b41cd815908e227844ee8b01291e4d1424b8afb24262c2409f835b069e1f942a586392c220f8458284f30b264a4c4e589d513a2242c4b3895d12fe0cdc19a866b0a0e140c3d780c307ca1e1c3c285cd05190f86353964309720f84823868713a2201ab08c7530eb259dc58255ef82da59b2a9ac21d03b554765da8b9707c62e8aa8dcb5504d62efaa70c0ed02614d1e021808d2bde07923f0c393267a4d1c3f082850669535e3ac9292a8c3169cb49533d8f320e4c99e545186c2337aa1ec59909c216eaa09c26d04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc5cd8ba50a5612e4201845727350b3691c8bb327022ed442593cd171e152c9908b610f120be44a5897f0f6e21a424b92250a5214aca0591bb16e20d541a782cca70305042ce815d270221d493ec5250a5214acbdf91fc9233019c0d348dd93521fbcb0c42cd90d24e5ca3b859d0b7a5ccca2b915f0a565edc1cb979723f90a165b0828517660be41ab834f059a2e6cb2f89d712460efc1398b36859b2d841428bb305f20d5cb42891d12fe2d841428bb30f120be40ea92e9268a2e3a142d23903ab07545d7858f10a22d841ab834f2d6205cc582810327ae03a409a91cf0a4e14ec2b08bb3171e0be43c48397169a0a141df891d124225fc4bd927d0b6a42e45d884c7174a4adc5cd428584ce2cda0eacbaf0fca0d3c1798b6102e62c141908bb30f1222643a98b372d6221441ab93d703aa0efc13383971699075608180e927ae0d5c48c891d11fa25fc46e83e5171e0e5c2b08b4d0266099c0c7806b059a07541428185056d4ad62b18a17142a4ad4a4e8b60a56b4ad458f8f0316e241cc9b28bb52ede2ec4a3697a3a3de2ebabb7ca17142a5112a36c58f06ca04fc3a98323109a0d44a3682852cd303a43ad82b0a8db1f94a368808abff2194a3b53dd8aba4f72944c103239f03a4878c32125110d863f6814706c11db6082807723d10d86925962a844f460c80381e983e642da0aeca17142a089c5d9876d2bfe2d341b08b7103b207a4ab0815d1702098c1138bb310b62ec413f908d10b23a6c5d74361844e2ecc42d975a844f05745c095ff169a07a41138b6106c243c4a478b4d1702098c5b8956103b2473cb3484972d6159a65a68b8104c62ec413f88552119473e42e883304fe4202878cb4d17020d8413187e70b520504bd188d5072a043c13f884502d65ffcab8976f21e242021b0ca1506b20d845b891cf163d089e0ae81e92bfe089a878c1d916e1089e5a68b8104c60be41ae87e70b52285c50a9669176209fc42a8227028e5ffcbb7920d10660d2c92d82a121e15ffe70988331c3d089e5a6826316e255840ec834d20fd0576aff8b4d03d21aa43f38a17142a2184be494ab29264cdc2b694511a362c7c5b88b6106aa2ec40ec82650ed21b345d280a3044e0572affd5ff17d22e02affd5ff163e0e5c9eb8b052d1e05cc5d755ff82e22ebc42f9265a8ee05b458241e9942e28549328b812bfe217cb588a15142e49945c081e92bfe217cbff8baeb00305cc58257ff82e60e5c9eb8b04abff1f9c50a8a1724ca07a45c091b9107e14a41cb92ed2d6149963f385a910c25ffc349882483d307a43f38b812bfe499442f9801281e5ac2c00c7e70b5207a45c095ff24ca217cc008843175e0e64c01c14102e64bfc58258018a5e161c0a096b0a4cb1f9c2d491b9107e14bc3cc9265073107a63f38a17142a1174bff966903d15ffe3f388611a365ff698491b883d32e04aff81e916e157fe3f395ff10764aac42f96b083d3116c5d28b4d17621abc22f845d064e07a45d88b81169a09ac13f81d921115fee05f8b1eaff313548e886bd0d865fde34b85ecafeb1dd430287d6a8bf12f4aaa945f12e525ae1ea896aafe707941b981e68c371bc430d54998f1a2102954d4990a2e4aa4246855328415fc6120862b11bd57f627c84fb0af615f4afe47618bfe1d82bf7cb05166e01b45c757ed8c120ffa484c46d083e0fa23b0c501080224243b044cf8dc2125426744338e6210cc32f57eb8a560b7c032c5cb0352019429c57e98e4a114a012c23904760092bf3cab715d2212c57257e5887e5f42bf1d7e32fca34244258cf6afcb21444248cfaafc73444685885719f90cc61988188969712545a554cb87820a023dcc8490f713e3e42b8e68851b212c1464835802e003c03f4025afc21f0c313802508a61c9412b838d24890b7600b800f00f5009616e97e10f86009412b808d07020c940948f8f088a20d42e8838d03cd3e3e01c82dd0f86189c32e85d30c16181c1c682b700fe006414d48358f86189c32c88310e750b662d98b82804b0b743e1852f07820b64192812900491d363a68033006e3e3a3a6cf73006a3fea012c0390c4e5794aee82830e5e1d341c688352fc6009403f865d0032181c79240258e9a1944012829b056e5f94b6997b5299648643c057e5af66486492b8780afc714bc33f857508ba148a3a6c7470e9a0adabf0c2e12b8557e6b90805727ae02e216cc7c30072023482188bf0b4e04ec11682d903ce4884b6584452bf10b662d3814705b25f7e094815685b31f0c0408445087e12442c0834705b20c941e3883eafbb04bc2238080afb71f4c220865eafb31804019818891cb029445688e4afaf17dc0c457d5835e0622be9c58502d55f46304865caf9f1584738802900ee112abe6c88129b15f2e1bf94fa929b59cc4a6849aa5a714d429392d2af930e0c2b657c781d204ccbe2c0572a615f0e0a092fea8d704d4a358130aa9303acaa448938e4a197a3afc0c30a021d0c06c88930ebd5f0606c892d07d95efe3f3867510755ef65be8b1b02e22e72bddc0c301a95ee6bd8942da85a13bab37d66f15f95ede775842522d55ed60118015013d5ece0108013013d5ec62af855b09dd5ebe01b89290d120fa2230c461096d5eb65a8827316895eae00c801f017546ce37486f5236534ae6958d2eaf535ea4429884919b55ea666c884d19b9) (q (ReplayFast.packedGroup 6 0x308c666476b8aba4bb4a3b8869013a1a8c7a680431e8a07f479143f781d21574a3b964728461dac4198bb3139e04cc66683f707e5273e2ce855d2452591c4e793dc8ed7167496d876b0aba508c914964701d24f7472689cf8906273a726c55d28b604cc4218e3300264a62719c101020a3334b6b817f04a5104621a805d082133362ce8b8e976b16149414bb382fe060412b4ba58b3a5a4c994947710da15742ce8ba51e8e5de47a2839f176203a47a38dc702ae022c8a88f2f042a087c79a83451e9d2ec66748c4506ca33825d7c333042a0b1c66f4ba5973647f41cc4b9b820e040c1cc4b8f82024b62252c15f09492e060a3833d24192dc632d86590f2249c25b0cb61237e45b436e916e96c345c48bc86f322fd14265b085190a1241fa5b0cfd3200207bc7df4b4d820e0c7499392f70a525c2259bd143200e06bc8324b1f8e322372582d1cf02020a6a560c011053529fe1ba837b0535285e50b87ad0f4e45ea50bd1890f5245f250ac1c703763eaa4e9d05b035e3ff24e0c7e7199923fe29b91ce91db1a54a664703aee6181c83944ad895a02f22b2c12900765c82114c2110d650896081966083ab1f9c2d4814125da217c29285290a5620ec33a91fc82bb05740ea8b8106ee05740ea8b81127615945d983cd079e0c4412f8b3716c21c0c5a6818f13822c7c4e9836911fe23b462d95270ada14a43548bb50452089405181d7174a551c72685651766211c4248bb12e662eba4e0c93b02ba0754a888b808e0715945d981d5170224ec0ae83cd166e0f3c13b8bb10c760c445b0825f142a2c1438192b917691c0e49d8565176605740ea8b81108e1a1c9bc89c1134e1c0c3549526942b07545c0815d06ee07545c0893b256925962cc8a7e927705740ea8b812dea259449d8bae92cb05740ea8b81160a05bc58f880d86ea203249dc1d510da2e02406d783258e5e52380cdbd079115960ea8b811e06057225fc881272d0b4e10382d287cb14a42de415d87ca2ebc0ea8b810aca2ed497883e5175e15945da859b097e21142df815d0e022e6a0aec56502ba2ed2380c3e5175e15642948a15142e07545c08565176a166c25f884508ce1c045d287e72f0246e4b2d87690ef624ea380c46703aa2e0424984e90ad31f9c393965a8acb12fc42283e5175e2dc40ea8b810fca0d442b28bb3108e2ec4a838b1f0b5e04fc2ce9225279a534ca6c85bf0a522e3c5cd8ba509721a2c2ca84570ad2252490d8965101a38dc3d287231c6515a622b840303aa2e049d0849b0d52028c4208381169915960ea8b8107ca5e8a25fc3e5175e07545c084bf23de2eca25fc3e5097e2ed40ae8b9b2ff60754be48b80897f159458f8ac117360f945d79345171e07545c08947176218e4343859916e221b42df85bd0972134c2948ba5080612fc5a6838110821aa438093e9134615a49a0d21b0f092b061f280be928f2204a69456583aa2e041f29507175d0f965b881d51702285c50a856517620f942b69341176a2114433858f1766151c4a38b1f0f0a27544bd955317362274a94494783aa2e040b78b05063a0f942b68bb516e25db45b08365166e0d444a3913687cb07545c08383163e0e045a683550aca2ec456083e52e252b060ea8b81109a214c5da8ac117654d060ea8b81142e285493e8b1f2e264ad618e83cc8acb07545c08a17142a21ac2b28b0502de2c7c93ec3830282540c0ab889d81e259c22b2c56503aa2e04435831d079a0d541c083e5169915960ea8b81142e28542b292b5113915960ea8b81142e28542b2831f113b2ecc424923d1769159650b8a15247a2ed44248565135a2eca2b2cb0503aa2e04294856529422ecc4248bb52f9249f22b2cb050b6207545c08a17142a15949e3838324f915162a284c7113a4be67689554a4fb05bc58f506b90ce21049b1883d0fba1b4c30392b0921b0de413b83d087cb07545c083e5184a2c7a1f2cb71027e4be45d981d517024bdc01c80e9063a41ac5da8205142e28541a881d9290a0a145cd890d288e026c4bf876d03c22e3c59b90a907ca49f297cc1d517024bdc01c80e9063a41ac5da8b71142e28542b191cf1e02016458f9447027e52145cd527d86fa2d82835d06b03aa0c745c0506b83aa2e0443081d5170259ac5d7815d173616a48358bb3142e28541e987e7266e524cb2d8b610ea61e249328bb11d3a251c59b5265a75a1c4c8dc506b83aa4ad45c04e4d9c9a4544835494783aa2e0417e82fb17664ad458242858fca0d4497c41d5850a2ebc0ea98032d6115be46a8585263d07562b78b1f176a0a145d78141263e07545b88dbf300115beb5782858ade21141429265163d15be1428b1f0b6215bc5da8e9b1766057405f8b9a8adf1fe422a449d8b3a480222acbb5050a2c7c91c828d17650b369f885ec850b48e45d9932116c21e2417c82cd176221541428b8f25d2251c22a4285a4720b342ce9321268a156414292ed17690a165d98bb110aa05041428b7125de0e3c3f985310a6e5e0c33a884288ab48e45d982cd176221540a0859d264215bc0ae8bb5050a2dc4977838f0fe614ac29885372f06210c9a085870b7602843548ba508aa12e424e456fa4722ecc9908b61059a2ec417c87890a9618e40a0859d173613242b78bb525da217c93e456f90aa1a14138856e859b0b349e68b8f0b3a21a424b9733244a) (ReplayFast.packedGroup 6 0x4de630e86451312222410c8984a6c7187c0df935f8c8a561445e4a51809e00c42fd841f14a224223afc5010bf6030c3af868b2f814d264b786b2a63b4ea416752ed80b652c40d4807f020e4c72972c1bf25c94b1e01c80892d7e08f496395ef013d4b9630f8425006217ecbcf89850d12562a200c03508014b6e24480350a0224b295cc71925714b6602c812700f54b1e11c95f8a573009412e52718366187c029958ea4574dcc21f9305010146fe21d8ab300f9445e06195e6a21f01141fe922b187d00263928008a2175e644c551098c3e3872882c5e10d4924b649680dc8fd71a8c35085a90fd646da881c501006a036e061874301b5439e9118514a1cb00e403e4f879f0e59ca871d31f0b0a503a870c855017d41b61498538a0d70c5c3cc82eea0771e3443188dd0fa9253622b894ca04b1fa49ff4fd58b521df407a851720da12344104f8792aa4d649d04f858f1a50227a8d50b284d3d3e43c85be9e9b21fc9e74f4b8a961d64a6d4f498ae614e27a3c3810646158c83545f98b52051c2fc962a90b71dc43f3885b24b53d0e2af93a69e6b41fc1e290b69e5f4f5409c4f238abe114269fc78d1a7e48c278dc18302fe0b9a75fc5f52ee93aee0a687f3071e0d222e4c5c9032d398e29385350a5a53c421b865a9c9b42bc82e82171eb938ce7198faf037e3bfa719c18503963bfa70ec1952b0a190a70bc5330a4e0c843ee4e158c0a1a726e3c8dd0e6933368c390b70432419264cc397016a210c2c08585096e14d40b54c6d90d65cf2628c7f905193106bac884910a635d25d2d2210ce649dc0f34add8036008405d4a918b221a141f08759282a26ea070c0e128ee21b44348282949f2d9c1468b1281c351dc434886d0bb60382488cbbd16460a345df46d196fa02fc5c345dba8262cbc208c26f17090fde1cb93d6833f2c5c05f8b7c812b025405d40e1882203a42ae813328ee1b4441680e102fa010cb1c8ccc81c3104407496cd0b3a51dc368882d236e4ca443696930aba04cc08183991066041487580e110d24bb4aff93dd033e09140ab83f70b0612dc2ed891109d20274af849118aba04cc082951f2c6e0114b6b45dba76e0adc26bc1e70bc20a6a0cfc41101d25b342ce94770da220b48db932910da5a4c2ae813302060e64419810501c221a4aff93dd033e176c32f95c709ae24420cfc09d09a6067c488c0b904ad176e9ee93290822157407080e902660414a3b86d110da1674b49810307325b3441691b710d2211497695ff0bb613a405c951f2c6e011471945db8b3a16c426b90250d46176c4888add0cc1176e59e88b50352176c14d88b50352173c2ed89cf8f020ada4a2cc6d128a31441ac8c40928b0d5c1ae8c4292233f6488981f321090d6e1ad835f19311b46208855d01d204cc08190eb28b60384994859d2d2651dc436886925da57fc9ee81570b0a051442189cf28d20114021809d0d46244422784e90dae0d14ac085091f4e1b443308353128924469db8625056e5c7c32c46d1889e13a436b86d1034a22d44888c32939f1044074859d02ae16140a2855d02660414994947710da21a4aff9691139e293c3a982b702fa58e49ea4a4fa65215740748133020a16740ab9691026204545278a911b8e0e7c7c28ebf22164414061802d055603545d28fd49b8f3e0c87c90ff1d7a030c155802d01aa3f4c5d2c8b303962a6e46597d6952343841cf90e2949f4ca42ae80e9026604142ce81572d22051409880e12d26293c6e382ab15362a447e790e51d76438c0e5836519352a4654890f31d7e44147ea832d0396420453696d6952316740ab8a4f06ca0ccc1948a912dae41fa54dca9b1749371e07482b721fe442c873817d06522e9654e93d494a324c4453807088232e94067859d02ae05142088079268a027a527c14114a2293c8f54d6b9ad60f8c6b04d9d820a273262acb6f167a367431e8d7e95bb02fc5b74411974a033c9ee95ff28ee21a49fd855d25da167401c96bf00fe51ac208801b003a041402e805b23fa5a4c9948add2c8e31546e3974126220aac2bf8539106220bc984825b0c1a078c70a86611f4d38560ad95809b8f387488b85390cc220c40ad910a98ab4bb462a4c6d86b64d2262ac86d10d23154636866102b6371c70a8dd18a0205726e3c845106220bc12d9109220640ec110850119e931b670b910f0a7214044188c6d02b6441262ac8691b8e198470b910f0a7214044188c5518c60d5c8824dc782b611542808e151062440a5d2d3dd01d22e9401c80570b3a01fc26b8157176b02440a080b8974b167401c80e9174a027c0a28156974b4f742ae94772bfe1674434841100724fec0748f871ba21374a35807f024e0174a8b85390cc220c40ad8f8495bb120c21d8ab3ad2a0fea447c1a9024e238a3b5c5cf111d18beba093f288231dac01c876b01d22ed49948ba51b8e4f74a3b855d156618bc36986d7105e104429c462f8aba51dc9ee862f106214e421a92e48c5f210c12d862f2b812ace5d280e9176a0fdc78d93290b3a5a4ca3b886d0aba4bb4aff81150206040471985d50bce0f6c14d87811e923d0c7a885ff0a0200d43af8add14ae0a34559476b974a03a45da83f71e3651dc434855d25da57fc73181330ed6273c7a58e330baa179c1ed96370f023d247a885012bf538cea3b8e33199a20cc5d949cfa6be))) (q (ReplayFast.packedGroup 6 0x29843c088470eb24c5c5298e732c9d28c652f83d101f211542ce887927a239cc2ce887927a2294c31c85bf2cd628c4b228a5707b6292403694a1299a295222ac45513d12a562c794e30f09115622a80f9256614dc1c18a951082553cbac83ce952b0f442ea85dd0cb203e4b0e8abd07064acc54a8327004e179c943829b07360f6c00a801d108a01eca8f84ed301a485c563918f22660ca48b64ac796de3becac64abd8bc6175434f4a9581f214ac9594a918b524c4222ad63101f3281407c893b1736291454a8a2310aa28742ac859d157a4d144f485bb13f2283425c878905f25874b228a2f1522115255ed38513d12a5651190e1143a4d145064a7d898a288a520ca4129ad29165028a4514e1154e2a9954a94e305cc4f14a45940a008c00e94493021290e1ed801507ba00742ac84e3302d290617483e094731584b12493b87a228a23bcc63b14e103e63bc961d140a604407c8a1c8ef303e41e88b9b1ce6281450985e30bce17ac2ee85d5110624ec51c81130ef22b3c5788a7d069e45f23bcc5e70bd6175407c85e30bba284c1e88a051736220c49d8a3902261e047398779157a2ba4b208ad88ef3179c2f585d501f2178c2ee8a1307a228145cd8883127628e408987811ce60f6c3bc8ad315be18e48d091b10a023e840748a448ef3284c1e88a05173603e4441893b147213143bc85e70bd617542f185dd022639cc1a7858f0b6a25d490d92930eb255b45634a3995962bac5718aef15b6130442b96170eb260144ba493b87a2284c1ed893b15962bac5718aef0982215c2c7908f12ea486c94987530a2a05cc520493b8b4624ec2f385eb0baa178c2ee811307a239cc509963d147a28e452184c109da469a49dc5e70bd617542f185dd02260f44739893b02e62af249dc34d22f924ce07e893281f32e6c50283d101c203e45678acb1472215449d961d02da294a49dc0e114722b3c2a7964515a62b1c0b6875919ce294c4e8932112fe5b1454a40f997362814509840301c216741e885ad004600747c393852f22591496580bb072e46ec29580f9244a278c4228a29144624ec4fc86392ee94b2e8fe97830a5620b49124f8781c24b2a5cdca05173603847c392cba596278a7c3c8690046007491285290a564a747c34a4582e62912c0dd52d02b92e6e50e981b0046007405d8a05064e05ccc08978313c605045cd8162b037281450e817330220fdc4f15819a16e44040f79182aa5b03d4a96581780f6112ac07c023003a51260819448a847154ca115649ac260abcb244787827e1e1a9c7c80924364e3a9d0c39511aa043cbe952cd88ee603a8f3c53d23cd0f469d0831f2742219c91c92cd13c6008c00e981713d20e0ca4c83d12f065d6405d581782de2872c0ac381079558c60819630a59b4e8496680e906460c9c01385e705760a6c158980b8eb60ad2b18c023003a58c29d0d3a114095c5e4339498a59b58b44fc490d90fa0c8c2b18791250a2434b8b92cca743602c9d089e2952f115c54b53a181c24e8450e581385ea09cc1df53a1a74260460b889e8a743602c4f1926f820649ba9c2c10f00460074b3a8f87817647f22a1c3e30a863e1c9d0811927094b2e0b689e890f7156c43d92cab01f13b4002580d87b60f7c2d38490b0131e34c04580ba47205cc50e580990c64a72a54c7f30b3a051ca545807900611bac02d21b19cd600e2ab8510b0030534a5445158aae1452b18d3d723fa0dfc05d500f90ce58c235bc6732af51ad62bc900e8b8f1ad42e386b6afff08d446f57fb8eba4a9a2f9c5f3084a1002be0c55b10ca1f52559c48315655efe2ce97ccaf4714ac912537585561f52605c089181654c2215c40307c6115c215937509354cce0779332903b0aac40e888683174d9c0c55695863a5a52bccd10103724192bcbce7d036e3eaabcac31f07a55e36bc68f89023a39babc6c11b02323b3277ac7e71de95e1e1bc978caef3161c23c8522a04b1da4812577589e624ca780c557260a03ac2d1814126223c0228ac0ef0a29518e18b9462aedf15744409224a9171674650415186ee247ca45829106220542b46c1032d1927662a0875913b15d6611e823b2f054c5e2ac9316ae9716649ad51318036008405c8bb2821714fc1f184bb0806042a024c9bd226259243048049183a10e4270865aae6708bcbd2571f888a13bab8bc107054e0bb2486c10702722434adb57138f1e19243ee4ebf80623afab84c6bb0cfd5b361be946f0d8251fab58c37d07993b5e3c6855f0c9a1f72732ced71d4e087473256af942a3a5ab4ac0e918b15a163c688dd059d3d1e3c68f46a8331b241cb929d283220fab38d0391e8a085c83f5661ab7e45442be9440acb70934adf56398e1a50aab1bc2db2b7d57feade81a3021a47f2afdc37f25ad57c61c19353253a50662c29418abcf0694adf87972371563e0b481670a6e1614a80558b8282542eb8b94db8082055aa66c59d090e230aa50c3e301023bdaa4ec4b924b91c9e39385bea90b051cba5546d8c0a1c3434f48d9915a23627f4c5f5083a1b9c1f496650c81057e3368fe88123057c04897870179509e67c8d0710ae214468694431a1d505664b8c8d10a23242a09c48318394fa63f38586a78f1824a1048e5810e087424a88e503b54e6e30f81bd00a6085c70e5397846e56ba9c0c53905c24dc29afc61f26bd) (q (ReplayFast.packedGroup 6 0x14c40b185730a4a08ec41985bd06121c641bb82808613383c179852f0a4a381c3ee87ad24e6537a08fc1af2b45045e6ff81970516380c01b88cb120e06bc1d7855306160c246e78115023a047c08b804107d636e2278c60727cd0fae2bf85310ae614941f58e072e4202040b184450b7655f21f5c8cd125e231444482f31b6a13c49ec87a3009a0154029807d112a371420991e5080a0fa494683ea8aa70ebc2a9428b919e25c446688a5035e13dc02285c31c0a0a2c70393732fda36e4209802f00a2047403a45c3808a13dca0984831c0e50c41fd861f1c1a104c3d48646851713dc4da8e09008a187c37986450c86104c3d494531c19065e27b819709ee0a22000c4f700020a2630185fd1c0626d470440018002234c46384f7032f5f5401b8e03136a001e96a8dfe8003380416081af09ee001c45d88c500024f640cb8e070b865f5401b802f1c064dcc6dc4001835e13dc00080512faa5f5c6dc86031c0e4dcc70140079bfe3804160852f05e614c40c682ef035e15fc2be84fb09fa0d2414d8dfb06520a2414580070b91101601c84f909fa02242025317a5aa37b40fa8ddaa5ab07f40f88e08a59714942c352bd836249924a8c46d12a1499631095a724261aca618c30305f230c2048c4af012212a2920c4f72e69479e00e8023016d46ce29f931aa36314cc41c84aea34f0f8c6d544a98a5a12a42c351a1ae2a0e62899c7990731446e19e963292a3242420f892b12a2133a88ad133222a1bc488d51338dbe1b948895125829a5222881d67f16a942663669442a1131c943514761806a1d82835c5372fd523063f988c0a07b21749324bb1928a2ec27d0c32125a92d2e1098b4a9f0f2b4cbb34f6b80625e7a77dc6032f5d2abe42a8aae9543164c55045ff8bfe440a085c591021539ce3f897089b4321acaf84d3f8706563a694c10720d510461368410921317ec48447038f1a1c0a64cc6fb23652ff699596ea976716348f343ed8c060fb25cdc78d2f812dbe126963695e319b4a364a8f90ca34fa200c5ff080111961ef8a8e8133026423249c981325dc22cfc59f13912b4e81e80f8959f4e4407c4acb8482237c2ec957a958b2ecc9204ab78b4a2ff20d0cf1b03412abe1818d2888e315042384aa583fa586a550c54125792a7643e94ac953352349914a978f3252f2547d75101f129f607a8da087db00dc1f64a5f8f1e18ac167419d833a0bba14cc7f5053129162d385a3187d28f602d93968abb15742b18882946b01144da848d2a7a51d2290c24f0a41284e7f881bf1f51283610c821f213127e689282c7228927b625e8ba893c7555c583414baf4a07840a58166928314c42c349038ac201e4099480d901a41dc1098f32901b08441078f6a8ef30924acd471592060c222a9c11b0611147663f8c850eb2320a24fc5d3276911d636b8c9887a30e5ca7d428d8fce217441f422587a22ba207cc28d01f2147480d8553158a552428e839b093e08945098a2f143a28340ae88490b1e151c5658457232e4f6c4ba80cf127e53dc23a86852e3a02aa2a9d46115890a365628a45051a52a455b428d948a127c07c82250a3a0a34574451da9522b1224fd6231589126e29491b881f3089438a80f9093e28d42a7849b154a27a40a0859d2f22147454e83050fce4c7c5579645151e212c55087892602535228ec9e901f2126c24f95071549127e4f4880d2952126c4f4962315d2089438a8a3d0f3a2adcbf38305093e2a643c4851d15b21d641f089bb243628244a08ad68a3b168c3f99800893f3c144f4449b93d2127cb1880f9093627fa288c78901fa2582283d2a5055e144224dc3752a423c1424d8023003a02ec00a807d0b6208943ce8a130bba17542838277046a19744f6877909da29f44438efe8a0f005400e807d0f3a17742ea81a90cba27b444388b48937126c3a983db0aa62b1424d822502ba1d6452f449ba846278c0ae8ac506ea0894a909287159e284c2c585470936141c8f289bb238227e224dc58b0142033c08d95291596585c38489730a3a1e249ac8a9709352b2e25e8a0c958b03e44ff449f93d203e424f8a9d15961c56c0789e8893f053456785b1044a1e741ed83dd071e1fccc0085892c3a4bbc0b3852b0a6e0284a0592ab11061aa438d8715089228241128547093e2b14a194ac395a64aaa24fca13158a543424f840315852b3e11280f9108a215c5678a9d15bf502c569c53725dd2b3e112884901f22b3cbe48aae959f2114a884225844a287491c8a28959705cc51a4225844a28a2563c78d10c65dda55ec55f089129e62af844e94bf588c517422581f227fc7818a0501f227fcc088023003a08945388f03140929561c0971694871e344074a098fe60f7c27c8147290124ee2808f94844b0894b4680ba81f303e449d43d18eb22b62090c383272903e607c8a1314aa297c09083d1110216742df84b92c8a290c4a3815d141228bc7a58a0c94c30e04b9b4a5f94be0f461e88a55203504861e8812101f1297e1e8963b01f11de63bc863914f11de63bc8aca94af2b6c3ac8aee94ab03e419380270baa5db407492f72bc60c74b524a538b52005427c94510fce148a1e8c9e907a203e4011801d2a7209dc05d8a4987065e0a518d0b3211207dc7e44455a15a420c0fb8fc287a303e422a950707a203e422a96450bce175452f8a571462) (ReplayFast.packedGroup 6 0xc740404e098b0220dc25b4751852e1d42703c5771075381619183d29c07040c0994d1389a631762cc85be97a709cc5de4bb197d252ac0f14945928a2ec45e9836306d231725e9cd1318a50bd65ea8bd305e9380685290a70f4a427a17ac30105ea2fda6ffc52f293519d633a816a9bfb157c3c68863277937ee13383be8723043c1c8944e9bf30504149941d24f537c62828ddba716496a6eac10321e1329eb378ca702e605b45904ca7970605bc58b4c9b871e449205dc09301752f5664d8bd517a62f7a64dcca719360bfc65b4ca785ee2f4c6534dcf90861c7441e4dc580de2344ad84db98b9e577a3b1c7630ea133e667c8cf71a0e21546844db5909e342a382c9a70e09058602f81609a233abc92d4cfb8c16196267cccfb19f2215c6864cfb90a6216467d4cfd9a2221544238cfc9a2333ec4278d109aef157c22546538ca6214442c8d0e9ac303e4a9786d8998321346604d4d8fde1fc494c95369a6f0d8c6264d1d9dd23bac3fe8ee499a3457c668912e99d305fc0c0825499c31fbc3f8928b2a6d334619990b69983132c97c94fc995f187c2fb8e1c920f241c74b47738aaa1dca61ec3dd01f2479c36384b68ee730f43b987d498d73b444024c45934a30f439b4be78032004409a8be7026130f63048607254930e6008807e985f17c433286432bc21ac2558c0530c3e083c70e4907920e4172492c92520c92a1610b821d20c1241e0e58faa918b0914bd24895862604da40fc2412f49064e10881928f471e8c72b47cf9baa39642808e4e8f4739643d48e2a8d5b378c0e28e348d5706e42e446478cda183440b869e8c030b6c12595bc832718840c945cdacca191208bc5310a4a04e2000c0011bb61d6c2e68e0d0c0200046ed80471c1a36e4296852f0a4a488c15488871c0637f43058e070fb6113c3d481d3022d18060008ddb0c0248ec70346019b9e00046ed92231c0614042e685310a4a04cc29685250b9a18d42278db91c06109427b8119181117362e68dfd0002376c2bf857d0a5e15cc2928601055e3834af195e50b9e18441518e070fb637fc4138e091bf60d2c3d4880319ba356c0de834d065237c46bb8e0100b656dc1bc81a88c03373c2e68dfd0002376c27b852f0a4a578caf292230c2a381c7018e0d0fb614043d48cd1037a37c4b6494b08b9b00046ed82ab1c1a0aa46e795e32446184414e8e031c1237fc6fd88030bfd172630f97848aa717dc0d9861f0c8913e62bf943889031814391865a861708446a643098c4a0c22000c55306160004141428991a6001e46397d6800300042e4830b0ae6149439985ba800300042e4855309f21d4c185857d0ae6209c39482828003001c0008dfd0616154c2e485cd1c0e0a2439488830d461e7435584670902380c0008dfd0616154c2e486ad09f218043e7892f119a263cbec86471b9e104c21287a31b711f3e2448ebf07d2373c6dc84130f4704a404044818b920c2c39486ab0d460a242a986ad09f2180430784810d3e38143368e0b0dce54aa356c61f0c3a37c4705871d27d51aae2a9830b0afa14bc0d9827b2d9e37c22e6c7cf0b9917262a984f90ea60c2c2be852f0ae620ec41e823b0b92207c389827a8b9315f4297883d10760c2c11d855304f600046fe830b09f215f4297883d1076383c3a985250e261c647048e070faa2dbc3fe87a519ba06cc6f845c3884a3daa2a9c30b000237f42be852f07820f1c41e44f99c1a00046fe857f0ae64c42187c5730a4a1ca4a5d430b9bf207dc6ff40019bfe0004185430989f613e43029490851700e402d95cc851313dc01b89b51c0500060008df102fe13ec27c828b1c1618b451e8db9005e071c144839b000e19b42f685ef0c0a18340c48e071c1a232c3d48907023a0c3a144cdff075e00046f8828b1c1628f46dc862d02fe0bcc27d84f90a5a14bc29282890cda17b4302860d0c1e381c70687db1c06113c3d484251ac10a2614480011be20a2c7058a3d1b72071c184871d05010c267048dff0afa15cc7078825100232e215fc7130cda1b62145c2890af614b4354828b02b2154c15f8309240e12bc05e4309857e0a2c35482891bfe00046f8857b0a5a371425b85c31c0e18acadb8db9038e0c222e1c52d0af61aa425b8dc5057e0a2c1448dff03920c261d78cae857f154c354857d0a5e0c22145c6a90afa14bc41d852d0af61aa414584af051215f42978309240d0a2e2e18db9038e154c3548289000237c42be852f10860f141458e070e5e57a4a078c2f18721abc61e428b8b8636e40e3802f051237fc0ba85f70c3a0a2cbeb88c5075e0afa2e1c5530d520a246ff80011be215f429795b72b6a18ac70381c91086503c1e283af1865154e35483eb8afa5be2184c3c510850afe30e86a90afa13ec27e852f10860c246798a85188a1aac4b683951d76338414d82bf19d10c26354852f0afa210c27d84fd0d5a1abc5588c6b12da0e5475d8d1d053634dc15fc2871bf50a2e2fb84f71b7200bcbeb88cf12e2190c32287a90826109470694551c050a260008df10afa14bcb6741978f522cf208fc04f00e5045e2128cc0800313dc1448197119a22941458e03006e045c15f8dfb030600042028db900a2047a000c1af032e0a2c70180371b8a0cc47058001022e0afc6fd84fb057613f414d8dff1196241c1d78309061707dc6fc43098afe)))) (q (q (ReplayFast.packedGroup 6 0x48e45854d6b994e55646b593d328ae5a326b5cb7d2ab216749e99457246245ac05f8d6aad93485c2749174ad1b319c8b54e2ba2fa020433090531c5559fe62a917c9b5355649e9945722d659fc5cf8da907c61a2c6c8567f8d0e54726cdd143200e2cdc0e38a3d1dd534f6b3f8daf0d12366a634c5d30bc21a7a633cc6718d1314e61982fd18a534ee69c8d3b0eb234f2b42d1d3104e539428c543988ba4884bf99438a78b08bc9e2567f8d0e1a2c6cb5105934a54323cdc5d3220906763cd819c982f305c615868b1825305e3438689182d359eb3f86870d12359ab3fcd750d1635924a1c68b128559be597806d16f559a64409558ac9f2c441358b22924b461c4928f64ac83098c594563d8cd2014431082192c7749640ca56378c7e3622b19cd0303b23522b18c58510751d7e01a875eac531ea487c562790aa212c6d75625969e099c59c562397da0f8c5f7561b8cbe43e2b03c7532e6137ee1818dfa913721549bd889b30250d7642587590a821e2417c835d271a29045a1826b16e957c63c48a40a71b0be49c696c4abc3180c0c45423a8461242aefc78905f22902559c045156529062c98a409b8f218c6e355b9863a59a2a5dd4bb170d08a63108228ab37588c91e5541a10e55020efc7f703bd44961ca912485eb0e6c17a495180622542a6bc59329ad552e373954aa0d714c48355599837e5e8245bc8c5116d0bae1be82eaa897219ca25449b90be126a3a8c7f50ea11d8e3c587628c8f1c3c323490980622422381c8670e05563e11e9324a5735f8495c52ed80724bb2ac6c45b2ff110be42c842e9483212c52049d98b262762885c03322154de60df9378aaaf218cb424dc7a10e371aaa7c7ed2c4d14462a78510a9af212ca6b52718bee49c2aa5c21d2b7152be43794aeaa9321acb664e3380d638ca2fcc7f70bf13d2e25d8f4a9ce32c346288af288a339c4228494fa3e6581c4a7553d892a0884932435d86ae0d745a14895820e22523bfc3971a990fd63bf83f4aa6f115ca9b503da07a1cac569531387ba0f7ca054d4d9a9a4c4aa9cd55902b92246448899eaa6f12ec9fa552fa5325d82a95c85910a22efa9f8c6c72c310b368f982cc8f1f1e3c95f91f327e154563c883150fb554460f18508998b340c693818f198927e64fc90508e0f1a14383550d8eba1a7a215c53f097610aaa7dd2bf2b31253620184bb129953ae8b68ffd0366416a48cc91905d9318662f83e318c1535626993de923314e44718918a99b075c1a150e3820e0c4c1ca90e32959530e5a98b25177a21a4ba780bd1756028c7b24d1b8b4a1f9c68d882510461a4ca7c97fca97b579c83254bba9762ef21d1d15f0746450aa5dc26b16a552b63cc83952c5152a61cb94a188ea052407c8f7c88eb0e5c23a80b50a6e05a29a1c799072a4ba2955d34325554ba642092e910854ab67a292ad20fd527e1c791d8a937210441f85372fa54d0e1c785372685524623c84850b0d3fa630e8fe8987b0f7c61e53ff862a218c3eb86490c9e26a495893fe94e329c450e52998dae03e494c548da5625102a44c6cd017952061398b389a9709ac5a047e18fc235443f08d410fc2130c6a5547586ba384a383c4cb0e0d51b62c09440a8ab1b5cbb043e58aee0f92974c7e71105203e407852923a912662d6878905fe18e426192e9080626e449993590931514e0d68ffca89f18ec7eb4317862e5ac2175c31705d536a634586891b51512e3c6949ea8935bfc27554398b02160c1a35433ad96079aa18c3232c7e2c7c1e94ce199c2512a490d77f28811ede2a388590b1e1f941a783bf12362474490921b12fe25ec40587b70de616d23ecc31b0f221f62486c3230ac65c4c48648d5872a338446a54238d225fdaa0ec60b0c2a1f6aa09d6011fc1502e25b80f8936321bc4d887d6a7d74afc29c53db8d920e5c41f4f4f8b363d3a7b5c24b11bd33767b58cdc8a0f026488d44a98d72141a04ac0630a5a161c2548094a74b4e9473e53858366412a829ceeb200e072c8be4f55a12e085c7aa4ed99db206fc8295027a04e06b40d88ea49faf1e24734445588aa3f5c0f893849faf3f5c7fe53d98fda0a941a545c98372083c1ce85c8a77b00bc9dac0510c3e5452752cebd03e23a929cbcf8303d63dfa9cad0b304263cda9c8c7e905351d863d287609faf11540f68fd6a70b42b40f590f69fc35cfc7f096f122013f86a7581ed1fc1421e1ee83df095e03e2548c6b51522208228cc5090a32421c0f681fb1f8d421e7ed81f51f711466284851903fa421a995c08d26374914a728824a5f30c7ca6152f1811a5fca8d9c59123652fee5fd8bf8a5d73694bbf8824a5ab00dc30183309fa33f447f5909703d643a27e8cfd120fa07dc7de4fd183e207b47e845a18b421fa43b38822a04f409c81581eb2071409e0fb81f1204d239633488e49227221448952a58d9603e4b03528d841e40aa7bed44d23e139b62cd92cb25e1046e736811902363a9a736ce6d023a3df2945d4f10cb949ce36987972ec134a61be8d288937126c9755207826a0404b5251258f32043c17790e3a1c614840b450f18fde1d1c421471585821c52853c8e32b6d3dae66d863919853b469e984e89c9f0ac4b52815700325a42715c0bf1679387659d84cb1665383e7078cd50ada5ea2707c56d2f52335c4238cd29c1b173c2ec95369c17) (q (ReplayFast.packedGroup 6 0x45d445f8041008a3e6c8b5889f22fa442c68f489f917e01148b58413011a410c8c3873109d6124c13e8665040a08bc1158f6520ca4af4ad38efb11a5133e20981f3216e02348219187005e390c25c8d6b1eca476c027849500e6227c453888912a6569c26790650d1608ac66585a9027535ae046904324a608bc33e9465181532ee8c185fd0b6232ec8ba88bf09de01040228f9b22d6442c6614cbf918e4d3a65dc08d2086461c8c184b90dc230ec65d916b278e1cd465f4cbb9876460c2368cba9a4f401c7758e4320a606c40e3873120ca450c27584ef24ce18acbed906b080e14e41709151046e08cc7a84d1f8dba56a2661c6db0e621c7c8be9187084a56a2641c6112bc531fe388950e98f31a8ca0295631b4a5a8c5e64c6d883a0fa2633c625273d306e63384cb1835319e5cf84cd1715313630794209877109c20f917d278e45aa311c6a10ce63f8228eceeb200e414c0d8860525ba4192169c7c300c906560ca82d31876147462686232afe3f840a3859d29b659f2311d1832202188cc0c4c4d989a1cac92e4c4da8ee167498180811dd6460cb158c4d18ce4194119822b068642dc63692232c2a45acb2491892fde1404637c2a31f3531b60f9900698cf06c40df900718c748ec8be4c4d9dd6313485b81f3200e48ec911917d2f6e330c3458cba989b081436d822b045e08c48328f65230e1994ad3926511a6125446391750e6245f4972916b24464d3c803451d832a16741698c3b0a3a312cb00957f1fc1312e7219819011a04ea28ed4770b3a4c0c040827923de4894be695590b7e515c295873122d6562c8be851d2f6e2c6261dce43280a1a8c6d4918294b30e6c13397ac8c4707e480380432cf915363f9883f2812128c29485b8832b0b4c56f854c80ab188c02a81948a9b0b4c52c94a3164230ec7b280bd0d8e2b1c2a64c3b969e028c2a68ba70d8e2b1a52cca5905a530165db94811705296672194051c550d761cb86c929350b4e169814106ba48942ce852b2a152026583808110123baa492c0392e410d761ae82d3124a4a1cb9e8395189a457a492c2d306ba249494e980907ee14dc9598a593012301468f8d6f05fe2462492c2d3124a2d3c5b195bd273a2ce2492d1fd169e04345b18b3903464e72368c1411a7e540c0ab804128350d76169835d0da11296066802886bb05042ce92250a56058c92e85592376390cb6484a5016a1544a2b916b0ab60754a82856f0fe25e9c85b8c4b297624940ae951d16820d745a246d198761b441694c5589922e72368c14107a21b445c19659189531365c18b7306b22d3a625c281220130ee5db84eb22ea56845ce46d1af9238aa19ac1b120c90b4e16983350da130465b5806d16592f2e5a3806d16512f2657b80a316052d2658b8b4501462dfa52cc2f512330c948a146d1923216749e695592402515c8b58a590da2319a52cd55928ae45aca3b8c631a4d246652c89192ebe15dc2c28a5b82ae03a4653491994b2390c6378ca70f1a158c3ec810706364a14153891894b3557c590490d8b523d9a28ec0bd1eca057452c83e318210cd619a91ef05a60cd428e8b2090132e440368b388a3b11dc61e88090f1a55ac876851d16c60d948af890d250219542af83c122fa5984bcc490da1da02047758b0700da2e42404c477121a158c19194312cc205f459b8a74866b0b4c19a88092e9e1b6c912852914c202f47b28a59017e530a52ccb4901462e6247ec381079d2026ba7859d28ee4f4c91296ed28ae14a42df916b14c22f2405e8f651012440438f88fd108120260ae8b19163a2c6c40482130a8523f61e08081228604747754809988e0f8c6254335866a2fa447e85a920e64bac05f9633216d0cd619a8c4d164114761be8c6d22be0d9c5a74335862e15346428a5b14b2319463c8c570b2a1f941f98c83190a147463f88090a8227444bf939318750b4e19a8bcb05a6329c74d8c5491b323640534c6382da340a630cc6118c5349e58d815d07c62c6262ac33517960b4c6538c551a4e05b45e582d31ad5349e6538c551a072c2c05f8b0098ab166c9e88ef50cc245f2608c0bf17290b4e19a8c1105a52496103820904162492608c59b266e2fa42b693d323de3bd48be94bd18aa198405f8b3d037206f4725910085a70cd45e588fd10b6524c3a985a9118615b499b8be9271a30446cc8d031a4e0b4c6d290b6a71b16a405f9072989b2e7405f94de91fb16a44618be918990b4e07e835505fe47043c4914313720f0447e82d322012f2e19a9471179531be4a2839922bd2f2e19a936517960cd43f385a9104a208c3a9860d285620fcb8a83552abe31bc6408c8318ae09c47ea938d0a8231faaafd1bd29fb02fc5ce5073a5d6342485b4bcb866a2f2ca7e877120e553f65f487e72cd616a44128da5216e342405f96329a13354c0ec8d0897972f2c19a4c4d989a31946d29724979759ac5904335866a51dc715454d973a02fc5dc4335866a2f2c2a68b2097970cd42a68bca9c571a8c69e9182979755ac5db8b9d017e537c5dd8e410b2a1a14a7e918313962f2c4b3454da7a648948f785291b52460c2a6955f2cfe1844715567f8a9a59fa5e5c78d2abe471430797b122d611a48ba4bc997922f2c1f18bc692231d64b724335994e55646b5968d0b3a4f4c9188b1b164a2444593815d066a2c62b46c16d1ce2) (ReplayFast.packedGroup 6 0x2c72192672bd23d944be81a70222019c5b8873122ea25448b585a1891604ea267c23500ae54c4af796be896344bc2448743297d0e8e222867727f602043e18d9c85131cc422293fb2bba0c8c040407380e655fc144407380e60e8c8ba82892202002c80384b122fa1bf47f088f92ae21234b0090651eca45ac102841d24e112c614480730cda0e8c0058e430c0a18943868fe115e255c423f848f248a060488d87ed1ac2208c8ee84b123920f747574073874645d414480730016421c64191872202119c72190071fc212348b580370c06133c8be81c5083a0fa4b3295aa899f123c23f9245223619cc0c09601011a00e42468605099e096c02b814f249653243f687f50c524a9cac695f8899f18140c0960100b6570cbf88039248a053c56243a3824e0a261d1917523060a248be85f122021bd426780730b4217cc83281b90c3e6064ab88f650d56236c4b88645083a1ade911916a8be718b4adb82433031168614483a30e7e45d4880918322fa1bd426780730016461c3329819011a168483281b9042217cc7b285a7189609141e785da8b43421c01e817d00b600a444385cf019a06a21d1c289099e01cc005918322fa17c488086f5007a119c7218485090611e48b583a33032023447c95711d9619e48328f65048e079c0dc86ab1562051c469977912521fd41a085a105560aa48c484891f3516868af9065225e0b1c0be914305ce285c5b2861525490e8e8c1917d0be2440437a91870e6e19942d09065037260646258cbb07460aac15491890bb6145c18f8cce874702348c3910120ca08448be81b91c86450c1d18f6504b62ac4932911b0f3a285c24981e7055e5d04b2495428747440412283d3074632d22d0c03d2202016c03d92f50bb50a2603995e5099d047eaf795f880e7047cabf8072832b09346b04127890e002a08fd18300e63bac8809819024e45d408f8ecb11f20814832923b22fa2614ac29598823f461c911811e824f3bac0058467090645ac08f91871d9623e410290650b86318a08fd16b0bf63bac0058467247645f40e88075af6e3afcb328d1e80e73bac00584cf2202401c0e1802f08ce121c246917522d6180c20f83e91fc224c4453811f00e63d9402886b720c9002e0ca800b00ea049c6419006824f390c45280750072027c2d0917d011e02240a288bf216e0a2409387130d4616a49f441278bee45d47b280171c86461c3738495043a47344cd898d0fd607240d9807f05ba450c8328561024e36623f5c61d0c8a104c41a45a18e4a18143f54289914a01d401c809f01123d9404788bf216e16c4721872b199624242d086a309d645f47dd96ff22d628f401b90650c3e0a2445e48a5aafe2292468d27120c9229603a8039117e3f82311c7232e3d01d6abf80748be7125493245a18e561fac04f40758b4245f4829807522ea3bac72197b52f66233422680450c1e28d45228523081219bc9c586a48b4301d48ba8eeb0b42390c3928605211200243f585a90eba054c7cd81190b62306c04f89e3008a1584998844a80eb401c2d085b10e56349c27784eb0d4616a403a815f0c1a498203aceeb005e104c2038e4318f21a8c2d4807522fa188c3068fbb2312208c8b585812dfe022404f80411f365f64a3c85f28c471a8c2d48e430fd61a8404f875d008201140a0951f120655f203ace430c0a58e400491870eba11840a992671f364194666811900a256c446880748b4355fc2d045f5806217d408f95132b5516867759101200e070c0178e430c4645d4452917d0dfa109c2fb93b520ca05fc496844d07b601144da860f146a168c204840b23d61d742f685a10d4924b68be91011dd645d480381c3119b109c59848a58c0a3f8445f808d0ce62f34020930b0d49188e7759101200e070c01785b10c4645f42fb892d082606242fb81c3005e233446788a512e2047cad58f6518fe461a496d0070bee3bac88081c3005e13bc3889187189a5edcad58989131e2224452811f1fc23d9435b830b20c9188e30287230c45002e00580391ad61d6c04f9223231220d416e916b082604540748f9b0a02100401a892c9ad735ac8034d9986264dc2484c0391c86332c8be81c903662422170c2e10a7135ae8c18039117e07a2665c7312e3d330e6b58f9a921341948a1805b0de74b6403f843508864e0233bc0392b99133e8c1910103f2401a005c1951dd6133c0218ccb247645f433b81bf03a61d6c911888720ca450c8c4916b0b9e36f414e82a907aa00c4bff90b7225e3e6c7b28179010e030c2f9804f001519de77585b123062424209923b22fa17c402188bf013e42dc0448f65198641949b1821725ca45ac33b86f322e919de30b8043148a027c0a2867702ad330e021809f002e221c2e781a9034e08cc11b946e92131ae48b5923b22fa17c402188bf013e42dc04486671eca013c661890922e9330e27784e70db61c7c6618493230e262430e821d2691332e66584ce9ad737448b54ccb808622fcc0c4cbb8b5230eeb15932a92131ae461d916b0062559c48449ed93da2e7a4a9d55109dd23de02888f7061508a618592130451133e8c18195200e133c0fc9100899f401c77591831c8607cc85b808d099e414c0d881c720ca450c315822b2bd657b409d81a5113f0b5c99744cfa306401c0f990b7011a410c8c385fd1dd616c465d8413099e))) (q (ReplayFast.packedGroup 6 0x147206ac0c101a901ce033800b051201cc0c6451fa2fe07e4801407385122cec28488bf00820034bda81810db608a42498c0b00e609143288ce08a3b0cc47a244b1a1f643f433286df0a1222fc25884cf8c42081492c95b0896357b4a4f96de891306048f994e4831b06342448f5f101a45fc1e595a6891307e4801830b04220f2e44488ef077a09d2114c22922fe0c2c10888db122e171a114c1f920061994114407389ce2ed4941406780161424039806721f643f436f8cc70d1632ec66d406780160a2409380730a12331c0338cbb20021a2c66d4127824e3eaa144c6f70dda45fa039c50900e63f4c80090031f5618ac5658f2904260f2c31595e9034e57b44be8c8f00321a2c65d851e80e7002c36d8509011a049c3158acb03d2019c87d8289047e5604039906b079e05a40ad83ad18650f2e45f800d2e7a06a2039c18100e60e9e2e891d903cd0a26708808d2bd257b414490e9027657ac44f40678016142456581e90c56019c83583a7047e56041d583cf02d2056c61943a7811a47d4af495eb2bda0b5c44b4289809e00bc08e806f197e2282033c04f005e07e489f917f0772084c033827483d33d140fc8f5e824f40e40fc905e80e70f2c87490f3074e29b46a6406791e6228cad1400b83d255fc033807303d21c4c0058e43200e049c6cd82891dd628f483281b322fa181473192372b2e111c3e1853906c300e496c4289a00e19b4389806b0362414c28e90650c4a499c8ee9486824f07a403380730016049c7758489216e28f4832900705123d94258917d0c3e0d84bcd88bc89631c4caed8af117d209f2144c713047a09f2093d00703d2002c1449065024e45d4028802f08ce12348b58603083e559c1f4448983d2019c03982312c010a2603381e900e6002c11b862d057e116c0939579034d049e09381e980ce01cc0059183096245f42f88467053242dc0bc866703d2401c244875b244646248b583d5099e3bac51e90650c3e0a22267d22322d606fc0e98ebf20ca450c4938b6f05520a7445d8f9b225e334488b448983d2401c0218299216e199c2f88467099e3bac51e90652446187c8b5848904f209f436d871f22ea10749af8f6517ba3094b904489a44645ac3ad9189147a419414c90b7040a4b1c11d8f65010e22f4469830d1252076c2448c6f19a1133e0f4900708ce133c83285a122ea56644c589291d7e1ada2d0c299216e119c241916b0b86085c7b2853f847a1c7c253958f04fe54c408692b2899f01ac11b862d034e488c026916b2f6e3afc01895668963019c03991832476401c0f4c29903d10e8ebee83a2853308c476540758b9a3afa033c0672afe019c8c3800b200e01d48be829920ca121c246836122ea45ac49786e7083a263c2a943618bee119c243848d22ea45ac01b8c6c8533461c03a917d0c3a401c2fb806700e6002c2338299216e121c246917522d61b9c01b841d07d2249c497896f131e552c3228f65099e414a14cc36100cd01d68038067230e01cc00584670e4a181414c906500ea3334243848d22ea45ac20a8eeb1cc64f7c0ba827d166e4b1c7b284951669105630180370362014420f979d2b3d0a663028725230e119c72192670c564b747b284132bde03e414c90b7043a021c243848d22ea45ac24a80370c060fa449388a907da3bac73195c32962041c5b843ed809e029214cd26b0c5605fc30287250ce6241411592a72b6657a4757829886c301cc115960082eb09f414192c70782097203ac07300ce1c940058e430ce64a9c1b0924480cf461c039800b08ce460c332806700ea42dc0bc81f3200e010c91d875b2bc645f48c492230b9e17bc30e916b07aa05d41f6828920c90fb68c1918722fa1b7402d94b100fe06a4189937f2286285c9bb8bbc82eb45ac1ea9183230e45f436e88212312119c1f69065199a05d4026805300fe3d94af792c72a610fb602d94b100fe06a49bf851526ee333a03ad1830cca119c03a95e52bc636f4911917d0ba217bc30a906522d61874929918902ee0f547b28053044205d4144c1bd22860aa414e84b11f3505d60bb86dd0c3a1994acf910911a626044b487550d1901d68c186651c86401c2fe808d0b4e04ec117822b1eca41940ba917d0dba06cc2d0807522d505d680380390b4e0234721813b04564194310822f1eca014c116915f040a17f433284671c8239142f98187166e0a24bee92d922ea53c437084950d66266c4cc8885125626040cc868d05920b2c163817522d648ac3e597e482eb05d41ea83ed07d225a429f8757082a1f8c3a245f38bfa199403a916b0b42120c370917480eb00dc1984067a30e460c332800b08ce3bac03385f3216e05e491d917d0be21874911916b2f6e01d4018896b03a61d6c8a19189053a1d0c89745f39dd6460c33280730016119c6de9065247645f42f886dd037e01d42d0ce430b41019e775918723061994039800b08ce390c80385fd03e642dc0339065036217cc8be86dd00ea168624185a122ea54f47b245f3a30e06c48c181f3216e00bc2fe85f306623d922f9c18100e6002c721822f24a627242ec85e10bc6168413e87310b4e508a2d0c22f011a1682033d183200e07cc85b808d0bfa3bac8c380730016119c721822b00ce45f482985a100eb3bac03a916a80cf460c0f990b7011a01cc11581e50bc617642e88181230e) (q (ReplayFast.packedGroup 6 0xff47748e6f0bfe3b1a06dc1b7039a417c82c904b006217ec15582a9053a418c7bc90450a021ff406d45cd808622fc1d68257023e2ca22a9c2ab1041147e5df8bb710922ef222cd63102ad0eb604496aa85a738fc71785011ba50b2e1698007008622fc00582890596047c22c82ab10420eb439b8553170a147c5a84553977e54ac4258bb717362f4a1d6c00700860b4c005845905560b2c45f817d0c56182cafe82a9221e29f41d683112bd2147e1c08258875b20841d683ab02ba454c16d8213064a51dc28ec51d1782215c5dd451d909621445dc43ad90420eb416d8213064a51dc258cb89170e21245c144a59ebe3d6478e8f631ea612163fe85fe88b348ec1e543fd9dca1ff4774419b833612921d6c25928de57a2165c28907fa0aac3008821075a1cdc16583cf08b10b2e1d582cb177d116614483ad0e6e2e121fec3ad07970f2c77181cd22790f2e0e881cf1d990eb6030862b2b8e3daca3742d3800e002c144923b07950b2e8ae87fd22b1084e31587d305a5082e59e884b10ae335a093d13f03de425a08fd395041608247b04067a15e07bc8bb40078016142400381271fa6019c16583ad2072556c0d790f921d20ff487b873b21f643f436f8e11011a10641098039011a5afc122811e87fb384428e43ad80ce1164165c4b100cf049c75e800b024e14247e98007036240e40e590f9038e43a403397f10c5641ac7a2816921e60f3c0ad83ad162d049e003800b05120b2c1fe8485024e556c0d681b51ffe3fac8008de30a125f7465d851d0e7647545db8bbf10921ff4bab87cb2009147604680390832169c96c97dd08f219dc222805d00ae14e412d87c3223650ca242c2cb07fa1166284805b007202340c0807b00fe57bc07c8423a47e511a1fec06b08450e9e0fc917685971424003805503d20ff40e181cd1fd6019cac0862b20d62b2c1368f2902d20b2a1b6c4e72e5e12da13ac05b00721bca0f4c1e91cfa07447ff41e9838a070c7714067847e57aa02ad797038606b474b40078016001c02a90fb21fa3af436f84b100ce1cec87b81e91e8a5a6424a8cc883d3019c84384b10072384422c850880cf12c401c90fb21fa3f4c2fe8e110a1202340c0848308f2121420c90f5006e019c13a81e900b60e9c8f582c880cf3f4c01b820521f61b7c2fe86651c221424046806720721884358836d133512c601c88bf0a111166046818100ae169c20c91eb048a0b268ec94f2832748fc03d418d8b662eda02ac00b0512063428f800b08b20a240038509011a12c46f190011cfa106402a819305160f2a0c9cf29040a19947d580738c424964ad340558a1202346f18419040a40042418ffb0bf60f543328de51bc2121423c8467048a019cac08fab00e605dc31086b11ffe266c4cc8c2f110a487c4c087ab0f421e940c980550d1a0b1c16487fb0e8912c6242847909060a24284808d030207e471c8ee522ca00e401b8603096209d40f4805b23d65de4267c7f329c907a60f48331024d12c6284808d03f238e42419165090a11e42338067024e01cc8bb83e908265afa1f4c603006e0fa4b32855288b3001c211c509117e00e41fece7d03f23b921e5c737167508a630e862120b901ce22296be800f001c039873b04523f4c87d90fd21ee1b847088509011a0f2c1fe84198b4e04ea1fed0fb0cca142412084cf20710f2e87d90fd21ee1b84109422980e612c4005421383d25a64aec407380e6002c0038479090a43f47e990fb04263d142fe802f04520cc481c42298016001c23c848500e643f4109827504510e9e11f836fa23657b2114ce110a12023409d823f074e08a213ac3dd281508a609d823f03023532109d0fb0dbe19947088509011a019c114903880e7001c005848508f2120c233821300e6147c13a8fff1ff617cc794427583f207a48bb85f322c9084e0058289000e121423c848308ce147c039836f20023ca4332821304ea3eac3109259061509d679482132002120c7fd85fb090a119c00590010cca378c284808d030204ec11f9581075609d447788f112de26042e3868d09261ff407c90050c0e35321b7c00b03f207a4109836f20be0f2c185436f890607e48b284850016180c10981f91c7200bc284808d027608fcac083ab04ea23cc1b6c8c903110b2e1e7815b162d01ce28f82890972142404680731bc6400403386651f5608a6267813a80e7147c1448509011a00bc0fc8e391c7638dc8b2860300ce417c185822911a624a41f48419084604ec18588d7122a0844050808d048a133cac0866308b20eac0f393f5064e252c1b7836d01fe0b2c4b14067903e55ec28e814d1e0d001e005806707fa3f4c87d90fd21f200bc2fe80070c3a347c30d8413084a01cc87f4007800e262a1fec7370a120234144851f0b9a40047ff85f10bea3ca410985f31ff6011465d83bd1ace09d41e788f32fe626342e88d1f08260ff22fad0011ffe17c445f80451ff61094ad5898911120c2c56581268b9b14240fc85cd22ed17ce21285f48b9b17dc0fc88bf008201147ca9165084a442cad5451d84824e8a039cf6921e9019e0058509011a01cc39d80670a3a43dc87d8e1121fa1b843328cbb099e04ec2ce85b31a79170e209841f278e45922d0c045117d1476005828900e60632258c289031b1cec59d40738016019c0398fd321f643f401785fd0962) (ReplayFast.packedGroup 6 0xeae6bd8d7f1092360206dc5090cf25442024d5890091019e03381ad03723ffa033cfab038a4172024c0070016019c02480db0b4e4f3c06d809d01360eac2ed8a430d9e079c25185088757027406d8ecb0a120eac251d23b110e0c7c3ba87d681b7036c47e861b04e2049e5c388471711036e06d8acf013a3b2c284817d024e541c91286ab24ba0f3c1e985270a560aa49928b6f00d2511a093c1270c35036e06d88fd0795036e76585090a3e167c06d4049809248e42514657967629645c244a38016001c03380490f1a20dc284817d09461b5c36986cf01f213ac3a2865710f63d1c1c08d610c161f542af8081242e4b348b681d1167521ee32b83a2906f002c00380670092128c12386d709d6195cb3c83a289475e541d5cc050ca60e8c42c8269165d081e856820720b50e8e5db952b170901260338007001601242cf80db0a3e1674021817d2dee0e8c9e992250d560f3c92e85250a4e14ac41b837d0702596c27484a70946161c104806913e647aa1d1c59f01b6186a024c5090cf20e8c43d861b0a1219e443d86f70dfe036c8b786250a9a00ac9fd8243048e01248c0805522b20eac658487b8b3a0f3c65083812a210e8e284867910f60f4c28f86f70dfe036c71c900122de0e8c2758ee50dae070ca8883771c1d21ee60283fd10732164620480d8dae3b4492e47eb908e35c22a6c59d0a1219e431291f72a22051c2a6883924ba16f429293ee8a9b1fcc2a6942f28111c5e284867925e6544232bc6f70dfe45ba30bd3750fb9167e30589ae841b4f4c32b412784ca33f206dc6f70df645da033c0070016019c06d86c701f21b0435d86c910f6169c04e8ecb0a32049c0be923b0e7e120c44387450b3e51149ff87d72b7e0aa418f8717106e05748a985fd075608345a2404b8c2e012a38bd7790953050465344a18f1a37f41559280877b47f465340db80ce5e5400386c701f2019c36086bb001612a439f864f0caa5084250817d0e8a3384a2293ff2cb6020406d83bd165d150e765850889531b1c07c86c10d761fac0be880d0d921fac765817d0e2e1b1c07c878d0d821aec35484a90e8a2e6c3ea89530ac64ffc1de95bf041233cc6788cef19ea150c5f147eb8d8e03e436086bb0a1206043f5880da52e37f23f5c717093a3a4a3a2c17d252d1b8614991fc8a3b0a4c0b54067800e002c03386c91d961b1c28e894707a60f3c1c18b6f017a08243ab451da9a60f2a033c0070dc2019c36386c92dee12c430a8c0b2d4e5ca4adf820907a629f40ae8b530eb22d52258c6c701f205f425883d280cf002c00386e10d92082ca3b859d279602043a286b90d8e1b2400596f70a3a019c15582a9053a0c9425293a1169209b4b20451d8d8e1b2460544b1853a0aac4d943cb8a3a12c21dcc62d2b6d08261048f37040e3cc2104c2092519049e71c81ef0001019e1e5812700ce0ee43d68cb68e8b1894305865c8dc3128400346df863a55f2272c247079d1286b8d850885131c5c92e420bafc612c4133820a800f128427285990016001c1448745279e17348eb90fb21fa1b7c2fa961a89cb1d14144800b000e1394bca965d21f643f436f881f24761b8415590ff0ffa2efa370d0f90f1a43a416786e089cb1d14144800b000e173487d90fd0dbe1fac1e9923b21f2484440644a18016001c144874509424b3c87d965d09c91b860e981bd1d7a40e42a9c03d2bed1396272831f07a6139687e86df2882154c27286e105561e3487f87d50ffa158c6d78c2b02e635d2370d4410b021e3487e817d1dae1f7437085272ab913962c0817d0c16193495886b90c5243d4aae84e521ee35e42368d96903f32d4669885119b51b8687c879d02fa3b5c37086b909ca3e0c87a90f7006a11b47f4455395762bbc4288ae289431d1414490fb001643f436f8007103e43e445494770bea154c87484a10f5a22f466c45f5a8ee484487f95bb0bea227c45ec7ad1ae60c0461448a9a1f643f436f87eb114a229e2a983d2914b4844add90fe913f0aac87447ebab120ff61fe87eb1b5a21446d9481fa476001a40ec11105d9203615590fe8ff7082c659820b1972212465b42cb8c4258ea144c7450ff6176c18f800b000e0b2c3a287fb0b4e0a24912852905521162144c2890086207428f41b5812602e40da8dc08ff70f4c3a285da8fd7215cb1347ab81920a6a3abcb5316aa21245a7404b8096144c1ff4745800e48ec39b474387025262379d7a919a51b8615787d68d6f0e4ca37461b970a2ef44258bbe8aab4b641e944a98aaa168c25445fda0c641642808f7886db2cd4581806d17190b2e1b682cb000e002c39b82890b9a010c45f861b0d5617f41e9832300f65c84ae2811f16a11aaea3b93d3010117f602183d325b24acc2fe83ce8c37186ca3b851f0f1a158c3ea82ab059d186e03d97212b8a047cbd68c928bfb0e045ee811f1a1a341c4248d0e86db0b2c003800b00860a241b6873b0b9a05f484385fd28821e342be864d0bff01fc04085631b3917f632f84470b82147a1b6c677088a017402b808128ee03a41b645f599b632d44258cd88b9b1ad441082af25f90ff66208d6c85970b2c00385cd07fa17d477181b91d2d17d60e881b720b90ff6005800705961734021828901b6307c60e8fd50a261cec4de851e836b017c05c40db81b63a5c76f81b51d9a0aac154829d039b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b47fe81cb1dc123ce364827891e339f477288ef83e63aa2464cfbf1f56085c794459f8b3e1ae245ed60901124cb404f80412a312246106916e8177562405d4885910a3ffc73e81d31fd5221644281c703923b8a442d13d03963b323a0cfeb154a44fa31bd0a91ff207cc8ac459f837a06cc7f54485834a068c2e7800d110d02ee05d817d000e002c02188bf2f6a582404f91eb003e02242428277110e128c52485cf0ba6069c1dc93232a4e0a6c2e2859f00f603a418e88d68b3f010c25192f70b3d171664a8c911092325a2cfd2230eb6002c91d81cd0552537c50b913d1192412a242c0bb0086027c0448085003e5824bda88bf000e09e4003923b0016010c0be86db040a203c1ae86b729461d6c9118887194e174c074944505361fec25291bd02ee45dc242916282ef1e9431b918522d2418c85a912d23023e641ea817700a6199c061803511221ac20e6c761039a167c0df9177090b45ec7c984852251167e82f90631ef212148224223a0063ca41118ff88327015c01d81928a0f167c48344e58346069400b95f4886b20ecbbb977e850f4764bbf883e83b72b1c49040bb8016001c05d87350db6139421a820504ee5ed4bd996090d6e528c28388a9101e47ec46d85c500a600e48df809f00fe007c0428413117a0a2446985f107aa187c93890031f7e1994358899b1332221490f830d03321d040ed828705363f8a407c6b7046638340d445c59152236c029859f0ff61e742e29177195e4002283c235258e08e4a4c87fb101e141c46dc04920bd234e7ff81f3215d22f68bb900124e2417a453d247187d167e4078507836606fc73e4443a2fe45dc80090b11dca417c2fb9378886b1394005800701765ed4bd99609114e10d42838a4926465c5ca20963f03460f0476b90e511a655f221ac0bb0e6a5824bd997b50a0e22a41f5932303460ee445e8d3f0b3e00e403d8443086a027c8f5808f256a0f0446b81550246477a46bc1572752381a2cfd6092646068ca93859f07822ca4469c6b9101e06f4464c1bf1d99167e594859f1192056c62148c9907e167c2bb85850fde056c0ab8a8d1892313c3459090917b4c8c0d183b901762d3cb5e873509ce3d441c192f72afa537c40788490c7e3402454c8a51ebd141eb048506914f09e400345c58772229402488a700a617142f882cb22f1229e1dc88a50092014c88491791dc658f485748a59e5207cc79b489f96722cfc4288b2e901f3ffc77181b120b91d868b18edf037e41622fac7610bea418410a90b28ec342a48ad821920ad1d161f5946f108214a48a8471782aa0ada26cd6bf09b25f12378c5770b0a494235cd05d1f56072482545f5843e086c815459fa2ae415c0df8edc8a9b12dc53c84e689cb001c272808d04f2150e11684a1a946036ea72883e81771cc436d80db22fe45bc80080bb216219a425082772c12495482f82190a863d7c24a953d257a06bc772913f00720c7403d4543ac1209dc283c6d12659128685886690e6245bc71c86db04f20814b0484a120be141c7af84952a7a4af40d78ee5227e00e403f8437088e0d8495c85388a0f08149638ee50362014416544a1ae7a571a05dc0db20021cc48b7917f0db6023445f9609007201147729165083e128413b897d296e57b44e4905f0cc602ec0d8953d1ebd1286772900104f208ac82f81b10796195459840db8e62036c250850704ee58241069715260e57a499683b90a1316cc5a7450781b651041e544a18942139613b84b1aa4e57b205dc0bb016e12bc29a92c48943036c13c822d107d036e39880db0ca2192cbd984a087730ee4830902b043a3cc2250d0872561036ebd993c70b021cc48438b1f0fe61fc49b784a104ee4c8c06d95e9041a0a24259804908da0eac66284c1173112863989087163e0f2a1dcc3b9150a08647b043b9a166088479b42899ff607cc855420da15a07cc7fe40dbac1216042bb9531011202dc25785352b1501267d581f32055001e02580070b363ec2003c2890096012400580070b3a48c487d820d21f21bc42fa859d1c22142433c808d01b602742508eca81b714247e990fb041a43e4378859d1c220ee48fc80db207208142588249082649c47a243b98a121b5c765420d8c4a08342ce8e110a1219e4046854d0dae0ee404e84a183ce051c40787f32ef10ee62ce8ed121ee16e42ac9216841b182c106428980961274003804b05121cfc26d84e109c6012487c800b0d92384487d859d01b61ae4aac90f5094243fc15590e90f5a0ee459e40db8a12036c0a3850723d912863d287fd0942469c6cf44b1840a51dc2848fd304860924aac945720723d1487a9271084a4fe475e44a18f4a1ff46c9442b9b3e364c6d5842b1b450a26003828900950ee60de81d320720ee475e404b89625e54025800b009256242cf84e521f5012e0058007009212c42cf86c701f21e3436086bb21f2150c87d84a10e8a012c87f87d70faa43d43fe856301023af415484250ec23e0a2cfc007096248ec2a1c5090a86091c04686791f0a079a272d0f90de20e8a258c0490016001c25884e50c36229c272861b21f6167c45290f889cb186c28484e50e2d21ee0d88ebc8e2f1c5c30d44b1800e1b240058007009220dc38b90fb10f643e4ac484b121fe1e943fe8bc089631854258487b800e20dc91d8716906f002c30dd5890795) (q (ReplayFast.packedGroup 6 0x5abc8254193832606c450a8fea832739f40d78ecc82ef2bb45708851157102ee14c8075811a08b441f91d929c90126003828300950096a4c87fa800f01240bf800700ea137cc06804b004a09dc05d87350c5a28f4adf844d07e251fa05dc00700ea137c024817f301a012c01282770ca2192ca3f95e88093001c03a84df0096009413b800b013a169c024923b02ee1d6c9118735089a4744248876105325f142c0840b00ee4c1c22485291b9e0f04a6f8a17227624ac2844049800e012c01282770136012482184b08093001c03a84df301a012c01282770016026c44880bb11a601240c9820d039a236a106c075000e012c005802504ee137c284889083271434a9481930aca16cc2a18a74839b23240d989088093001c46d80bb11a6187c483807509be1cd4448980d0826012c012827701361b6c22680490a0e11f41f88645131222244c28905133a1b0405e8add25624c1a05dc00700ea012c38c95ef0ca2137c0058891301a009413b80bb19c214241c180bd077102ee56e83b913dd01d6025802504ee001c2d380750176121491193230e3e12443cc837d0b02373a05dc0070096009403a8277039a02ecaf684e506e2537416b83cc8177026c005809d2e0e09dc02488d301761c7c31695bf0a4222440d392871152109c1068b47171a028c58c420d88b655e205dc8d3120e09dc23386db0e6a1354241844301763afc2128927125e25bc4ca8b31110a072c1e090012006088c1068683134108368008fbf0cce1a320e6c04b004a01d413b8719264657a203ac04b004a09dc003809d0b4e1b6c005807502fa48ec251875b2446221c8e885d10baa49f4a5b80bd07d21c7c2488583039a494404041cda5ee55f4911820d039a24ac72681d312510fa644385d32b12002ca93932307721714106807f0102382c00c930501d20b0e14d94a6841b488c97b81cd11de24a203ac04b004a09dc0058007013601d438c871f0532234c44888db041a5afc2d98909036623245a7420d8a0e23340244075ab12012c01282770016001c04d86db2a4e4c8caf6820d0e62120c03a80812d7e58fc1dc92b50b8a0f042a1420d9122236c2d98b39169e063c5b1407588ce012403a84191be6378c7178e35084a0fa203ac4670a0e01d402441778abe488c4df8616804b012c4798007004a137c39a8655106d01d646988db0176241c30f842500e90096003809d009609e4161802504665c1c074945b108100961618115000e012c13c8205004a1cd4241800b0136027436d820d00fe5afc00c943b2b1210543ad888701d24df42e885d30ff6528cb9e81e7053612948de817722c6167c8bb417782ee1e9404390b48b3f45ec7c9875f2251105620a856307d61e346ce45438d72167c89e81af1ffd1056003804b04f2081439a84830016026c23386db0ff6150c46988db0176241c2cf861f036604a480190010e9a199435891bd133618fca3e420d8586001c0258279040a009439a848300161b6c10684150eb603a49be87fb039a04c220ac00b0096141c3fd9499045a08e449042c3800e012c13c80250e6a135407c809b013a0b0c0bf8233046a329c0a0851c8587001c040804b04f2081401287350906027436d820d0586141c0be82c9a952329a161c04b04f2002c3fd8289b012329a106ccbb10421d6c20a80ba809336ec20c88f0804b001c0258731301a002c1068049004a05fc46e83ca804b001c0258731041a012413c8025125a603491d800b013a0a24bf6930529460f2c46e87cb0302179446d8741037627aa144c007009609e449687312476169c2488581051208e441f42898b4e12442c1857b022a012c13c820508ce0a2411682c88513236c44880bb115229441614049b01a026c04e85a72982495c410858109225fb42ab92c300925f4408281010bbe00a2106c289000e169c025873104f208342488609047252649d588408513012c13c835d194d08362c093db194d0096003804b04f21cc4c06809d00fe0204b5f801b00b602cc082805d004a5fb4304922b09ee142c46e928a809313dc3b7928a804b001c0258279040a1cc4c06923b0016026c2d38467092215ec2c0845d252208343fd94a3107620fc0f380251152012446d913f035e4002024c04905110836327856327d50126024820d0bf624c680181f3216517ee2fd86db0cca188424a86b3133226043468ba710a22dfa496c04b2476001c04d854311e124a674b8ee51dc63b7c7338ecd1d5217ec3d6939a924302ec1dc841491df2f2c57b444380c254c220ac8d311b6105422184251dc9105697288ef1cf90b0e8bf9001082a3b9205dc28922c9001e36d8007001602ec38f87192b1224a4490827705850eae49889468587488c14c80432c12027c25188870112173c2f781a70ec20eac8b682c322de416c8568f5b22c2085c972476180f601fc2b092d308910eae22683ab215641643b08f59042e17121d5c931075624b423690b11ebe417c9b18ee4928f458c2138ede9263107420f8ee2925b45dc236916292573d5482541cda4460aa414e81cc9253002c00380bb124209dcb0495af0e3e0a6444882770e32242414c88db11a6167c0d983c11f7e3fe410a85089243001c47980ba922f3d740d98f28921316cc59c49078be217dc80048d391a645da482c8db1152393446482170bee3aa421393bc91f3) (ReplayFast.packedGroup 6 0x3242253c62508a5120600384870902001c049866d25f217ec34e44818f1a20dc00380930cda181431286d9094e12048ee8441245e1a7241bc007012619b45f483810dae1b4c41b88fd047a2bc434f889f082a001cb1f89c71a7e0204283957c913f2fa400384870d4520de336817d0c2235823f5c169194d1bfe3f586ff0df243e2414c55500cd1fae87b86fb22d91e4e04093b90abe1dbe02e84488c975804104417582c6329a049c00702ea024ca9392448127001c0ba876f07fa192c049824524fd192e3b7800702ea192c0bb878d2eee4912325d313030246e43c98797238e192a3b7c00702ea023493f94a317991d0eabb93130ce6060498481092eee2642325d2450ce6192a36fc5a729ed192e350860d2575005e00b94c68bf70c7cbfa45f58b522b522e2c37106f2078a28fceaf1bb5105620a851e881b12bc8d8840d292d05d60ba8555aafe001a21bcd5f097635a21f4c3e916a10ff6a4c92e702ed088e37c86eb22f1082e5c28bbd10ae2eda0bbc22307f905d6105817502ee001c2aa8437041a08242fa8383265a02f403188b12c1115560bb8175041610dc2aa80072932241c1c184550e4658fcabe45558aaa0e0cbe485f50b8915560038c3d0aaa082404496df29d21f222aaca630b8a13569d691b8886f05dc0ba820b04aa0e0c36f83d2841b324464984d510a6510c64a420b82ea082c13e81770e861d32105c17702ea001c395820b04ee2ca2105c909041905d60ba80550072019c1058177000e155421b864b0bf61d8440f8df3035a378a2fdc06700aa308c22993fb0bf618a446484051b96384471e84b51695192e0bb817507a510deae28677086d17ee229865f088e53c2211cdf31bc606bc71341758416001c0ba860508464a9c2ec85e50bc65234bf44423841609f45f4817682eb141c0ba85428773026c211420b8772019c02a8177106e05dc1dc805500ce001c39184370072155410592b317b9082e003817704160ee402a80670e4610dc1048756886f00e412b825506fe571404496bf2e4202e421b94ef0aea160cbef83d28773001c0bb87250e5609dc283854329d60f042fa85b3150e00e48438ce110821a5c29485332c1220a403f420b8d321a3c34a820b00aa019cbd997b52c1200e42d491eb00fe53a432596d3011e4e2c96f420b8e4a150c1e0828c82ef082c0bb85df28861ae20bbc3b9041617ec044800700aa019c30280390ede19dc84396bf2e42111c3f58177080a00a408094f1291a114a3f5c067288627022fdc20904ae17ea3b7c0572b8a08242fd476180ce015470890391fa6207c3b7420b87721d8410587ea8ca319444548a6a8fd71faca0a8905165e2434b1247eb800e1a6434786952f6a5ecca218651a6121faa105c0070772019c39190870c0a1d8444f8651120a099c1058a0111b9241681c907f043243f2328d7e30c92194446e489f800e0ee40338723210e015434c868f00725eccb04807f2da61e4c8dc47618ec2241444f490d90a22cfa483d6190fde12e439e908713d626a2482c0070d325ed4bd9890c8ec30ee400380670e461d84464d0f728a6416a033c0672072556c87c47618772015412b80072d7e232425c873d0caa0f2a02ac76100aa40e2464c69901124c643b090271f550ee61dc8278915329d442b8a7a87730a0c1dc823911524d5401248a9800e1c94963850687730ee445488c90bf7509c67c94430bf5232600388c9282a298c81e48c9800e1cac39288c929d6241424a89171e61241600387250e5653ac2d98a871a0a40f4259946d2fc51ae635c890510aa216466a490599a6215c66c48a991520a0a479c84f1775236e4268b889153001c39288a91e623ca47ae81b311b522a600388a911b72cbc4f58b3910a240f459f48a9800e1c943958507007253ac46484950b6628644548ba6919341848bc81b3200522a6aa094b5003e027a444cd8f1b2221246c4487b84b21d1241cd5bf023d090e31595648097012ca9393231119012e121804a823f047c95641e983d23f4c75e81cb21f108febf893130c5605fc9588ce12e2a08fcaf447d98f32579a3dec7bd0fb10e762d988f8861708441ce830a87771b24bf142d987760b6202cc059139908261049670906f1954702808089832ce459884c10d8e2cd23f5d1b90ff51f2659c8b3d10922cfa3dec7bd0f921faa40fc7c30fa64b643f5d3690bfd1dbe0d781ad21d11d8602a887b1fa51d367078741870209f20e6d5e32bca18543eb4177839a05da35cccb51966214c65b45df8bbe207a341d44304764d2a329c47d248519462f485e515122a0c4288a868c2f13b4b9c84ee8c1308b41e645fb8ca636d467b45df8bbe213c42c8cd68bbf32cc4268cb8809718b4ab9804b034d0d162b2828085af18ac67d40dba64656d2025c01711c20d12024c2992a4e489c06d40078096001c13e804b0bbe0b5c024831f1e15177e16b87430091036ea9380da8b3f0c44b584565846e08cca4c450d80725c1a284d00120be06bc89f44e593a644ea26acc91109a325a252d097227e07cc7f544439c3a2ce216bc0070016562416b8415882a214c4238bba882b5d5c5dc43f190a6211c68543e996a6214c5a742d7800e562428f800a844720e41118d6f109e36c2111c8550fd5083682d90ad043245c20e6c1cd109e216457341cd956a213455f41938326))) (q (ReplayFast.packedGroup 6 0x19c0258007046a09e40338007009608d429093232b79012e033800700c2148406d811f24aa012c0b0820d040e05da106c4d90e79081e492817f080a00e410381070f7a4dfa103c92502fe10144ee830914bd036e033800700c205fc06d811f11be56f492a85cf0bba05842aa81e90bbe2354996416180ce001c08f85210645047e03380070a421adc0338007049605fc4ee85cf0bba353206dc067000e012e1e98601079d0096b0e8df8800f009400380db04f1001e0258007004a019cadb95b50c5a18c406d81612fc6047c1f5977b05ba28e441a416180ce001c012805b24aa081cada40db80ce001c01295b70c5a036a025c067000e009411195b6800f001c0128161041a012c033926b047e1d143e483cb26460f042428884809700940b0823f041a019c1e587570096047a106c067041a090c11f802504f2001c3a287252c7e4c8c1e08383090a2214abe424d8b9e108a121c20d004a09f2106c23f26260094033817f000e083446e851f2c02047c594420d847e4c4c0b0802500ce001c1d1804b2882047c21b851f041908fe0b0802500ce05fc003862d2b7e069c00e823f2b0e565c12187c9079607a43089548848705dc28f837d1c1d08fe01280670c5a069c00e95bf000e05fc1218713057e08fc1a2424380ce0094adf800704861c349bf827b2742329a121c02500ce18b40d3801d2b7e001c336816102fe1b641d1823f86322a620b0c06702fe001c11f903d000e08fc34786990d2a05840128067048655fcbda960924aa069c0f4862d0ca1090e003823f0d3200940339609266e068a11fc02504fa001c012816100ce090c11f851f2b7e4cdc35c423f804a001cb008161023e0fa20b0c02500ce001c0b086992c12069c111c62d064505860128067000e05fc9a583232bce1f9c336862d0db22dbc17181a72fea1d8c00e9098804b019c0128237262608cc0bf800702c2203c08486972c110586012816100ce08dc11983fc82c3019c0128237262605fc0b0805b101d0586012827700ce08dc0b08007047e1a8cabf848d090e1134126874d11f2088c1d58888849b1594033423f804a09dc033823702c2001cabf864b0e9a08fc2468487089a0e7211fc02502c2001cabf82770c961d344428067062236e4b0481a8804b0584102806702fe001c01288fd2afe0b840f4862300b600e49dc97070ac208fc0bb83bb06ba5cf439e937104ea0b94091858511ad08fe0b080072afe019c0bf802511fa0b840f4823f04990b863fd823f0d7109360038c8304990b7e16f82e08c471ab4708454d8a52311211fc6c926261352012c06702c2009411f805b07d61adc3c693b906120b3a11fc05b2ba2081e9bf93b8804b058403380070c4608fc39e864d2afe121c0f48207004a5cf4baf85cb0b0238242a684e7136a1ddc6fe42078c4608fc98982068c9b11dc11f464b82c24be2311c6c9047d147eabf81e8847f001c0b0957f03d20934931416180ce05fc00381610e1a4c4c11f851f02c2019c0bf80070e1a4c4c46e423f800e058438687250c0a019c11f838110f517ee4f68bb682c3001c033862b08a618140bf81612626523228fc4d507950586302866d02c1130624384ee873b23e41ce82230756362218cc3192fe910de0bf862b0c0a193432d424d80ce2fa43f382e5049a0fac35b944323721ae44e0852903d2016c9b8424d8fce2fa403380070cda09340b0934b107a530435c87992ba607a20cac1951ac5108e2ec86a486471f648dc430980b6158c447420780ce05fc26a8006832b10dc26384bd1ab90586316817f0dae0652049c5270a664712033c0070126058436486c70612019c34b8c0a80cf024c0b086c70d920c24be280070e221c34a988063146a1134044800d29d202f456e87130aaa019cb008ad30d8219b495893092a02505426082068613024c00381610e1a1c4c2aa80670d9258041048b2884f70c64b33416186460584141827a82c3024c0b08af1000d09ee19181611052177a0b0c323000e55fc0b089c10d720a0c0334161800e55fc191809304f60584033869d0d0656b437f8b3a82c3001c191827b26961e34abf87e7012619b431292370abe147c36c84070c4602240b093a70bf60c24211864a8c475804abf868304120154bd680390ec1147e0038093064609ec31186250c0a55fc33686d701f2147c02a88c900721d842d98c048a3f192c28f4623aafe121ca8784eb0c461b5c02a86828d3b0c8c003957f04f6019c32587e7012619b436b86d301f23442341d6010412324c6488859191909ee341827a8c9729ac53b885914e90e8e1d1864b2a5623ca325c8db170517ee3e587d31e92208a103c20721ed12062d481430b0d082e105848110a65d92240cb8310aa2ee2191c323106e09f2191c093000e12042fd864b0aaa1a7424683d306461bcc9dc80390f26006c184881e8de70154931469dab2e1bfc03386f28c9717ec2408007012619b43f397c90b4a2ec4411957f08aa0f4c2d9864b2b2e1bfc0338cd28c971f2c19186ff00ce56422fdc5fb0902024c00395970dfe15540338e0f07060f4c18e95908bf7120404980070c9617ec37f8067167517ee3c6866d1c2a17ec91b464b8cda184434e92f90f1a319c2fdc55f245d129e8558f7f0a0242d2240c007090e001c04988370902129ca87855500ce192c64a8c9310a6) (q (ReplayFast.packedGroup 6 0x585c3f28351077625d2232c58f035600742328aeb15b62aa452b96170fca31aa232c01d1452163c2a385b512ea486cb5b89fe87bf1ea488e4023835628ba00ac0150046250a089c5e70baa06ac00a85e30bd6008c2ee811307be119457789439322027a232c01d01f200541ee802310922bac95b809e87bf17742f585e70baa178c08981ab003a03e41ef83dd15ca2b64574822515c6267495b8ad315922b5c25c8942876f0c4414d41abac3a11941db81aa88cb03e442f974f0b361f9c41285e30baa587435080f90bce17ac1ee85d529aa47fc94c8962876f294cbe48be910c2178c2ea95890d42121c23243b38b365d1a1d7c3af07660edc89f43afa1f60ebc877499181f20f7495b401da47200724b2c41d1de100764b2801d14e228124b2d1ef003a251418f900e928b406c4f440278ac649b4167401d81f25ed400e856312ca03e4a258027035706ac50242099322606484681f5223d06aec088a1c816f0ed440f4027802a009c2f58829287500769378c3d1446007401180b726ca1774b1681ab13e6178c2ea81e50d3e5ed43818a0904fe0e644a28209210207d48834a2393e609945114a359a7234cc1f18d34942b169ca2381570bce5a44a5349ef8b5203a446192f7063a320c01c887a93db1fcc0a394cf06960e345c049b3ad2e26ca4eec98311f6506a4e9c0f50b46155cb23831d2d2a51a41ed81352f165a1a4e6c6551e45271e0a097cb01f257ea4dfc9d129ad26f608282c2936702741dc47039e060c7c07492f70ac61c0caf188588ca3454432849af835e41724d4c86f0d3259724d2c6a70906584a4d0c1fb03de42bc85a87a9212d2646c0c81ed03f6436a21ec431087a14e2113c2271322408c0fa8fcc932307c40fe90da931305c44f2421da0e206c4784421984323e9410e8f1e8433088410c8f208def1bb437b91a891af38cc77f92491d05065646b8194930f07d4790411b8236292c0fa978c930b57b428c46ff87d226942c286ff0d3d25f628c808d2bda079ca7286cf2e8923964728c288fdf152483a466b8fde19aa4b7cc1b172231545db496b8b363d3c9e884e892d34b44553492192422ef24b1d76923ce52224b0c63d1b25222e78d888a92a7051c1a4488b83365932069c0bf17dd034606980d1111503ae0759246911b0bec036818f01023b3c74a888d2cb656f47324951a0aa3a8c0e38fb6923f397472885011bad237e15c80c70565213642688de870f0e1ca564907920e31944838ceb06d2345a290c1af1d190e1e48f8521070d251e80e914b038e3c3a09cc5270a6a04e22c6c58d0e1124b62c5815c925702ac63d490da9fa2c82075c0eb13062432494cd5318ca02fc6a4492181562e7a48bc4cb1fad23ce58688f3177524464798b0c921b5a5c8f548b190a622c2484c81f22f9241e4838c5706ce338a483c3651a6d241657f8b0302162c0247ec8011e250ba6174968091f335444238d5291bf237c69648f382de2c9a472c0ab1825237e4268d2a8eef2c4c05f8b5c81df03bc2ab877705720ad415190e691b7006461c40ed81da04c401dc03d00760ae246bd27516f523560c193669193232442488531ab123266ab8d5a909b2d9442688531a610b0e999813111920064b5295e30ba60b0a1a2c37f0689232609a856100fe004401e96a49163133431c8e68915326745bf489f8af24b021cec38f073920e641c8208911f285c8a1439d95860e7475d48379862314a26ac85d09a9117e22f94388947010c25144d98c3a20da041c27701050c0618084d8890313f424045f383a217ca444c48d18991e3e297878e90f753dc72748599d82481a048c091096520de36e8c2e905302d407c944c8fef1fdca414707909a1c1a003c0072201207e4228006826f158409b481d898e2dea146c85d0fce468414647d382e21f4a407c53d02b91fee586817317111f6631f8b3a8fa705cc5e247c9972e01b459f42018d0e08023b1c78d0642218c94087630ac61ef6074946a8ec7004c00a94448ec341347d681c71d311cf6426873c83b7218cab081da8a9b04fc2a646238c461adc07c47578d0e587a3a6c2f90f120d6413587b68e8b0bf4597473d8b1e5adc26294e28e1f465c5bf431790d60c5a2a6c3670509020e364838119d221ac36493530702020c6a685770a991c361c08f870d9233a237fc66d2ef9012604680488de7149409d977f241d1ade36b86b68db3212c05f46ada0f606c478a469d908e02fa341c56f16b519460c7903e826f0c4c08380ed00f204da326c2fb16b111be22b84030976258449e846e8c9705b458d462d8446212c1034623872635321f0c7590b260f8417495328bbf5b0cad2881c8aab03d40ae451f8d0e1a2c63d44e1813e148c044853123f9005e00b801d21c9005e8728017001a006c02b86e089b304544c382fb1a4110de488820c88470a4c8dd43fd8ba254ea0cfc19f170d0fa627b91048777486c106439daae254821aec5ad1af90d160a48f7c86471d640ae431982ba09ee13d9748861339c458542e595f205b458942e185c20afc5e742e182da2c2215fc16d164509eeb2184830d4d092e2708acf0e1e421a121c16d164d08fe4c38bd484472c9c0b68b0c841b164c9d84207961605b45924177972a01b458541619a062bca08fcc51161d036e6288b1c80cf013c472404b89962df2005c00b000f) (ReplayFast.packedGroup 6 0x1b82614c17315fd207640e8b828097309c0258990984f2e0c2658b848097309c60f95ef0096359260fcc1f1709309e5db8d632bde307a612ca532ec1307e5c184c516fd2fee117822d2f052f962128bfb03b22f9260ec68711e5306e1388b228eff1f9c1cb968b0efe4b9c34d8dfe84af0b6c12b4c138e521c949bf4ab78d922ada55dcb0b27e25d7c5e4495192a2519a07bc6c9157503ce07984f701ee1b840318ada97eb2fd40ae4c0b8fda254a602c67903cd300e39287290fad2fbe40f8e4297d7121c92e4be383b257b413f907e97bf21b42cf40e58496043c8fe80e501e60224902806300512f6e05a85ea97af060c0be80e906420ac244fc6b52c0e227a5e9c81f22852f3e01c80411dca04647ca4bcb839642ea5e2c89d2a312ed640f90b684ab4f8c12a4bb1a1e6384483f9101105a48325d3d2bb2c561834a1583eb28092976495928912563094be18a1581c2220a495cba714ba31c44958c8110f24ca48f780e928060c7497b89bd250600e452643b9813a0ee2495cba718e221842d88ba7108a31c497b8039063a03a44e98a5d2e161c0cb7a892b137a28525d3cba72f862c8a5d3cb23073603849448882973f05b463a4b9b80022e6c0f681eb1bc52e6e70881f11bb92e66b42808d0a312e3e601835118592e366d883511aa50ede0a38143076d2e0602081532496148a5b8c8732ba92bbe9ab8aee96df0a441594b4b97b6328c17f8cd4966f05dc59e4b1fa27e1ea48bb4ae1963e2b848894b1f83da07ec8674aefa3ae1a82576c2a90e012bae38082af29250f7e1ef8aeb03ea5a9cb1490e895d7422c83e87a921092ba616e86e095cb0abc30a95e302612b8e173922d05463b02472d193217607d48ab40ab91ca2b8c05594ed1b592b8e63d816f1b2d2b860fa908495bb0b7404f47018b52055cabf84210c2a4e221b8c37106224a543808bea9367023420c96088f23207c8c142ef82aa3e2a088c79102220bba00ac015136503ae00a80ea9117005444540ad802a02b2058c01501610d1600a83448bbf00542ef4083802a020a4e2c0151389103600a840c89ab005426a43b9802a0ee20cdc0150335042600a8108891300542444adb802a41b2370c0150dc1147600a851c95b30054a464ad7802a53ea166c01505991dfe00a877e95ab0054a11494f802a253a569c0151a351e3e00a878e936300544d84acf802a37c2564c015257d0e4600a8390958b00546704ac1802a353255fc01527052aee00a9556957300547974505802a1412149c01505252ade00a903a9563005458f4aa9802a2e3a460c0151181237600a88dc954b005493e43f3802a0fca073c01501cd2a6600a97ce951b00549b64a89802a5caa543c01529f12a1600a8ab6950700547b34a7d802a48f253dc0152545227600a889c94f300549ea40f7802a03da53bc01524f5044600a811094eb00548f84a71802a4b5a536c015288d1b3600a86cc94c70054a224a5f802a4e2a4d6c0151359296600a929694af005491f4a53802a4c22528c0152561068600a81a0949b00548f54a4b802a47ca2f6c0150bd900a600a802894930eac770463d97ae303431e8bde92c325846d9863f1b21258631d8960948b0a8c1a14a4383da5c621efd11307be43ba3d7c5d70f5d28f673b8fa503763ef2514ca2f008228a2517c1fd145e3b540d78e9e945f071c0d89050945300545148a2f03763fcc0fa96d71f7928be00a8fb303ea5b5c7d24a29802a3a1c0fa96d71ced288e73d8ecd03e207f475396012db1287682e907103ea52dc8184a09941240640f890ce941307f40fa8fc4940b28140e49384940b3eac0de8fea935f44f44d78ffe93e727cc31e863b1b1527fe8d2906f037a451a4f9d6371b59251e4a389f30392072c76d49f3a6c23fda1d3c9f31ffe0e9c87c49f393e607dc0fe911293e740640fd8fd893d307b473b48ff91fe507245cd005204207ec7ef43dd86720f220a7c3dd0a31017e00a853100be053c45c802893235a845c14951a3b21e3444149458a5e492a488c09b013a108a405d0df1f0214048624423802a108a290c951101606ec290480b9db606c47fb42cf90fa0f4ca57801510fa0f4c3c6880b059e5a5458f480b932221f41e9900f23de251440583511221264643e83d3201e47bcab5878d10fa264438c82ce93230054b4a955690172d3c1be83c106aa251440586550abe4f024a2c3c50015202e405888d949a309a405c80b06a2345c656888d1a81202e6978cd7111a36322fdc1c71d65147e28f85fa8ad724fc90d856b1015245601980dc91570dac48a88aa91f3232447c8d54928737a42c3492b9256321a2fdcc890d1231f22f5c5fb2b4217ac2628b9c8bd756845cc45e78f3205fc0c18395021e0bc22f1c7f32879177696585ba8bab207c66844658d0e42421eec3c5044d0f6e3f6943c87770d44660424b8b3a545a112c5cf2a9906ae2bb9524822700540c094c481f31fb4bbf4023994a45f200ecaa703162b044434015803a0054b228a1c803b007400a83db2c8e16c44a2401daf260056bda80150356178c2ea8acf0d3e092ca69401583560054011801d15ca08942f385d50f0203e42f185dd2f6a264434f980d09a25942011cae901f20f74343868b15c64adc56b40158bc617540d580150d3e008c089801d2f6a603450484b908ca1a1c5758adb1552)))) (q (q (ReplayFast.packedGroup 6 0x1e7c1e392e2901b1a8c0a992fe8c6336e43188487091a1122032c117286a518c032410da09e05a408681a88f43072c753479f845609dc1e283c710da15b43b5859702fe52a4892947a8b2f23cc6008a8a86df427c89e81f12afe3fc20a7c86d048e053c069859700920dbc2524597848e034c1e083e508c3203413e43e590820f9441f424790da48942948527079e49749e9859d01a613a412385190d46524c8dc860d2855091e2cb92f1048e0914230414f85e63e8c436814e8c4b435c8bf81f1203d165eaf68147021115a63448687174512fe63a9158896f13dc2cb8c86885b2274125436f8d460dbc24d414f85e6053c06986a30b3648941e6896b0a4a149c10b836f096e08e445e436f8d4650ac3069780842f16042c18b8102ad053e17980d30f3a053c9e983cd0cbe08b417687ad044d053e1798217029d0cee4e4836e842f167491282170799053e069879d044e5eccb0487ad0f4e167491293d328ee4974aac85270a5613a4ac5932d05da053c19d83fb9e7a07d40fe8fca8677255c8e486b514ee18948f0414fa7f2515c478811d029e0fec8b2414f9186305a069c497110201b41e683d304ee1674912925d0e621cac0698217094a053c3d682ed9412234a10bc10906761bca069c88100da0f4c24b827724ba1cc4395960918e25efc05e86ab2ede12fc3ad84212dee223c2e781a701a6380462781f511de3d5c10b905081a72204912852b00da0f4c24b82770b3a497439896090842173c0d385292f66010c526815705460bb43ad9669097e515cbb78c710f3a16c45ec842d060e30f417e80d3178510b6b34976f110201b41e992250a56125c13b859d24ba582421085cf034e14a4bd98043149a055c15182ed17b21d6c25c84bf2a125efc63887a080db220492e84b92cd212fcbb795090d565efc6388569092e05743d0842d0d021cac391806d0f3e5e045cb479f892e59a425f85692f7e5dbc44086ab24ba12e4638950902ba1e8421686810e561c8c0368711244a14a4a458a612e5210d45b580bd168e0d4441c406d82ba542431f806d1e1a1d643cf406d82ba01b41b68b0107f6115c2018591126d1e7ea2b8ef71dc63b0ca8e81f715da3a12216c497110212fcb34856918e25efcbb7950924ba12e40ae87a10d56515c410842d0f3e2414586951d00da3be2482c63f0eb223f403689048f3f125c44084bf0ad231c4bdf976f2cd21aaca84925d097205743d0842d10422e5c3ac918106a2522c5b5442d904210b45cb868b171510b641085b1085a2c045d1806d11f910b631f84f30d162c345d68b2700da042c07d80bf0f3e10b23d0c4f30b622bd45988b3516662c3c1f1859101f602fc3d086810d16208459f47a18806115c237c9370f4211ba2b4c8810b3a489492e85290ad2220491285292cd2167424b82ab0f3a5d0450b9311055a4f942c2814503ce5cec28c4a178f3628ea447c88f142e44f43d29140990f2724bbf927703c132061158c3098ff007c008809e98fb158cb894c7b83923ecc63cc1f51f4931d663a81f503e2403263acfc103fa42f2637c03929c131ae6d2898481f316a407c882497ef4a9439b4ba1949a055a084c157008222fa049d3f10b02218c3638dc7095e024c0844ae58f52455a4d8c45d0bd90ec61d8881e92c358249dc47518bd21d42088cf1b022125564b08cdc929b23544d846b99c1e1ae249ec2ab15c91c3613b870c8fdb05fc3f640ef864203ba341c3db2b3512860c1874b0bd911be2d6846e881b1b242504109881a04220cdc17f033515be1f1893d12aa601c8d943fb82ba2c041f18afe81a7034c5fb40a397562c940518b52802f21a4aac815d129a1674125935b18e231ac06793cd002e2bfc1828c6f172e212ca7a8682802f253424b8c7118d6005c1fd81d517450fee2ce935b16020c1412580cf109653d42b78b5c802f25342ce85bd0a5647f405093cd26b6005c24b824b008255641fd94d918e231ac067967307c625549ac953718de2eb4425836d1df9253624b93cd0b3a4804a6c95590b3a16f429591fd0142057412580cf172a2e844a68baa98e3167424b88812f46562a637c49703a931ae24b8c6b03aa2e22635c59d24022e1c9e68b7b028231ac636d68702b931ae24b8b7d1e965d3c5bf4bd5819e092a180cea51cf108fe11f82f506022f520f7c00103de07b40fa8e1883df38440f78e38980f06cc74c43018602301a633c077007200a2632caf3017a2f2442583531ec9318e034802898af4dbc91085d12c1d3156394925c98a706fc78f4c4f9daa07d47534c4dacde2bf2252c4a5189a3ef40fe90a0989b07c40fa8ff29897312c5c4834d16f1312e1a98c4986a22da21c2c385252931166228ddd1bda07ec6f14c45988a07dc0fe8e18988b38e40fc8e1098874c5c0008e3903e6378a620cdcb1be649c471a48fd9a3a310447e8f1698831ffc4018f14987b1eb43d382fd060e588c8cf48dba3b6236caa0475194b21d4261cc0f101c600a2619c0cd064930c67698a05186228bc0df81d31f510a461488324986328bc7698e7b037a39d2617cc31186630bc73c4c3383f207ec73e4c319d8a3a1c0fb8ee4985f07f475e4c2d86422b5a615d069201a06c477948e38cd2021ca9a47ed81120184014412d8fda49e2092c125025a238a12cc8631589095e12b825885e31e6417848299052) (q (ReplayFast.packedGroup 6 0x18eca6f81110c4208bc9b794f705460af48a28f5713f21a2215ec1bd20d2412479982bd0d13056c5e14637a27e06f482f46218b4e05f448885692ad64244151829b003229b22b4ca4529ed124e0c29177233a1c2c8d5835113464b6cab588e71f3e07fc15194cc888b0f1403c8aeb02fa09dc222891110da3074b80444595d609dc1e38c17092615a4222449382fa0d145fd8047007a046a222c86d2e010ad617d89f883e7079c2e885e10039031e03c80c7078e06ee49e80ed110e182c9348199878e24f407688870ba601941e28ae315d603a4b7a810d814e0ad2063c86d02fa55f40218344814f1eac1614079821a031c439886d00f208bc118806504ee08141e283c72f0606ec46988f30d0e066404080a7007201ec0f9930e814f029c7f981b320a107ce2af84450f7e395402c41998736064c51783511fe606647d941bb818e01e40c083c705d631bc2b1836b0f790436063886d00f208bc0c083c5078e0434bc1957d077204148e740c780f207cc436822f0462060413b83c5078e097c422809d2f0606ec063806b0926197c03f80b30c2e2cf4598854b16762cd4b718b61127207f4809449386d655f2063c1bb00f208bc1e2978303e60274046886d030201941e3849300ca01e40c0822f011a07cc04e84ed10da0f1c1e297830376169c5268a6d018e12fca7344ed8a6214b427e8c62818f0274046818108be031c014849389261396293852b00d112fe0a393fc89272ae4abe41bb83e621b403c822f0462019413b8205078a0f1c0dd8493140a26bc9fd84e489270f1c1e2820504ee019403c8231045e21b40f981bb2f06124c25f81fd228e41449fd81b3261d12fe7f78ff51fe63fb479393fb02b6064436e892b11a5124e1e383c5040a09dc0328079046208bc43681f30376124c0fe81c9035e4c3c9fd906e89270f1c1e2820504ee019403c8231045e21b40f981bb013a0604249936f17e6188446983b9097e02cc3b681bd09da3eba310d7830b4e09dc05384bf261e1a1c46188f289275e0c2d38493014e12fca6f807b060e0bf4b4e8af8897f0ee4059876d09da197c8094493ad26234a0ddc08d0302064c6188a2f0cbe2fcc9b781bb11a60dae3b683b883775e0c0dd8fef1bbe3fcc7f68f2708f21a1c0ad85f5164d06ee1939783013a0e6c0cc87611f5e376473a8fb31e3e056c2208479023a1a1c55c85f517a106660dd8e7f1d12397c0ad82c10c42014c0cc891306d507ce03c806504ee0f141e381f3117e5bf40208c310cbe2fcc4c1936f05a250da175cc6f117d07ce4368079078a0f1c086c22f117e31bc0864191a61e26bc0fe8ff0814f06f40e48fb30dba3ed203cc86d0bf601941e283c700f2029c0c8810d038f12940478081088a0bb450281bd18f506461e380650bf601e41e280a704ee0974b4a83b90eda1b5c276413998ea18da06fcf2d114a07f408b40a784ee0224963808f014e31bc09880df2d2a29e405691e909d9023e04784a4814f55f44f5891080f30f1c252806504ee13ac249807928364b1c05a8c6f2afa023e0c98a2f101a28f40dd81f51f6501e6b0483c7094a01941e2978300f255f49dc81c7032607d40fe8a3c80f35824bd983c7094a019413b8205078a31bc04f8a4d010a023c0538079215207cc7fc4079af0604e4794815b00f104e60f98f372056056c0d7892b0d1230da053c4bf1e5a400482f815b035e0b0402988d90321023e08a83c7094a019410283c5073631d404781f103fa40cc0d78714811f0f1463a83c718de027c04296092f662934bc184a500ca09dc102839b022e056c03c8fb31f8e0b04029832b1156029a03cd2ff0a3d019613b83c7045608dc11a806510da04e403c82eb18de027c04796ff289222462f585fb912217ec0fa81fd1f8517ee86481f120290bae03c92f700f20f1c49e80ed110e173c1754079827221b4032823504ee0f141e385fb2f06234c575856915d623ccabe85532c12108491d85cf00f206a41a8883986e255aa2fdc13910da019411a822b04ee0f141e384a511a652c4bc1957d038e1a242b4887329be0c1c58041c7897e071c45e81f10bf504e64368065046a08ac13b83c5078e15b409c84a5107252c446997832afa23cc2cb8687038f23c40e3900091a75e0cb80483990724bda09cc23714aa0f142b6886d00ca08ac13b83c724460b5c469893d01da221c2e7813905d71434ae085611d820a8c1754139846a08dc09c94352c6a50fcb6784ed0355234e0bf855311a6010ca5448d3aafa5c0447985970d0e01e241cc17f107122f608b815b101a0474579480d9cee07d47434117930e3cb2086d7832af901e68bb8ee503a644fa032c065046a09dc1e283c72afe01e43518db9103621e44098b71021a2034442957d18de045c291480d9b7252c440692ec80f309dc03c840b90c21daa03cc40b046a55fc03283c5078e043403c8885117a21b4abe48bda5ee01e6a5880790a19102e0bf827724d6181496e8b71081620e6a58805b07711e7e0ad8b2088171234243848f02fe35dc296840b2ff60274526463182aa205c4098c0b05665a0c5c0407980f20f1c3b6817f04ee0ee4351881b149a20340ab40658f3e05fc13b83c710721db4032926b16e2571c35192850136295a032c3c70eda15840bf82770c62019497683b9101920e62868838907f184402388869073) (ReplayFast.packedGroup 6 0x23bc0bb97ef018e55ac47981d90eb20d4485a40e782fa010c97b957d018f5e0c488941a816b4d1c06395e30b9e17bc30a95b7016a0ad407390a1212e40a485190a5141a03b2073d22302f2039c89e913f226e412c89d91392282199c30f83d508da107409184011f120a8c1738baf2245048e493892f12da26544c7868d0eaa1902073c1f5229a451410d832b168502d6af185cf2b6e18542e880e7056a048c05a902b216a06f40cb40b5816a415c830906304361ea45a940b5837a2cf459482150169048e91188e522da458c50e917b22ee42bc160821508da2ca45a9922322c60c1c0a2957522520a8c96d8f9281cf578c2e795b70c2a1744073812311ca287419582c1042a2ca40968307056a051666f8ae317c104b6676837119c9048e0fa812303ea41a483c907706561ea410d82b519d9048e0de8b3d16521ea410a919481cf578c2e795b70c2a039c86790332daa06f459e40e7abc6173cadb86150ba2039c4728a1d21a2434c10f80ed90062d52073c0e7206a430486e81bd043e2ca2073c7a910062f02063d223030a11340638e8301ce03b40918eb31d5a10743ad8eb70f52200c6c94123a44607d47798f111df2086c20e875b19fe1ea478940ed818e488c2268edd1d523b9c524821b19fe1ea43ad8ee881cf313c76640c99d3e3a5c0fa8e8e818f3c2477181f51d6102d68ae8ae5226d01965e2956a80c758242ce8ba080bb007413e402b897217ac8ed896e803b21b402e8277078a007425c802b00c617ac0328a19122101962628a0f122101761e2801d005609dc02e4063816a5f2c0b48583136d01760ac8a5d143e234c4888bda805721b400e8277078e00acabe969508860dac5988b3b099a2ce2015c3c70056018c02e893d0ac603b447f888680bb018c015805d15d6488c00e84b900ca09dc1e283c711e655fc21086870ba2174c3058615018e03242f5896f080e2af2064c0430356169c310936f29ee051cb0240c7a45a5452031c02b00ba2bac1e3806311e6537cabf84210d0e18ec305917722920d4441c95ca80c70664015405d95d605f40328277078e21141cd97011a52219c07496f5124226f41dc402b90c2219c015403b80b24ee2015c03b00ca09dc1e3805d00c65b74939802b2dea5c04a6f95cb0c760642031c05d04ee00ec03283c700c634a407495b905860324b52407981d231bc2d3887a80bb00ec0328277078e0ae402e80e900c75c04479956b0d0e0d44284405d878e0ae413b803b00ca5b7402e970111e6537cae580f50d0e0c8c8a7405d878e017201dc03b00c609dc1e38079018e4c140ff40c793a618ba03cc3c704ee1a8c3d7836b03ae169c03283c50ac649a432393f30ce619c4337825d258e039a031c03b078e205c02ec0e9057100ee13b803b040600ec0eb8605003a12e40328277078a0f1c2d3975500ba21cc40b88130d26114cacb849f29be18a403180790572038c55380f1245a06740d0844b0a62051423d40798b4e051c23f848d2596112a031c2dd088e560c12e8bcd29ee525409194f100c6572c7148dc902b6125458e40639bde38b40d78df680bb2bc495386730cde09744a993c9032500ee13b801d00ca0f141e388670a865c0425c94df0c763b4c16e808100ba00ec47983510b2e55ac118814728ce1fcc4a2403b8b4e205c34d86930076051c096848d0a4a14b4224403b902e2f3446f82b3057200ec31882950341017635189e305a20c1c5e6836e803b019413b83c5078e01e406380632afe00742eb860d00ba21cc43c869b178a537cabe97010c763b4c16e803b013d017603c801d0c1e175cabf8063018e019413b83c5078e1a8c48885a710da23ccabe854306a255aca7b847f090e026c61c88d700ba02042248525097d00761e281bb00f209dc15e869f0cde254c032923504ba1a8c2d38c692afe031c1e38487258e064c43f86a70b7618bc916801c857b06ec15e80792afe018c063806504ee0f141e3887310f2205c60588d52942537cabe97012ad618ec1b78a81135e06bc805832b1f8906ee03c8063018e09dc1e2822f17f619cc6c1869f0b4e21cc43c881329be234cabe9245090e18ec0dd94f6857b01e4abf8277078e010404e86a3102e0ae2031c0790c0a108403142038d4621ccb6841938f5e1a8c488957d11e655ac1a8819280c7080c03c81d7018e019413b83c5057a1ebc3b586a315e2573c48895ef0136121c246809d04ba1f3405c972100c6112a15ec20304ee01e41e283c710e6205c22996d10c4e026c04e888b0c620ae2101c07904ee19cc43092a683af09dc44992af10e61daa063c3c718de01e4063806504ee075c35185a71a5203a443d41ff81d2575a0ebc3c5169a27ba0ddce531701044671381971c7d031e641883f026101e603c83c7037601e40638065078a0f1c422844510da05f402194a104ee097c0888aeb2e0223cc0ff870b1346239c0eb41ffae02488c31a863b13fe537cbdc803d15b9075e0c281ff0406075c1a8956b056b551c2b4411195d605f413b825f1222026c91d970111e6010c21085d3057a04448bb91490e160d4417d89ab2ad625ec1b887ef16c504462d3817d1222061431d863729be0d44088956b0c4253dc0eb82a303fe23ac4bd87ef056a2d8a15ed2230842174c2e8875b00862bac0be891111e609dcb80923b0136169c233825f0926))) (q (ReplayFast.packedGroup 6 0x15fc2b99250837b13ec27b852d0a5e1c4c1878729042a18cc55f8780816b13e441f80b5054613e2088c32d146902d605a857f0afa0d2c1a3822d268d02d610c8001048e0abc05a81f5008e085c713923b1c6a06f42978525055e1f6c08841bd83a606f46dd850d1be502d62978525042e48ec3ed857d0ae6209c10c800109ee388c3d18e391cb20cb46ad83530ffe34ec05a8e5a848f085cc054219808605f46de808d26de5ccc2e895e309d9085e2b9857f2be5011e911804683df546c5c4418b81d208fa02ec60b0315011e27c804700ba14b4292923b089e03a456e405d89f248ec292821709be0aa42b9821902fa026c15180e90afa0abc41381ef00ba011c26e84fd0a5a14bc298844f080a177c0f991fd1a9e329a02ec283268e017430441ef842e137426f817d0afe15f429685310a4a07bc1a5923b089e1014141805d23fa048c5f74219890e085e29685250896579422441eb903e46220d3c01d001505de7f084550df23e9a004d7b3001205dc1e083c7034e010444e88bf03d61a8c395925d042e0a7c1a14217801607de18e812283d705dc0f48008834f05dc00481a703d30f042b641a7801205dc1e086a304ee580499c800902ee0f1c351872b24ba002c3cd8c7f2afe0c740d3831f14765e4c09141a786223c920bbc1a7001205dc094896082ef069c0aa815302ee042400483c3034e55fc0d097b3113905de0d3815502a60024988831d053e0c7c188957f079e58345cd875d1fc205dc005960903d20e0cabe41e983d21814a4986a483d307ac7d388b503a2072c0d18fb91f9e3f7c1b9832d0f4a2dda0bbc009034e0554abf91ef048e07dc1e793d328ee16fcb068311042e1c8c59e81e902ee07aa10bc1f7079e58341238db92da258247d381a91d222cf20fbc88110f21a8a0f5c30103ee08620d3c1a7248a4c2c0d392450d463064b0041a780120c744b081a683af335c1a88cac834f31fc004957f17360c7418f81d70c1a069c3cd86a314761a94bc985a30eba06840a39669043d069e0eb97b3001255fc5cd831d063e069c40b88152a321df40f58fe129be2c1c2d98853042e11543888b08842f214c26a8b0883d716a412393d30b7e085c7368c0d182a308425c889e83af582400483112afe069c15b81eb0b5254640eb8bff2722208a0f5c2b7063a0c44126879b03520a6c3518af5116a4a7c3909526834f55fc00fc1eb034e007c08c821993d239e20f5c21903d604649cb41eb9d4a07ac75442199ee6046473e41a783ee07c47bd401f9ee207b47b740098012007ca4986a282bf0f2400e83cc803f21ac00f402ba83e057200fc01f0b3a564a00fd57f04321e6c126960900120ae41e99089180609dc0d383cd2c1201040a98155013e007c159925114fe4ee4015815502a649449dc815e8433582400485a92576208c3f4894d2afe0ae44b482b3008203a4bc783d3079a01ec39282e30056057eabe94df1da61e943d68ed880571484abe40098432205c1e982190b5200240ab81430afe4c2c40b88150a46010c2cf96a48013086440b83cd2c1a18340af88150b5201040a982af001219c4347875d1cda2fbc00081f1283600aca248de880131f7c15780410432205c1e6960d102a16a430680090d4209dc39596090a4613847a785250a5a13dc5f78001042a11240f8807f01d20a9c6f38ddf1bd636dcaa78be52afa0c1ca6f42198c1a1e6c35186a50ce619bc10c804102aa4f9c7a6887d042a148a10cc60d0d4a19cc10c97412f260ad415ed57f03410ad630686a504325d04337867113a65e4c92081472ab2087e091800a843319b433986a3049a21f48f7851307a6422413b872b2c1255fca0081a7153a1af4a98821f0a6e4ea410c421fa3de1f74bb9852b043302048fe82192afa265c0e481cb14450866040957d0a42235c75085b304322d3a10ac5250a5e2fbc00087dd03da07c4392957f1bb904c60dd820504fe2e1409883a317121d5c351821520fe3aec624421597122e0c2c78b17194e0cdca308b688263085410f820504fe06ec84681bb040a09fc6538b1714020a540a38b6906ce42041cc80e9264e0c4c41981310ac231bc0258bdd149a185c84142958b52296a10fc141040a09fc0dd908d0b52280497e80f1113a00043f388332ef2012c841421590b6082a0ddc26304ca2e120d0c86b003a068410f88170d46121c22a848d27e619bc3b581bb0c8e2e6c5c08295056a18bcb0988fb2392085215ac1a1043e007440b93f30cde2e6c0dd8b81052a1a8c24384550c8e21fc3e282159f4e0854b804295902e1a8c24681bb3006219c31742158dfa1b9c10a421f803a075c0d0886b03762e6c1e482b9105a2e0210aca31042a43f210dc1bb0eba54343508813249508560f88fdc8407537cb80863b2af9075e435801d03420c7418f886d29be5c04abe863b1f4e102c22941bb9036123c35141a1803a14620ccc1990cc1067628f8c1702de34f20a5c39d02950666b74863d02de32f44f98cd4832f022404d96fe83275c0447984652ad5007600e886b04f90646275889082f33d843cf915a828b5a541dc412d91e655acb8094df2d6e151c4ea897b20e9048e54588f281db05240588a7481cf440c59340b5803a0f141e3805d0db62204394871d0e5e1ccc43b887d016a4d1c03580e7244611340be80430eb60ad403592f72a5a) (q (ReplayFast.packedGroup 6 0x5a2460c965515f22c2c0ae8b09053e1e243ac94f71d3a069a041c5b100560e0407f8b0d01061fcc60c8f03028e0d2458484151616057c34382f3025a05743ac8af505d2201a096c0ff161a1a1c0a387f30b464904084845b08f211fc58184c522dd020e2d88159005603fc5868afb04022c2c2a38217048e05740418b090e7a3304581812d160258442668afe848f080458582170a8e03fc58687e50b1e00ac279820d0eb2272c4ea896712f625742da8795097211a4580870d16121cf49708b032c222bfa100c02b070203fc58689df0f1a219ca258477107a2b045818b090aee1cf43b9880e834f169c5804161841a0572015c9df02c200ac0d382b515f9069e01581a724722c1a0d3c0ff161a069c57d834f15ee0d64015816110a20804431915f072a2be457b802b034e2bec07f8b0d10a205841008863069e2bd40c795ff20c9080607f8b0d15f60d3c57b839b24be2f8a0d3c39d02c100ae0b08b0b00562bf4a838b070a8e541c583838301fe2c344ef8aa5073a24444358afb16020eec584402b961605841ce816115f6069c58080ff161a1f940a0884b04022c1c00b824b1612033c07a8685005508062d8839b01fe2c340a5968715f2076eaef815c834f03fc5868afb069e1f9457b835902c20504425839b0b4e098c0ec8bb104fe005c58381572d0e033c4ac815c82c32bdc0b0826115e90586579816103b62bf400e81a70402316c10cc5292449080600e8af701fe2c3457d836703b21f941a8854d1216272c8f78b0b042e08348af8f35096e05720d3c1db15fa007407f8b0d034e0d4457d81470fe6549c1bb82990691069e0ed81a715f9076e1cd8ca7073609fc07f8b0d06a62bcc434974f092e31945e480bd16022c2c34597890e563d7a0b0caf315ee03fc586816115f60d9c0ec83510a9a243c47481db15fa05c4879907f1c222c1c2ce833a83b703fc5868afb06a20804584886b000e03fc5868afb06a22bdc0ec80d320fe076c585420181fe2c3457d835104022bda0b0caf315ee1fcc0b08afd06ee08641b48af92efa3b2c60042199e062c2c10b83770fe603fc5868e13221a21ac5848687220e1a8c2d381472eb9085e07f8b0d108e212458480d3160d05863f98af301fe2c341a981610f3a085c422881f109e5104bc48b09264a2aec7a2421781fe2c341a9910110ca59b20b0c30901ff03fc0b0885f194e08560b0885d01fe085413f8af715fa2c2413885a90fce050410b834d15f63c1475d838f15f251d4906421781fe2bf40a0816110ba085413f8af7161209c42d487e71c22483483f8ebb03b22bea10ac0ff02c2217c65389df072e2f120b0c0ff15fa16a44ef8161160e08540b88af302821dfcac4421581fe2bf457b826310b62c2c0b08b0710ae16a43f389df14fa496cac4821504fe0d3470f941315f60a944f6416190b62c2c07f8afd0fce277cbc0958914fa2c24138885502c209fc10a9413069a0a94a428afa82c303fc57e885b1616277c53e8b0910aa16c4569968f02c10856584827f10aa440207fc0ff10b62c2a07fd4ab15f62fa457b97c915e64cdc57c80ff10c21f9c4ef8215160e166cbc080d3104a18343b48b0900121a4c5298aef10762bfc366878716050856be48af329562bec5f48af703b221843f389df0b52524cac48a7d25d618343b480090d262c2452988531076258c3668bc91e81052e9908ca68243015c01440ed8afe016452640e58b52085497f8c6f0b0a059429140a1814203940768171140503b6076870301da04844fe814b266e27ba0a5c0e5144e03b405084f507b228b42c7884912ce1f941a889cb041a274c0ae4121adea03b605080e502de2782050c0e501da28444f383d9042e2784a1d810307ee02840908d95140e1584be34121843228844f380e5042e27846df89fd0242280c0a58a2d10a2163c0768a1112924d6490d8973252642e43a98a07260a37f40ae8759144d086607289e7042e278499089f707ee27c46df89fd0242280c0a58a2d0e9a4a2451342178242091c501414b8242280c07282172f86279a090c9e702420b0451341218242052c1ce89fc8243039494389f7028216ac4ed84f507ae27c40908383138e27845e2815d0a2228b44dc92148297076494389f706c60814be48383145a052c1a890a881db279c0a089db0432289c1e889f10586280c943838313ee0e7448880ed029627f4004804306c604e2161c0e50282215c12389e11b7e4c844fe89f705f21e24be18a2d069e0f84923815c8433279c10c8a030583276c15ac8671549091e0b980e48433279c0729289042f05cc4f040e581ca289c91c8a1a81cb091c4f0854f042e280c10c8a2d10960f54160878913ee03940ae85930eb2140c8f189d119ce27f478282b481cb0b043c489f70f06091c4f082171406286c4ed80e505690b0610b8a03048e27841828219145a212c50d83d51542057416089e701ea092a160c217140608646288a2c848f038450d4219843227dc10b8a0314360384bc0824713c10ad60b689e6848f153c3a9878913b60f5427a83d70efa29f40ae8a2110aa1ecc4dc89bb0a2247942b385028433085c5018a1b276603844f3816d13c1085e50d821717be27da10bca1b07aa13d41eb859d23de289c0698a212dda05742a09507262a21b44f389e127a649742d78511140e12e449a933e842b) (ReplayFast.packedGroup 6 0xc8401343cd908a52621e3c22d04560c3a1b5c84507620dac1e2c277094a203409c832104761cd432a8083189a0d4c3e443b18e561c7c398873306d60bb440681bf071604e41198c7900d10e2e1aa949886d706041168258861f0c3c80543638e621cac25c8c8105810d2e16080792df90b7616e83210ac631644d643498ac6195470b844885bb008421083430a2602042af86550696377c1b584b905ba50041b1844885bb316415c80810abe0b7413b83490f76329c218803f15b50dae1a5842100423fbc399836a869710841b5873306950dae0408655004210841a1851306d60dce040837189be25821b5c79306c7020432a855f007e01ec00d89b50e6a08c435f9317159201621a5c0810caa157c289871d0f8e1f0415b8183069210c401f92d9187e01ec29c805b09f65a0c319894e8693020432a87928687207c7f583091bc6401c190871d0e521cbc3e087d100763ffc80184b91cfa02d411582350b96037c25a8f23092a0db219dcb3902e22c3a187cfad037e39fa184c81f1ffa1ccc80342eb82e2086458742c1894a1cac89d8fef03e24272144c9310c490086179802083171cd43eb8765254900862108277004203a40aa823f24020a22010c02118fe5a94a7b818b17f60b020c5c0212f6631fcb5282b905621d2c00996890f0253dc2bb85750ae64a949f2818b04ee0bac33f9547194e17b4564823318de50a43248633081217fa175c27705d6329a010c18b00f2108413b830901360274a948bfb01c620a400d817f2772023c532802114d50c2603c849704ee329a03cc42100f10bd65fd8ca6849b1cc439987d6848f026c4148ca6831709dc0c58181045619cc123823f00260934306860f0c2214540ff424d83161c4c3948742848f1c4c392872918065fd40ded401159218cc52c418b802609dcabf818b047e07fc27b85572452591c2d1848d061e1a920c5c2770e521c940c581bd048e2cba0dec0e92639062e0c583090026093463f957f0e4a1ca40de80e905720ac4b52860d0942292c0a3867124824c740ff41bd83160c24b048013049a06a463f957f0e561c94394827705ea300cbfa978914b206f418781552d4a0b04653430f8cde31fc3ae8b81028e5a92184d57f0e261c94394801304ee125c3488697091e123418482f51592300c56b940114b214ac319823504661faa184cfe503fe158c616418b8e561c94394801304ee175c0be85e50bd2316446a86a5092e123407493e70f2628041d8894714ca008617b8a32802709dc1738021002605f40c08c59295e062ca7484a4860316a4b15931a85f712940468ca702d20a4c02284912a424882174d223008a22fc2524195832a0012173c5a915050b061c59546856b09dc5974005810231340024225a03a3edc0df8e8c84334f5c11c943a829f4b1c12e40c9916a1c4c11882ed029e072c0d980c8829f01a40a781bf101a39f20a7cfa503ea02d69d281cb03663a5a034cfb3203206fc7434063816a053c154806902fa010c031414f80d20b4491c814f044a086401c8c2f28ee4f4c59b4225816a0f041f2806908c21c7c92e421980d20b4445f851880d3086405a80690842475c2cc849705a2541c91c83c100920f942de85bf0272563cbed80df14d20bb210cc06908420b44a459743038f0e044c2406998ba134c2eb91d70b32125cba582d1016a541c91c8069078201241f285bd2b1e089429285290a5608dc219808109ca071c176813914d2037a0e3c043055229b2034cc5d09a6175c8eb85992e9602d4a8381c70086020415483110b7a0f3c293852b070202f4242806914d9071e2e882d10a32069697883ce81a7121c2df40b584325c9c1c083d324720b042e785d1056a0b441be80b504fa034ca3b925d034a071c59e40b581c2010c16086152f020f4c05a955907020b44a8392390b3a48949e9925d0a4e0b9c291941b27f2382427480d301462cdc47e842a85cf125c13e42e3911e0b0c0fa8e0121a61e9c86a42b598b60ad4c0a81e285a32fac00442c18582125c0048a612e9e034c62d95072472028c05e95ed0842037a160c2c107a50b0e1619569229e1e948a442c3858646d43d491ac85871eb43d391aa85831d04b9342b598b6558c420838108690a966088afa848f1934036421780da03ec07e8b12840319e43368518834f020405e8b49189a399a096ca8f00da04b40b682f7034e0d5c5938b25069e212c3c483e102ba590c07a8f8d02321a9c13d843b1db9069e0a080170496033c44e8a2b143e2894b43884f02a353d40ae412d80da04b44fa816d085a2c4a096c59d00da59d407f8b27164a27943f2834f060a212c8e5812d0aa203d4914866b29a22a32096cb23164a2c9c0ae84370c762c3a07fc16d00db01b457e80ff161a020c585884b0056277c1849321072e2be453891bb05f21e240ae85370b261d646078a41019e2bec12596ba810701b40159239051203fc586806d15fa48e458388510056277c5848ca708ea0e5c5818a71098a0574b0b8979134e020c57d89510d5210ba041c53d01fe1cf4586406d805603fc58689df00da2bcca8389c708ea3684583815d16062c2429e873d073a2bea036c02b070203fc5868083160e21b48f7948b2e4e497491293d316162bec03697db15fe085c1a8956d1611020e015838101fe2c34041835102be2bec1798151063e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d84077c1b30595032610c80c9092a03465d680db17550326801906122f205e40d982ea81772dfc24a8b69162e2d641b2915a8143004c01d8021014202ce00c83b880f3113403c40a188424dbc6218a530136027442e87330e5e1c740148105014202cc05d856108a102ee04e83ff0aae32a2059c02918ce01642ab83fe814300a405985fb1886169c24881ab1532160c6e796cf0472037c03c80590256055a03cc27700f2028415a8b7f092a3a82050c34d06a62de203cc50707562cc2034c1df184900ee010803b00260014a3b82770c3500ee01084210176089a013d183121245ac83292e51dd500860098421000a1c4c3948cab00421a64348848f091a591c0748027030617a44e7402794a61162010d7b318fe40f4074879b05360adc1f98a168027001413b823f064a004c01087290e56009c92e8bd2804f09dc002823f064a004c01087130e5232ac6254021804208bc11682310302009c13b803b0e662b1201dc02103021084046803b00d2113403c8497117e0104b79966280f3329c0b492ab0a6e53946e7406985d2122c24b82fa807702044b0849709be169c17d40278e5e1c940108181045a2b12010c42109490016010802724720324068803b00f201a408b8275000a1c9432a8081036100160fe81f1030a0014389823705da06cc819400583e209dc05082350b9652c40df872b096a3c8c62680051d6a398424a8b7e81430d0c040896109be08ec39a40838abe091a034c185031607c40418181046208ac03480a10e6a28bc32a8080814306043928673037a300a041c1850582129425c872504761e841b740798076009c0688187019248e40c280210f3a09dc19080ef04262f4c0f88079058212943928713136a0dbc85183490142426a03cc321030203da01dc0d1004e061401087290e5e00ec190807880771ccc0688027004200ec04140d1856a032691c802700420324431821d064203445e9421d843a061413a80d1103e089c40f879d0db61c943899187121218742fb823b0c863bac4c5802f241109d6118822d293108760c2872b0e3e087403a8226843b034440f40c9a472009c0c2802101921cac3988733042608742528c4305da045c0d981f103fa06fc13a9032843b032410987330e621cac91c8027030a00840c08069022e0dcc0df40698e661cc4395806906c5084e25c8027030a0084190834b06c5032601381850042032419082130e521cbc03cc4a5045601e4b7e8c308427158c19081850426129439293c084270c8463e818104622b62064c027030a008404181fd00760874064830d0e6a06c4116822b18560e8435641b183fa07c40c284a5262e3acc10981b120650c360f88725061a0cd41d0834304662f2c7554343868640c40d88eb08687072c0d98e8e866b43540e58eb8861b08b4115839f05bb0b7483381b11de10b760e58c06843b07f40f880810caa08ec10e42478faa5c8c52c423b92c212343c9421d8e6a08c411d90db074242f201dc1fd0e521cbc0df80812962157c10e81b320a237d43e0803a843b02048a48e570f821e4c1b0843c837f07f40df822b043a072c0d98e9e837f07f40f8818505da072c7594083a472009c0c280210316045c394872f01061f043978027040a1b6c04094b108261e4c9638361188210f20c5cbd30e5e150ca588884822f207c36d8bef022e020420986551212081496394b111a23d9208bc18520a63bac10983348107141c11588f103960bb2013c49d004e27ac558802701060ad4068c34d06a62cfc3b8886f25762cb2041c421103e1e741028fff200e1c74394900309b24002013c2770842009c07480f110c6020c39280d1003605fc03d8225016e2802068c02702a6020c13b88630e4a03a407880e301a214940aa875d0a56045c4d4941b0779045e12386a481a303442978ac90cde05545c040d18fba0ab43ea408390c6009c074802108420d0c04187190e6219540408117030208b4068838b1fd9045eb2e838b07890346013829f055a03c401084210686218c04186550a265fb4324873101a2169c0d5849128ba26c2068c02108420d0c0138863010603a432a80810e62597407180f12c1200a404680d10789020e04183b101921cd2041c0f101d2020403d855f003601a415687d50f164a941b8873480d302041b8818a80cf08bc11a8068804f008421083430a260b7401380830e521cbc033822f010f08d4406806985da01a40df8c7880cf1cbc39480671cbe045c795822b18a5019e1d887290e5e0db4064836b0f3a081436d849500ce39ec7438e850f8e19942f8861d1d161acc401899b133226344c086410d1a104c20e846728423a02033c0c9010e0c34190806686db17ec11588d686d73a8480f822b03ea3f22186ca1304561292033c0c904ee019c6534087845a08cc25285fb05da3a84190808681073a347bb8ff7064204640414067aa7e05a41b685351399009e21082dd019200841a18513108a019c1c58026819308dc38c80c881a30d54bd9825880cf1dc4bad89a924b60adc63f9390804f21141d8879d04ee0dac3928713078e0f34119823911ae3a8401380671cd63a1472f8e772a96266418689b511c61134740834d006a028640e8fe880cf235c0438fc51e5626d4033844d069a3132043d1fb037e3db47d28f1f009e021caa580a102ba020c068899a804f) (q (ReplayFast.packedGroup 6 0x159440f8081004d014e03480670006182c30a8013000a488c13b805301924f2c0508325047e223c59b8ecc80a7019c91180030c2a54b4009800500a501a6033922300061854a968013000a1674029c81f03d602d46614013800a019c13b85cd00e2312a002c06700a6021c00280e90e01001602980b3010e004c002808101ee3ad40fa8f1080a700148bf886900ce1d6c8c280430e6645c4911916708da02d405d8f97022a4b6a002c86900ce05f413b8043000a03a4164400580ce01c4911875b2a5a10842e985cf008601a4397873304ee081436d80bb022a086406b807518fe027cb0483ad053602140d480050452057425385fd0cd21ac44cf88ad2f7a03bc24a8053014903be7af846d1eb1035e37885708177019c0be8277059102d6033817d04ee03a407882c880d301a4059c08700ce488c3978733089a578c30a803d04ee05f400988750b524e2406680ad14b501a60348086815b05041c8408780e209dc62540758b4e5cb42484071871a3002034c0670eb6019c39988630b52488c41381ab00d20eb41a6873300ce488c2d4882703564e24009928f10ea21149e1892925fe0d343e940698e66019c91185a9104e06ac2c082770026033443a817d270e03a40788195015a12ca033c08710c6019c0388069013a026c0cd4069817601c403a80870e3a01a41c9825c80eb0c4c11a8239258e48b43d8407180ce01a405d80030ba6175c038861308fa122c03a80e918020adc059829a80eb000c2e98069010e1ca4621882d071a161c0a181531e4901c603380870e521ccc05d85a70922160c928406780d2021c394872f05da1ccc2fd9609022e000c2e781a900e24b1ca0d80ef008a109c2268b310a0e06fc0334071822e582400185cf0352174c13b808700ea035c05d80e9043231fcbd9872900d21ccc2fd872f0e3a211406f825d071a5a9414d8071056e4c448de97bd016a243405c84bd16fd045e13b807501ae02ec378933c81af02ec0748069010e1ca439782ed18861ccc2fd80130b520c4c25282b91022148c01c813701b6074c46640878176045c39287130256021c0838c1302f60c4c0c297b301d248cc44a817901ae1a3c56741858176021c08b8c13091e1a642468fe502f105ee04381170176304c34a860d260a05e618981fe810f02ec07480868257045c389812b02f2000c2e9860d19562a9a0bcc0bb01d204ac15c82b10e96045c3068c590176304c083817926661e020bcc0390e561c4c39286990d1e53a45678bfd187e20d406b9762825702ec0948313010f045c38980030ba61a5c3068cab010d045eb9e8069044e02ec00185d714c6004c03a82770795021e63f8f2480d3021c05d94b9010e0234115822f0462060405d80030ba24dbcbb085332d8e01a2043c087017608b41158313245a4c9a043c0bb045a08ac11880870b4e000c2e8969326dd02ee03a82770176329a07bc277189a0d341c282a48177506407b827700ea329cb3a80ba81ef03dc022827700ea045c0c0822d045e023428e8ca681771ca413b80bb10c608fc25240f781ee09dc03587330e5e113462680750e5205e4117812a82f317ec176842715fe053e0b98b90825709dc03a8ca7072e5e0a08bc07504ee12a2077c22f01dd03de13b80750e5203dc9dc803900360b2207bc2f501b503be96380db91e220340fe81f11d65035e29485272e2101d606482770d92472c91c8869064a08fc03a84a50e563152064d3dd0e6651da05dc27730120c9205cc0d1097a24345dc4005800a449a05ac5770aea1b2425784b30a6608e46e740a1807a020403d84e30ab21dba010c1f521be43543d48020810f5bf40a74079ad26329a026d429194d00ee01180b5044a07c419a402183ea200c4058daa8027000c42e88ec800b3e448b791610ebe45ca001c0210026001401d88450e3a1ccc397885d009a000c1168233047210842fd97b304324f7413b80790072236c8de890d2f7a12f45d680db16fd01e621093dd04325eccb04827700f25bec25a841721d501e62fd91bd121a5ef425e8b35175a2dfc1a9850680e3160c52684b30072011403c400380761c740098733009a5ecc0388a53000616146e74071ac125ecc10c85d90fe206a46e785330d7a567412e808d2dfa01a652b945a800700ec38e80130e660134bd980692c12086442e872f0842008408a8277040a1b6c9b78a530bf60bb46e7858114a21b0cace80df04ba172c6258289092a171c4cd899f114622b404388f1084e013c1f6800300e1021e01c807f0ac2229c2244069871a051c3fb8c24809b00ec38e8021009a0e346a18068809b026c04e8013043200ec399885d0e5e1c742108021000a09dc026801b030605fc0c085e90bf603a415b8781243201fc05094b3047204e405c8507037e021a05cca6b06b6291a050c18102fe006c05c8c4b01be0a24283849514e501362d3809d0076004c39993dd10ba1cbc38e8421004204540028277040a1b6c05085d90bc2198c22e87f115aa39cc116822f0456373c259852f29e6054c0a18a4d002a0a6c02683ff09fe02ec06480ef01ae22bc45d811703fa46447ce80f72269045e7ba90091fce03de19482c702f5035e07b8f751fce030c06b40f783fa24547ce40ef9f5e07f483740c98db60c248b6917101de416a05dc219040a312c07b80c9017503de7ae8f311e52) (ReplayFast.packedGroup 6 0x16dc4188058816b00e404696fd0b4e055c0a3857f0832060453680b3016903de91094e6815702ac0a996fd01ee4d1404040f7adfa060403d80f70a6210140ba40f78b4e023420c80f7071a488207bd11b29cd02ae04680390302108cb7e807b01024d14653407b803a04f404380ab02f2023401c96fd0b4e05ec07b8c4508be10641a281870792051403d8081016a4d140a385f5063e143c9888137022d05161e485a702520514a7b80b4830f007409e8179015605ec62296fd01ee117c1e192f10cf6061a0bcc0ab027a00740bd808d01ee021c0bc8193068a010415b801d02f202ac0bd80f7027a02340c98087068a01049df801d02f202ac0bd80f7027a02340c9837f249e021ca91936f06fe271c5e29740832731ac8fa952282f302ac04684cf02f20f0c00e965310da55f409e817b003a30bc433886d033a21ac0c99700833b02ac0bd81790786023407b889703cd064e137820117e60e9c0e58fdb0dba3f720c3c2ef056105ee0bc82a902f602aa0bcc01d079202ac0bc83772bd902ae00e80ab07920e0c00e80ab00c604f40c388670316537a0c3c867003a04f428c893d027a061c9c492fe830f007409e80ab1a9e146464e810c830b061c0c2410d884203a449e85d30219062e28c8421247618540c540ab80c6007409e85190786108430a80ab271205040a3819d063a21ac0c940ab803a04f428c83c30552010c0438157018e06a418e831f0b4e018c1cd884510d602aa0d4c063003a04f428c8043063a0a741e195470b52021c36d81a1818e064a0cec4210ba60eda0cad0fb22ee1ba48bf418b87be061c4d08a43163d0616b5381852239061eb5381fb03da43620c2c1f5211504f609e886b10c200243d78383122104f615e92452c1a04f4a67417b878610842e8936f29ee0a749974179803a5c1209ed57f01ed04c679c8f3f0a023c6207bc0f7054e007407b874b027a02340988c450196055c40c85a302f20a841e4417981ee4bc44339740819715e4065833f076e04ecae4829a82631d2c00e88170012183424781312c1a055c92793e6827b03dc00e851903420024153952881ef060c00e80f7001204f40d08b9b0282492c488874f078605ea09ec0f70ce600242d3801d248a0a5c09e817882f70dd41bd8aa682f30f2419c85c5154d04c62c2857f0af20cfc5d24117822e44aa07bc0f7003a1464098813d853e53dc0ab936f0bc20eda098c01d01ee0f0c18f886b0b4e018c18e851902620a7c9c3819d2256168c09bc8f30646537a098d1bb2f060e7429b88b6825716a45cc4117917207f40fc90fe81ef007428c83dd003a1464635936f0bc2572455340efa922139a031c86d00c5035e31c854b0851034e1ca810f05e103260b98bb6818b091412492e88177000c5fb40b580ae016c1298c0504b502ce13c8003050502962cd80d2810f05f40c08518810b0b741874053801a014c04380e90109021e2d394f71891014e00687f9170628045be8087170e0f2c02980a502ba0fcc2549686814b151c5ac878909e61d645d98b7b014a15d44ce8b7f097a1d143dc40a5a9ee055c5b4813d0b061f94a2f88a8810f28045318085994e0e74624400d9706280440f8087170e144c0ae808510c6298c0368ca7001a0b241ce8141168a2da40528b7d01663e6c0ab81190aee3bac9f897c515d102ce431878d019e4fb45bd8dfd055a4a02052ce430b4e321cb92408594022e1405280e901e2329c164839d168a2da4af68084814b2e0c289815d0a7a207c50080a516d233045be85a7013a54a40ab8ca70b0a2aa48e740a58b1e1a1ca7b85a716fa554c2b58974810f021c5b48b590f12207c5c180a500da329c17f814107c231b2052c7e50a8e2d643c4858f1402029498280eb0ea62decb81938e814b2d643c4815d0e8a0f82043c7f916b21e2440f8b830b1e051c1ce9689194e057404387590e8a1c22050c66d14a5021e01380531706055c2ba85a716fa12f440e8b7f2d2e28fc99693f680cf019c013408583b204c203ac78d1e85019e0068ca7140216a40a08157001e2da4a548b450fce1384af681d928a204c2007c05f018a4bba006c00d013a2df2006c06d194e003c0068a010282019c53b8b8880cf2e0c2a480f102822e0c0ab8575073a1a2c5b487e506a2207cb5c8cc10a8a27545c28b7b12f62674387405380a6155202fc7f3071e4bbc02f978280a7033c3ce83cb17121d645f891e5137603a40368ca72382050498f8b58804f019c0748067170a014c0138b7d16d21e741e58b891706151c500801513222a52033cb8500a6009c5be806700d354a46534067819e2e140298b690f3a0f2c5c485550fca1a1ca0f40538f3a220c5c283cb1706014c56f8ca680a7151c029955328c22df2029c97712fe23845ac937b165d009e5c48b69004e03845c185470775009e5c485950d0a211c5b487e50db601b42a780271706309caa98975127e486c40287530eb205742d180f508e6145a013cb890d0a119c423879d16d216c40cf80270aaa092a013c7e517aa507a002c85f1f61000e001957f00cd000e001806708421744002808d03ce5184b7b4003800a019c00184972ded004e43a88208007001413b801304ee329c00185d1000a08bc11892ab26dd004e9e28ca6800b1b24002973d0026001402980670006182c30a922302fa081491c8a631bfa))) (q (ReplayFast.packedGroup 6 0x1e4202cc6db0dda176c03d9182805307e40fd802900721464046809f092e01643c84029a00207e487d802900b6417c0d682051ebe01dc55981fc805308140fd803903f2146433b9177042600a403e421389be5bf2014c087007243ec80081c50a32023401480c1022a295c7ca80332fae00ccb7088ca840b07e428c80872dfa08141dc93b8840b3d7c0fc90fb22de1aa480085192dfa5a6424a805b20be06b459a41fb807207e487d8f5f0d5207ec8b784950dde2ea48ed84b52d3225bc20793dd00f907ee0fd900103f243ec82f81ad1ebe14640a281fda5aa45920fdc1f921f64004354828b22ee06540e28b3a83f302cc00e81f380c61e420f6c01d0d561e420f5c8450b82207a0efc33120bd074e41991588397023426782ee837f20cc8c14051836e01441088dc4837b30940f341b585523e520d9c1d1038645dc91d900083530aac154893b230106761d491588333018c435879082ab0764132907f1b4a43ea095c1810fe6166c42f929b000a18344609600824b01ec1e9408b97362e02039c08d01162e6c925404d8d32007c2d487e710ba0a3441186c12f66141200fc68f0d26002414185a9024a15fc33786930a4600e40a08009009a19cc2d481250afe19bc34985230072010c0a9801f008a0504039866d0d1e126c26084eb080e04aa026ce9b009904ae004867317e63e9c09584c1194e1584a16412b81c22c2431e8559089d04962d48157008219c403986930cda1a3ca0d849b289101ce9f080728223054c2ee407380e619c434980090cda5194339868f0ba210842f5828308a901ceabf86930d1e19bc338867312de16a4092807302a605541774073824a1a4c347866d0cde19c40048673090225bc22a88890cc617842d4812b108a208c7ea877107fa2e9c1f5971510764b9c3ae96a5053649340a09133016e081411c81111f86432c863902f1e761b940d98072822307c480881111fcd04ae09286930d1e19bc33885d1001219cc240896f0bc216a408b88170256086c0aac94303e20002095c2b9056e05040a3829b0626329a092c6930d1e19bc33885d1090225bc2f085d90b52207c8ba8e31102e1d742fa82ef056e050415c829b0cb60c54189819922d9045e80b917503e24332077c5b30bf5039e09280e681bf0b8c16187ad03ea3802065cecb044d01e6303848909420d1a009c0110166004c00880ef0a32045c622812b011a032c06f807902aa168c2d3839d013e01140da41558022004c0658519188a037ca7b8079810e055444e807881bf051c04684cf06720e3438b920c8197146404684cf188a021c910897d05de0adc0ce84d68033037c0658519011a311404380130022528cb9e840d099e4dbc91083970bc206a414d8ca700320ee463f41b5a37a05743ac935d1711037e06585191d9602348fa89c901be57b20d4c2ef056d037e1f5828705de0ce415b40cb802202ca009c869293a125c2ce886926065564a2b9609002e004c00880ef0196000c06f932d02ba06d42fd84db035106d604688bf02760104169891f10021f3a06fc59d0006037c2fd85b9011a149409d40df802e125cb048003265a167426d80e701be023409d8dcb1b9a07f46e141a981be089c5a481259096028a065c59d10d2125c63f8519188a023445f813b00820adc15c81a908190046092808d00f6064c6228011117e169c20c80cb02a6529407b40cb824a004445f81930b4e311404682b7036a4dbc07b85e1019506d609280110dbe22fa008c125011a01ec0c9801100820ae415b81a9079d064e092807b0091049628c801d044e018c40f83fb0ffe208409287310bf616cc5dd412581de049428c82ed003a20841138063103e0fec3d287ff1781049603d8049011a1cdc76594a5180903be07781b503261cfc43e8193093a06d40928519011a03bc39c95711d9630149dd8321194d04964318124836b06ac092887d016506c63fd8bba833b00640088a6d18fd061e2bc857f028e321a092c1870fad03be07781ab049903be0c98519188a02340a28619024a156c2af80ef0e6e1f4415c804102a60554bbc80f706820aca077c08d180a3b2c36281470d9612240774125832614640a28619011a3114043819d0082054c0aa809f292248048e8813b01ee1e3c3fa848901764a9419e87db10fa22740da8ca7024a096a0cec519036231fc15b8193028a0ae404681a9037a5bf4b2b82b906420c7c617849d194e470ca8f819c837b0ae415b808d062a135a0d8c519011a31140438ab70831064e0c3819303570c7c05941a985aa0ce426b4193a476146404680870326301446e4193a476064c15b85190c9e021c19c8258833b31349ae97ee832748ec28c86490c9e02342448c45010e061c3e1815302aa0bbc07b867d0ea217b20c3d23b0572061c28c8c45011a064c0a9815516de03da0c9d23b030e1464324864f011a122462282b911aa07cc15982970bda19f4177418791aa2ac20bdc00329fd048601c8089024105e688a86fb0ded05d60ba91af235a1b8c88c416b828225040b541759932447c36e86f52241051624185a0827b138c32e413780f60b42055c6730d3d02160bf80ab010a29ba05ac697158902ae0558eef231610948c740ab81563bb4213918c8157107c4b2405980725bf42d380ab02ae051c03d80b50afe060453692452a52329c9a289a518ae) (q (ReplayFast.packedGroup 6 0x1a0c00b86c900990116022802f103e016403780b310d612c4113406f80b20114017881f0e3a032a02cc04500b1016e0b98b38808b000c28c808d010e1b240178013188a133cb0c935300b601bc1c6839703ce329c2e885e1008a0514b238a7d0f0101162ec8003010e1b24022873910ba582c075974080df1b2404684cf2e8a4d4cb0c8003005e4d5412d840d21e2210c29485370f2e4dc4ae0960902d2329c03787390c0e582c27888fb0f0101bea48815328b5016e36480030a3202342679619188a004c017824526aa103487888430f2e016c39c81450d9202342678245108614dc29490f126aa5d144c993532c32000c03085d104aa051ca679491054e5bf45618133194d01863c093e72c5d016e303960b0f0203d44ee40598a3202340098c451d962724af681e523ea2b1c2e885e1030e17d4920878080a3078c027d77f03c25d0404b9240808b1b24001873a807b08fc48c4031817a028c7b2402f802e038401e8031007a21a40178e451c8216749e580e1002e5d3c031849700da0c148a1803f16362c7458c84bb080645d4022804f02f65cf431a89331625013e58a80bd16223d941ac915f07320b6c832820f0442440438f9186808b038491c80632d520c9201fc0e101fd00f601780172472018c24b85b1033d00be031974f002e03842ce93cb005e00a443495891712125c5be803d0ffa2dfc5bd84bb080600fc4a58ec90d521cdc31a810b063100fe8f191b32a7100f600181a6806348e4103402f90d256240708017247218b2014c02922fe00bc018859d002e00fc43492392e9e1b240029183017a00f201fc02f0062005c014917f03325d3c364803e806f16740024031805e167401b8005006200bc0318b88806300c4022802f005245fc419918300c62e144238b86806f00c4014917f006e013c42581be809f00dc0188045005245fc5de884f037d00de01780450b3a00dc0028bc0806f00c4017859d005245fc0028833177e21548c14031805e018c0188b2f005e018c01b9158808b48e4017403f817a2d247af403d81ce3d7a018c031005245fc0cc86c9016643ec1368261168900c60178063082200c2017c79100f600a48bf8791005e074c01bc3a9006302cc87d402f8f2200a48bf8e39140220cc4159159005e4f5c58b815b1ebe00c42d48827150e2c5c5a280bd06ce12ac2fa8b68806320cc9eb882f10562e2400681070062093c99e831b120100c641780bd095a1b1c2ae8538805f2804653814b178a00340d8402d8e36543a014c1f9005200bc87d4029805a00a4354923b0e7100be016916f0dde00bc59d402d807a00dc77281f921f612e4017803f103e01145978b39075205c40b99159161e01b4a1d8f010c02057482f853d0b16585c0288975005a00c49644045875e2cba01fc0371dca00fc89f811d01c201b201fc0371dca00a4070806d023206d201ec07b03e500de0fc90fb00521aa401b839b2bca45dc0ca803d1ebe00fc2a985c920bd00fe03d94770f2100f63548029006e00f40be812101120eb4b5f95ef2b065eac1bf8422806f00a401e88870c2a488c0fc9165005e00a459783af0352606a017c1f921f600bc0d98ee4805f00a487d802f0aa6417c0dc803e805f00a401b913f0556460408a81291f2a00bcb7b922308ce4b6c8b2402f806e44fc097802900864b6487d802f0d5238e402291770372417c02d90a704ae4dc2022d23b005100de01490fb039e00fa017c029005e3b9402c804303a206dc8bb905f00c2571c06687ec805f00a401790fb011205f40908037007f48ec8bb4037807a5c84080805700fe158471c81cf037244fc82f860126e2052416f84072b0500be0f680b2805300a40fc80890a3243ec043802f200238e401f9165006e0114120824520be013c772805102322f3c7ca809f08f2072a027c05702425bf401c814907725674268940c808b4004014802f007e459401b80890a3243ec71c97a523ea26cc996814d1e0a52444c9941b2dfa417c5e780511dc900fe2418045283500be0fc86a9005200bc772803f00de45bc87d85190dde013cbee97f120be08440f59183165201ec122819d165d01be80081f921f614640e281ad22ee5fc482f403f8052400489f803f038207240d790fb22ee499c82f403f805200bc772913f00ae40040378f9518b200cc03e80c101aa5f640c491810c06459421f9373007e50442858113020204d206ac02f1dca00a48008f950066232c45993af024203547ca40c180fa40040378f95006600a40178ee500ae45bc354917716c217dc30e97d71196233c15c88b312e21914209841d22ca00fc30983ff2822044c27f81150182036203ec1f90a3101de46a88df024101be014802f1dca03a4492402f805e01660fc90fa805f45bc80086a904be1bbc0e1802f009f1ce459d402f8052097c28c802f1596417a017c02904be022428c9001038645bc377802f1c7223dc185841f0b864594245813b048a0672014d00103f243ec28c80291dca070c027916f1ebe12543548b3509665a642ba85830211013e7af81f921f600a47729001038600bc027851900b2045403788a1118e0514af0916480b33d7c0fc90fb00523b9480081c3005e1464036814522ca180c08e913f03be07e487d8f5f00523b9428c814522ca17cc8bb862b2002070c02c8b3b00261cb430387cb027a) (ReplayFast.packedGroup 6 0x56540c987310706048c07493a92ee60c5c027404980420064018801d044e03bc40f9595063a0f040919783237614fc29b88408063008400e9595244e57b49b792b5000617442ec815f17f60c7c32c812304062422010c07b07a601ec18e831f010e565400c80210062082428c8185103e01843ff8aa519162e3a018c07b079e0e04af6402180f60f3c15581c68033012400c85a900f630ea00cc02100322edc018831f024a012400c8bb7004200c418f922702bd01260108019176e012400e806900de00c402e80770eca01f4adc964b160901f6024801d00d201bc02e8227103e01440af4077844e207c2528fa105724d444468153023a036c03b81630245017600c8bb7004201bc018804900d200740e6800b25ee223408d82af054601743eb406f80920074ac44069803a008400c8bb7063e2a44018404980421464092807b15d60c7c03e40319b622e343438028804300640108031009201ec5db8209103e2bac91d81d70c762b82024c031004205f400c8bb7003a2bac021923b0eb6012414e831d07820682024c88f05c618ec0eb403180d2008603d80210f3a00645db803126de08045f9817902e900c6024802180421e7400c8bb70a320074113881f108e00c447c8ae703ae0e045528139256a32141b2888d109a0c1c18884a48063146400e800710421ad42d4877b2c120644bd988250b02297c36a819714ed00860108985003a562400c8bb70042261400e879d2bda089c423881f07e223e45738aa5190a0d9c09c83c106fa129469782fd03ad008600c827d2c06062c03d8060803301ec005807f0062000c00c80212c0601ec2e6817d00de075c17e804324761d6c04283c1018e07da042c0df2ad101fe00c8031000601ec2e6807f09462e3203fd603176a128c684407d84122e3440f40618556108491d85d1034a08240c2881f0f4a2b82018c07b07a6006403d83cf070205f453e82ab063e580c10481852476207c3ff8ae10f4a36c200cc07b004200c418f80610a32000c1e0801902720ab448395290da101860c095ed00064dbc04685d10bb2178410083010176197439d8441087201840094031806201f41e980032bd901f628c8003059e057a037cd2f06a2345a018c019004200c428c84a5044e000c037800701ca58244b08b4b0346023a037c15f103e013c028c3830245013eadc80e90e96029a018c01907a6000c07c922100a10086037807b06f2008400c807d009e01bc010807d00620c4403d9287094a089c17687ad103e537c6a980e506a236c203ec37906220b3a018c37900f60c4400c9287019a00c4027d22101f2013c2e240318032089c40f8031000e1ad407292fd2c122584abe9255145100c609195b913a6482a010c17d062201bc03d8379250e03342e692232c06010c210860b0c2a1f5ca96807301d24bdc99381210ac220d404f85a723a200c403e80df05860084ab4407d9a12028c0988da680631f5c40f888f006101ce3eb94df0246223a037c31102bd01a69b785d10841009695d814727b1004657580078022001c03d83d3004a1a6413e8007002201961c0815e804b001c2d288c28023001c0318011000e01ec03980251fc201fc22a817703190096008807300de001c18e831f00f62ffc04e85a5078209f497e9311053e2084243848d00ca2f14bac97cb00fa059c492800b2e1e009404287e106520cac0348a6706862cea008c06f000e169434c9311002101ce003807b063e2702037c007063e0c7403d85850d6a05040b28487026e01bcb8089c102ed0196101957d2ad60194aba8909003605fc53393b91559019603282032aea24248168a6680df07a4003406980d20ca419690bf0dd6430a034ca6703e242543759092804b045c46b86b8800f012c3b880bd28a21694243809b013a21c40038813004a0ae4141808a804b0c840d5808b00d1001e43896ad00de06ac2ed8fe108aa001c65383b50b66307c55a802480df21c40598fe108aa0b647e8404b814a514402580bd1026205c2d2847f090202cc246847f090e2e6c045807324964aa40a0806f08aa2e6c65384bf013a2a644c885db0cbe05747d396c10cc20d340b88b728097029405e869b28a2169424387e710461da4065881f016611541da85b3183e012c55a86cc819751441418fe0814b217c05280bc8183092c243847f022102f6059851880b34a6402c407f890e146203ec14902fe1fb453a406f83060ada02cca5325d1013693f9413022e1c940118427083a3bf2017c06310d200bc02680e100b255640ae92390d0201b400b84970b62081c1828223109601bcb54877706a62762037c497247216749818017040e0574111875910960fe42d8806f14761d243a3859d0e4d01be8c491a3069e01bc6304059a4725d3c01786810b3a4c0c070806d002e125c2d88b7d170e2dfc58b819f16f6153c07d8058805f01342ce930301c201b400b84970b625d3c91c802f00fa2df45c48b8716fe2c5c0cf8b7b0a9e03ec400805980b254e203ed55900f901be0378b6c80fb03840368017092e192c0ae84f3005e48e4ba7804d0b3a4c0c070806d002e125c2d88591007e2c9458e8b19164e212c2d68457080612ec2b7834f0a222c54b54877680df1b64103404d8b3a013400240598976115c20184f30b220f8c237404d802e5d3c341804d09aa0a340019130809b)))) (q (q (ReplayFast.packedGroup 6 0x98c83f40a1806e5e04306885f25f6028497340098012049a025c009009500f6004803c80b3002402c410b80120b22062c0090189042600481ba81ff00240f740f98012052a033c00900cd014e0048052801b002400640278012009a07bc009186503d60048c4c81df002450a40eb80122072073c009184d0396004899081bf00242ed40db8012067a06cc0090cad035600483ca81a7002497440cb80124d0a063c009234103060049458817b002420840bb80125eb205ac0092f7902ce004969a814f002490e40a580120a0a051c0091401027e0048280812f00245c3409180122d62047c00916d102360048b82810f00245be408580122c5a03fc009165d01f60048b8480f700245bf40738012220a037c009168901ae004839880270024059945100d616140399223091a1464241806f0d76586439c96cb07de5d04009406f8b0a15fc2bc939900de1b24ba64073891a021a037c5850afe15e49cc80970d9206f2035d22300d612340308519011a133a035c009091a194c91180b3188901a600481b080cb169c9284061801202ca02ec00901d215840b88ec1106e5acc0ae8b132be22c52028c0090529013e00487f90e0e1aa44a8402b906620b40484017a95a0a74069400f80562bfc03d800f00ba005c0a7402b809e2c640078763005601ec78090e32f8601846a380511a89018600797c3172e438c780876300f62e540ed8b5a801f003c5c9402b80c200aa026c6a306a60132030c07b005e003c0708b09073a2e7a015c07300f5003e03d8061029e0184007802b071e0212015c061005610b4042406180ba003c1c793d715fd003e0078b6a8057003c2f18a9e801f002401586db00f60c9c02e80611722038491c824b00820194034800f295201bc13f95ed069a01ac874400f80ba01845c880052472038403d8ad1146e2b3413d800e80d301ec17c806880d70aa428c406580ca01740308b91000a1b6c351406580ba01845c880050db601ac03287af090e10b4416925c80cb01740308b9100f60d34002806480d701ec02e806117220d34002859d018201960148687172d00162ce800480c3017403d806100de0fdc614406180c201ec015835700ca2e5c5ca82f90f121eda032c05d2f8601ec0b9821480c301ec02e817325122bfa02ec04f163100ae0158b5a809f01ec0b88b9101c201ec0b68afe805701ec015806118a200ac03d80610f3a213c36d9321009e2f1c182807f17220194a478c5f0fca09ec02e8c7280cb01ec1a7948f18bd013e0049321005601ec030804f0f3a1fe436d80e1142a4cd403286b718e6317c6238759069e0d645578c3480c301ac03e932118ee01ec5c8964b00c101f691c932118ed01ae035923901c201f2035c06b00f501be03d826b168d00ae5cb806f2766480c58c807b02da0384015406fa64201bc03d4089801202240a0848701ee0b14104407d80fa3032042c07d163101fe0b9807a80fb05b403dc00916f501de26993e0800b00143f380c103a901ce1ce806f963201ae0b88b9080d30bdc606406580122384197888280c70d3cb2f826b2335013e0278b1880c305cc5e3404f809e3c048718dbf00a32d6c0ed8b6a809f013c02893211a4a05cc5f6405182820be43c4839d00a22904b438d8502e63022028cd4102e62fe2027c04f00a2003c58c405d8cc210da007c24b019e01042ce932100ba348c5498bf1001e478c4df8d1480bb092c067830510960542028c0e12a12212c6048bc70eb2092c0678bf123ca4c844dd96c517d9013e07a86a72ab2269443484e8809b1a2c01440498012326c148838680770024192403180125ad45c440239bfa1b0435d8a58804300240be81810095007600491bc80170024105885b0015006e382895a80330024653401180122e22005c3a30013002c008807b00c600241e08c010532549a005c00b02bd004603d83cf0017018c1bb8009801655fc005800900220064003807b1fc2207c00d831d00a2004403d83ce803700440924019a48a002a008c00b248a002c004801d0032027404d8487091a0044010802300061c94018801b089a0134024817f007629ba024c01d1549006e9dc892500361b82018c01d043d008e00e8019001600240088021013a1dac3d7827d068a019418f84530406008a010c31d00410066005800900220064515801d0b3e012418e8030809300740058009002200645158aa50246207a00cc049103e0d4442480192d2a2aac18f900f2ad5006600e859f103e0d44005800900220062024c81f00920d44551800b0012004400e859f00332a9400c83c1006255aa00cc01900110126005800900222eea018c0e907721c0c4de402193a603a442c856303fd006605a962111f1002e0188021003a565400c817d0086002c18e83c1053a031c09185d52ad5002e0108019003a565402484a300160c5c086400b803a057c028800a8093008400c9595009e012440f81232476007407493a92ee6018413e4049809e008400c923b00620074aca805d00921d6c0e6827d00e60186bc3810c80bb008400e959500d6002c97b8122809f0e0c0af404980163ae40fa8f14803300c4010801d2b2a089c40f804902be0144027804900420064018801d044e207caca89d301d2216415c82b10ac6158490588c905da0d444aa404f806201240af80210032007411380ef103e) (q (ReplayFast.packedGroup 6 0x2fcc303842d00b1011650f8397085a0322015c035002a00cc05880130f3a011401d82e500e2287c591817106be2edc015913680e309cc05290e8808b00cc00a80e1008a2d8c0b88b12808b038401a8013002a01145db8b2106be2aba022c035002600542a38171164618ec44d835506ae01c458a4035802a00cc4f5879d006a2c3c03b83f701ce2ce201acb2b13d602c43ce817106be2ce4070802b007644da019c393006659d40708015240604b4a47803f162900ce00980150f3a1e641c980d3008a0bcc18280351e3601b42d487e7150e041c0748a9700660ae2022c79900261e741c980d30d9e1b4c04081070626411c5e991410a0a03ba009c013284a004c0018015006a0114189967521d209b408f8b3e808b01e4009403586062cfc6289675161d00ce021957f110e17443bd91d326de0612009ca89005e207c00a879d016200cc8a0803b07ee045407480bd260a3e643c4815d0a825b144dd921b00260a7489680c32d6a0f84550820d006a1f8cbdd88f5051d004e017801280670054058802f0f3a00cc01d82ab017a004e0098045177502f605e8b66808b0fdcb598013805e207c1fb80450d02201c4ec89d102ba25fcb2396c50a8e004c48640bd98a20fdc58940b186060be45954033805e000c00a803300320e5c1d240338f3a00bc5e9800321d21d6c0748f89022a01147f581ff0e4200cc27f913d01ba07144598a9a812b05cc5b14081acea006203cc02f01f100560518015005e0b9c008800d0ae215dc2c2925101f1005603f80a30f3a01f431d807901221e2417e8081002a019c01d802500ee44dc038808506ca023a00ac0a301c203a404680151d3a021a040c09100fe01f431d879d001e197c04087b501c2270c40f808d01ca00344bd9617016501e603f807d0c761e743cc839300e2023c03c80950162020418994b9120220d4637819a8103020407a8ee281631e6403e863b01461e74b86806d00ce0c1c2d89675006e021434e88470fca021c21b89c502b902561c987990146127c32f8bf30c0e016431185b12cea480c42293b7138a036a03cc07f00fa18ec051879d22f6197cb86806d00ce0c1c01b9677108e1f9421b815c80e3051c9398071014a1fdc05e81dd21f201e487f4089805e022459180852d12018a044c6a72ab2211400e85b1017e314404384dd04f501ae00e815d00d6092c0678bf123c6274403b85e30146535c4fd406b81c201b400e8085060a00bc591884713ca05740158089291e01aa044c06d010a0c140178b23108e279458a80d916220d640444077805610b2031c551007e03843fc859d005e1a1c1a9802907d21ebc0a08b1500560364588827d02a900de01580a1085a03840368243002100ae070806d003600940158243004a0074015803710aa0384036830506aa00bc03b879907120e4c031815d02da022658a964f069e466ca6b4063803a2154070806d060a00bc0b68b151622593c1a78063077e2c6c48e89c512fe1984b3d851a80ef00dc1aa80e100da01dc0b680e100da153c58a8b13069e226c5874077ad120574070885500da0c140b6806b96265daca7a403781c201b401782be80570384036801d004a0c1400d802f072a0e3c035815d00562d945ba95f1177d00ae035815d0496033c1cb838f072a0384036801d004a0c1400d83550b3a00bc42a802b006e497491293d10a4a14ac00791fd08e202245d14037849600741aa802501c201b41828395071e0e5c067806b02ba00ac00d885516f22d545b380e301fa1e2401780ff008220cc4168831006e14c4b4191fd01622eb43578e1b1c7a3894913832d000100de12580e3008205042ce91b70dc20a4c0588095175a14e401b8559001d01ae125859d09ee1544aac882d106246dc079402b90aa2fc4a7a895f1a962d5c491834f077d009600d80e100da00bc00e807d00120044012824b02820e54067809105fe53d46364025805e01f400d8009004a00742d880db268a0384036808501f601bc017807d0b3a003c03580910712023c3c3807b09a6116c0158d1280d70384036808501f600bc03e859d05760bfc3c4806b028e1fcc01b807b09a6116c01592cb2add0096017807d01c201b42d8801d072e0e4c06d821701220bfc3c48025268a003c01b8b5f00f500de1ae84c308060574ba980d6804b0e4c048802f00fa1aa441986d723ae01ec24c800e8037009401b802f00fa006c132806e806f006c002802f007e306a00dc01b004b5e04543849a80375e0401b860d0d021d4c002885f06aa0384036802f003a031c354811300fa021403780fb004a023c08b807b07661b3403b800f0ece021c31c815d0992006c8d94117827e00bc03e8787280e003c8eb8086804b5e0401b860d10be00bc0958025009650aa063c7e710760fac06385f914a5044e0708005005e0b84070806d003a0c1401b86812f021d4c002885f0b3a00bc42a816d09364f4492e86610d5212e49b54111871e10b206cc0a10259007600e80e100da025c0178a2501b22ddc0b68b25085a0e5c5a9827d2bda043206cc01d01c2025c1ce8206803b2ee404b80d916ee05cc036801d27ae50ec1fb88c516a6018408640d981b201b46df801c81cf05cc03640d9977205cc04b40bb81ce021a041c0bb04d20362011c65510c637f43c6855f2cc2008c3ba80830bb22b62086c34d03b2) (ReplayFast.packedGroup 6 0x48e40018033003900260068003002a05cc590923900110036036800d00460072006c017000600540088c51001a00cc58a400d801a0054001801118a22c4c3c482f90fca0d3c5208bf51131008e3b18bd701c2000c00a8011239e04141dc804d0169005e0708017003a1e342b1876301d250a401c8022802f00540708b2100063144008400d801a0054b2580170031008e50c8003002203b40ab85a7009a2e7200bd239001b000c00a8011003a212c01a8c510b62163c0198b1501f24cd4993815d00ba149ca6b8759001e27545d9897b016a4b8485c8b23256e0342004c02f0006004400a82bf007e018c0354003801a007401185a7002a02140088009002e023406a8025011e1f9409f8351000601bc1b3828502de242c03689cb266a0582012c0c107125b9a00bc009002e523c04740178022003400e8015010a0d440128367002e01ba012c02f002201f434380290ed60034051802500121e6400e8023004e003c4e2815d0c5e1d648ae4027882600c2004c00d003a008c00a8085014600440488027005e009403e86870012023c1a88365268a00a4007876b00635b6c31c915680130044013802f00fa1a1c00680090146009400a80850122007401181471802533c14b8031015600dc2978e492a5e0da403740378fe6051c2d3920d24e60b32018c0e100da0bfc2d383f502ba4c04a7a4027801a00740088053004d0036011801524720034022808e801b00dc03d803100fa48e40058011011a163c01185a7002a021419b83510e7a1a1c037800d005214ec29e83930dfe057201bd239004600540088037001a00f4022d461003100de3c680230b4e00dc047838928aa5b9a01bc03100fa48e40058011011a163c3c68023002a021401b810706360114128833700dd011603e800b011a163c00780e5211e4d044ba4031a472028c008805314c603e2011c015010a028c0088087004612e401880972472023405d84bd012601ea018c087009216c425e80bb01d601ec0298407133a15ec51c80308047021c00a80850022008c00e80450093023434e802f00f9011600e854700222124aaa89750b62009c0298015010a523c047846b02ba4cd40184037a47203e2011d239011a00540428031006e008c9428090806f008c048923901d203e2011d23900220aec0068351011e48e400882bb00a6002c046851302ba585c4bc89a7010e01f434286a3004601bc13e810922225ec470c806f0576194403f4023a4720e3406f804e802b00440118037002900f61a8808e806f00dc1ce808e806f0aec051803706a20032011c011004648e401e402380220054022839d00922dcc2aa8593069e207c1ab8a19019e0aec07480f100da0bdca7a801d0216008c5db9659077e4d0448d4023903e2864011404984962dcc024806d1e0237540ae95df003901261ab82bb0282045417b8049003a1e245208c6c8093092c1a7881f1432144c0ae859300926024011c86300462022024c34f103e2edcb4f881f0f0901160738015002236fc780815d01d2545ca9485751baa007417c87890eb2076c3dc8b6d098e132c1f3800f133a2dd201ec14102b25a1c0354015a64202444fa801500da05cc5b18037a47201da00ac091002a2d5c0a080e127ae02dc1aa83f7168200dc0328b5c806f03845b1924702ba14f40488011069e1f946608b650ec60074106875913aa275c5d9925112f6248c0078575232e37ec4ce8c9e802b3c14048801502e636fc03640159e0a27d40888b628023004400a80b700920114036801514560044b5a80372876040c0748be7024100de024804500da005400896b52876015c08193d7007a2d5401b8b67145604a409795172f8a1014aa2857500962cfcb5f818f04ce267403994cb2081012e01c943b2f8a040c3c680750bfd0126022806d285200dc5b380151776004400e878905f25ad40a080e924a2380ca948589167e15845d1800f098e18fc7c74045802200540b98bba807b0054034801500220fdcb5a4037a6420044b5a8015a472005201ac035177631449908b20806b0384036816d2642279401a4033806601b40b985e3006a2eec628839d164100d63ce801500ee0224628806a8067051c3ce80e11b7e491c06a815d24a25184a478575121a293c3c482f902e25ad45508b1b0eb20f8c74e858d0172003c4ce8b22806305bc036402b96262c8c58d863b122d004e4c480a2800700ac2d480130ea61f9c411885d104e005c00180310ea61e7400c8051261a03a40a192452afe0adc0258d19053500c601587e7002e000c009875307261e64ba286d301f2041c823805129722a14b77402b802e000c009875300621d640ae93050031005e00180130ea61e74bc080150eb202240ae4015945600da001c0130ea61e741fb8397000659d4216803b11a9000e1fb80130ea6000c051806714f60044040800c80070fdc0368015060e0e5c0a080130ea61e7400b80030d9233a401593c3009215c405480af0fe200cc07b8c39015a0954021933a8067000c13690e88057005c00183f7072e1e7401d83a4802f207c00a839707ee004c3a9879d002e00ec01e88d5178a01ca00bc14101964f0c2f3823d049e005c066812100a900561cb83f700da01fc4f5842d00b5004e01583f7002a00cc058879d00764504036802b006a004c022863b155e44f41aa8c23093e))) (q (ReplayFast.packedGroup 5 0x1b4002801d0ff20ee4004808d00fa01fc074800701665a5c048858b001e1e2417e88b0800f16a4074932700361bcc38080068013000c0088021000201b41dc9451003a002400a80e92d2e003c32f806101be0d3431f90f8802b000c000806d000a5f0c19d400d800201b40088003020a003401083b8801b0004036810101d2041c00696a505e6000c9508005020614dc053800b00220074486892d002a0cec0b8802a802b0004036800325420014008801d020614dc08380a700162434496810101d20034b5282f300fa024405d944f00fd0036000806d00061f9c0be80430b522aa2000c0050012000c3f385a9002a217400f8141004a009c0be8029005a0004006858700860a4c23185eb09d6008a016c027004a5bda006c029022a004401d802f022a004400e80050006005442e80670052007c01285eb08ea009c182809f0886020c0068095031e05cc81b82d7005900be00187e7003e05042d48009000a005442e8025004e00a40008587004651cc275402d8006001400a885d013e00a4008801d176e2d3c5b1841b1671008e0028003002a21740148011003a04540338305004600ec89d40238022007408a80050006005442e802300cd000602380012d0625bc2778e21065a38c2014c027004a007c0a08003000a005442e80090fce16a41ca810f282e503c33a8779005a011c4b78028804f0014001801510ba00bc13e8027003e050400187e70b52146404592fd00050036008801d022a0014001801510ba0034033402f804a007c008801d022a0014001801510ba019c0048475072e17ac275802f069a4552017c003003e00240138397000a005442e802508ea17ac2758011003a0454033834d215a0ccc8938183178900a60008e47065638c2013c025003e05040018005002a217400887e70b52009c23a8397013205ac2c3852f0189009e00f814100061f9c2d48d870b0e009c6d28c44804f000c002801510ba09f2012c115002200740028003002a21740338009069a008400f8141060a16a40ab809d178a026ca5486e1118a09f4003810d05522d4413890e8803f045400c80058022007400185b1005e001400b80a313ca008450f90e11415005600185a91f621f9c411860d022a004400e8015060a009440f914305562a2400f9245000e1a82012c115002a008e1a68008802b000c008801d014629f40334009811e00540368023003a48e40044023802a01b44fd808f00061e7400b8008803740943f3974525322a1c34d8826802f006c0504015811e03845b9800302e25f0c58a401190b6000a006c173169d00260b98b728007000c006816d0012005400681150032) (q (ReplayFast.packedGroup 2 0x1041ed92ff01c6017c00c4001800201b407480032f86001c0068005002200742d48a890016243400780130011003e00780031512004400e865f002a5b8c3ec4015800e0014001800100da2a24277896f001e16a495087e7269a0574be1919907c602d2004c1572d2e240c52640078006514400880210002) (ReplayFast.packedGroup 0 0xc00083db000a3a6c00b4005800600040a385a902ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40318 : (runProg 6 (evenMask 217) (s40318,get4 s40318 0) p40318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3173,(R Z7457 u94 94),(R u1 Z3 1)⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R Z4010 u8 8) u72 72),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1782,Z5008,Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3310,Z7570,(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4380,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1981,Z5303,Z1981,Z1981⟩,⟨Z2734,Z6786,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z3578,(R Z7659 u94 94),(R u107 Z542 107)⟩,⟨Z1430,(R (R Z4743 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2175,Z5557,Z2175,Z2175⟩,⟨Z2861,Z6870,Z2861,Z2861⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3767,(R Z7792 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1607 127),(R (R Z4862 u8 8) u72 72),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2325 109),Z5794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2993,Z7226,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3206 u94 94),Z7484,(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4035 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1851,Z5044,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6510,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3352,Z7593,Z300⟩,⟨(R u90 Z1337 90),Z4532,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2022,(R Z5357 u84 84),Z2022,Z2022⟩,⟨(R Z2783 u86 86),Z6803,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z589,Z3618,Z7686,Z589⟩,⟨(R u90 Z1455 90),(R (R Z4779 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2224 43),Z5669,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2877,Z7069,Z2877,Z2877⟩⟩,⟨⟨Z982,Z3825,Z7826,Z982⟩,⟨Z1629,(R (R Z4880 u8 8) u72 72),Z1629,Z1629⟩,⟨(R u109 Z2361 109),Z5845,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3057,Z7286,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u127 (R Z3262 u111 111) 127),Z7511,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1186,Z4108,Z1186,Z1186⟩,⟨Z1880,Z5223,Z1880,Z1880⟩,⟨Z2649,(R Z6597 u94 94),Z2649,Z2649⟩⟩,⟨⟨Z406,Z3464,Z7610,Z406⟩,⟨Z1365,Z4584,Z1365,Z1365⟩,⟨Z2054,(R Z5387 u84 84),Z2054,Z2054⟩,⟨(R u127 Z2818 127),Z6823,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3674,(R Z7739 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,(R (R Z4814 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u43 Z2245 43),Z5720,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2893,Z7106,Z2893,Z2893⟩⟩,⟨⟨Z1000,Z3862,Z1000,Z1000⟩,⟨Z1656,(R (R Z4901 u8 8) u72 72),Z1656,Z1656⟩,⟨(R (R Z2486 u80 80) u111 111),Z6007,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3085,Z7415,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3294 127),(R Z7536 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1202 22),Z4248,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u109 Z1930 109),Z5260,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u84 84),Z6735,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u90 Z488 90),Z3521,(R Z7634 u94 94),(R u90 Z488 90)⟩,⟨Z1395,Z4694,Z1395,Z1395⟩,⟨Z2089,Z5522,Z2089,Z2089⟩,⟨Z2843,(R Z6850 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z767,Z3716,(R Z7776 u94 94),Z767⟩,⟨Z1580,(R (R Z4843 u8 8) u72 72),Z1580,Z1580⟩,⟨(R u107 Z2277 107),Z5758,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2972 u26 26),(R Z7142 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z1089 u86 86),(R (R Z3975 u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1731,Z4968,Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z6313 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3105,Z7433,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3181,Z7462,(R u1 Z16 1)⟩,⟨Z1151,(R (R Z4016 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u107 Z1818 107),Z5023,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3320,Z7575,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1275 u26 26),Z4414,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1986,Z5308,Z1986,Z1986⟩,⟨(R u22 Z2750 22),Z6790,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z551 107),Z3586,Z7664,(R u107 Z551 107)⟩,⟨(R Z1434 u26 26),(R (R Z4747 u8 8) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2179,Z5578,Z2179,Z2179⟩,⟨Z2865,Z6874,Z2865,Z2865⟩⟩,⟨⟨(R Z907 u26 26),Z3793,(R Z7796 u94 94),(R Z907 u26 26)⟩,⟨(R u127 Z1611 127),(R (R Z4866 u8 8) u72 72),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨(R u43 Z3009 43),(R Z7248 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3210 u94 94),Z7491,(R u65 Z34 65)⟩,⟨Z1173,(R (R Z4040 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1858,Z5051,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3382,(R Z7597 u94 94),Z340⟩,⟨(R u90 Z1347 90),Z4540,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2035,(R Z5361 u84 84),Z2035,Z2035⟩,⟨Z2787,(R Z6809 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z605,Z3633,(R Z7700 u94 94),Z605⟩,⟨Z1467,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z5694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2881,(R Z7073 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z986 u84 84),Z3830,Z7843,(R Z986 u84 84)⟩,⟨(R u16 Z1633 16),(R (R Z4885 u8 8) u72 72),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5858,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3067,Z7401,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3276,Z7518,(R u65 Z70 65)⟩,⟨Z1190,(R Z4192 u84 84),Z1190,Z1190⟩,⟨Z1884,Z5227,Z1884,Z1884⟩,⟨Z2659,Z6614,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z446 65),Z3491,Z7619,(R u65 Z446 65)⟩,⟨Z1377,Z4604,Z1377,Z1377⟩,⟨Z2061,(R Z5399 u84 84),Z2061,Z2061⟩,⟨(R u127 Z2822 127),Z6833,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u109 Z657 109),Z3682,Z7759,(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),(R (R Z4818 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),Z5727,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2924 113),Z7111,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1004,Z3868,Z1004,Z1004⟩,⟨(R (R Z1672 u80 80) u94 94),Z4929,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2496 49),Z6130,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3092,Z7420,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3298 127),Z7542,Z139⟩,⟨Z1208,(R Z4272 u84 84),Z1208,Z1208⟩,⟨Z1944,Z5269,Z1944,Z1944⟩,⟨(R u49 Z2694 49),Z6742,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3531,(R Z7643 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1408,Z4704,Z1408,Z1408⟩,⟨(R Z2098 u72 72),Z5532,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,(R Z6854 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3722,(R Z7780 u94 94),(R (R Z775 u80 80) u111 111)⟩,⟨Z1589,(R (R Z4849 u8 8) u72 72),Z1589,Z1589⟩,⟨(R u45 Z2299 45),Z5769,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),Z7159,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1094,(R (R Z3984 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1754,Z4975,Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z6326,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 Z3137 109),Z7439,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3185,Z7468,(R u65 Z21 65)⟩,⟨Z1155,(R (R Z4023 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1833,Z5031,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6458 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3325,Z7584,(R u65 Z231 65)⟩,⟨(R u90 Z1281 90),Z4476,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1990,(R Z5335 u84 84),Z1990,Z1990⟩,⟨Z2763,Z6794,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z558 107),Z3596,Z7674,(R u107 Z558 107)⟩,⟨(R u90 Z1440 90),(R (R Z4770 u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,Z5584,Z2203,Z2203⟩,⟨Z2869,Z6878,Z2869,Z2869⟩⟩,⟨⟨Z957,Z3800,Z7804,Z957⟩,⟨Z1615,(R (R Z4871 u8 8) u72 72),Z1615,Z1615⟩,⟨(R u45 Z2334 45),Z5812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3035 107),(R Z7259 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),Z7496,(R u1 Z39 1)⟩,⟨Z1178,Z4056,Z1178,Z1178⟩,⟨Z1867,(R Z5196 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6578 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3413,(R Z7601 u94 94),Z344⟩,⟨(R (R u90 Z1354 90) u94 94),Z4563,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2044 u111 111),(R Z5376 u84 84),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2809 u63 63),Z6813,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z612 u80 80),Z3641,Z7708,(R Z612 u80 80)⟩,⟨Z1473,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1473,Z1473⟩,⟨(R u107 Z2234 107),Z5705,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2885,(R Z7086 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z992,Z3843,Z7848,Z992⟩,⟨Z1638,(R (R Z4890 u8 8) u72 72),Z1638,Z1638⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3074,Z7406,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3280,Z7527,(R u1 Z91 1)⟩,⟨Z1194,Z4216,Z1194,Z1194⟩,⟨Z1888,Z5247,Z1888,Z1888⟩,⟨Z2666,Z6650,Z2666,Z2666⟩⟩,⟨⟨Z463,Z3498,Z7624,Z463⟩,⟨Z1383,Z4614,Z1383,Z1383⟩,⟨Z2076,(R Z5405 u84 84),Z2076,Z2076⟩,⟨(R u127 Z2830 127),Z6842,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 Z664 109),Z3691,Z7765,(R u109 Z664 109)⟩,⟨(R u22 Z1528 22),(R (R Z4822 u8 8) u72 72),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2269 107),Z5743,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2942,Z7116,Z2942,Z2942⟩⟩,⟨⟨Z1008,Z3876,Z1008,Z1008⟩,⟨(R Z1676 u80 80),Z4935,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2507 113),Z6186,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3097,Z7424,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3302,Z7557,(R Z163 u8 8)⟩,⟨(R u22 Z1216 22),(R Z4280 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z1965 u6 6),Z5273,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3546,Z7651,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1412,Z4724,Z1412,Z1412⟩,⟨Z2102,Z5543,Z2102,Z2102⟩,⟨Z2851,Z6858,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z787 16),Z3756,(R Z7784 u94 94),(R u16 Z787 16)⟩,⟨Z1599,(R (R Z4853 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2985 90),Z7190,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z3995 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1769,Z4996,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7448,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3196,Z7479,(R u65 Z25 65)⟩,⟨Z1161,(R (R Z4030 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1841,Z5037,Z1841,Z1841⟩,⟨Z2574,Z6478,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z239 65),Z3335,Z7589,(R u65 Z239 65)⟩,⟨Z1293,Z4496,Z1293,Z1293⟩,⟨Z2017,(R Z5352 u84 84),Z2017,Z2017⟩,⟨Z2774,Z6798,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z576 16),Z3614,Z7681,(R u16 Z576 16)⟩,⟨Z1446,(R (R Z4775 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u43 Z2211 43),Z5659,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2873,Z7040,Z2873,Z2873⟩⟩,⟨⟨Z962,Z3820,Z7818,Z962⟩,⟨Z1619,(R (R Z4876 u8 8) u72 72),Z1619,Z1619⟩,⟨(R u109 Z2357 109),Z5829,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7263 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u127 Z3255 127),(R Z7503 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1182,Z4088,Z1182,Z1182⟩,⟨Z1875,(R Z5201 u84 84),Z1875,Z1875⟩,⟨Z2645,(R Z6586 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R Z348 u72 72),Z3437,Z7606,(R Z348 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4574,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2049,(R Z5380 u84 84),Z2049,Z2049⟩,⟨(R Z2813 u63 63),Z6817,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z616 u80 80),Z3654,(R Z7734 u94 94),(R Z616 u80 80)⟩,⟨Z1503,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1503,Z1503⟩,⟨(R (R u107 Z2241 107) u111 111),Z5711,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2889,Z7100,Z2889,Z2889⟩⟩,⟨⟨Z996,Z3858,Z996,Z996⟩,⟨Z1643,(R (R Z4895 u8 8) u72 72),Z1643,Z1643⟩,⟨(R Z2482 u111 111),Z5978,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3078,Z7411,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3284,(R Z7532 u94 94),(R u65 Z116 65)⟩,⟨Z1198,Z4234,Z1198,Z1198⟩,⟨(R u45 Z1904 45),Z5254,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2676 u84 84),Z6694,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z483 u26 26),Z3505,Z7628,(R Z483 u26 26)⟩,⟨Z1390,Z4676,Z1390,Z1390⟩,⟨Z2081,(R Z5412 u84 84),Z2081,Z2081⟩,⟨Z2836,Z6846,Z2836,Z2836⟩⟩,⟨⟨Z724,Z3710,(R Z7772 u94 94),Z724⟩,⟨Z1574,(R (R Z4839 u8 8) u72 72),Z1574,Z1574⟩,⟨(R u107 Z2273 107),Z5748,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2958,(R Z7138 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u22 Z1044 22),Z3881,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4946 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),Z6294,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3101,Z7429,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z182,Z3306,Z7562,Z182⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z4300 u84 84),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨(R u70 Z1973 70),Z5287,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z6781,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3557,(R Z7655 u94 94),Z512⟩,⟨Z1420,(R (R Z4739 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5547,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2857,Z6865,Z2857,Z2857⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3761,(R Z7788 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1603,(R (R Z4857 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u109 Z2317 109),Z5789,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R Z7206 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u22 Z1108 22),(R (R Z4004 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1778,Z5003,Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6402,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3158,(R Z7453 u94 94),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3176,(R Z7458 u94 94),(R u1 Z4 1)⟩,⟨(R u22 (R Z1121 u6 6) 22),(R (R Z4011 u8 8) u72 72),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨(R u43 Z1789 43),Z5009,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6422,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3316,Z7572,(R (R Z193 u72 72) u84 84)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z4382,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u70 Z1982 70),Z5304,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u22 Z2743 22),Z6787,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u107 Z545 107),Z3581,Z7660,(R u107 Z545 107)⟩,⟨Z1431,(R (R Z4744 u8 8) u72 72),Z1431,Z1431⟩,⟨Z2176,Z5561,Z2176,Z2176⟩,⟨Z2862,Z6871,Z2862,Z2862⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3769,(R Z7793 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1608 127),(R (R Z4863 u8 8) u72 72),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2326 109),Z5798,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z7229 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3207 u94 94),Z7485,(R u65 Z30 65)⟩,⟨Z1168,(R (R Z4036 u8 8) u72 72),Z1168,Z1168⟩,⟨Z1852,Z5045,Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,Z3353,Z7594,Z320⟩,⟨(R u90 Z1341 90),Z4534,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2025,(R Z5358 u84 84),Z2025,Z2025⟩,⟨(R Z2784 u86 86),Z6805,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z593,Z3619,(R Z7688 u94 94),Z593⟩,⟨Z1458,(R (R Z4780 u8 8) u72 72),Z1458,Z1458⟩,⟨(R u43 Z2225 43),Z5674,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,Z7070,Z2878,Z2878⟩⟩,⟨⟨(R Z983 u84 84),Z3827,Z7832,(R Z983 u84 84)⟩,⟨Z1630,(R (R Z4881 u8 8) u72 72),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5850,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3061,Z7289,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u127 (R Z3263 u111 111) 127),Z7512,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1187,Z4112,Z1187,Z1187⟩,⟨Z1881,Z5224,Z1881,Z1881⟩,⟨Z2650,(R Z6598 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z414 1),Z3465,Z7611,(R u1 Z414 1)⟩,⟨Z1368,Z4592,Z1368,Z1368⟩,⟨Z2055,(R Z5388 u84 84),Z2055,Z2055⟩,⟨Z2819,Z6824,Z2819,Z2819⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3675,(R Z7740 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1513 u94 94),(R (R Z4815 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),Z5721,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2902 49),Z7107,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1001,Z3863,Z1001,Z1001⟩,⟨Z1658,Z4925,Z1658,Z1658⟩,⟨(R u49 Z2490 49),Z6110,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3087,Z7417,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3295 127),(R Z7537 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1203 22),(R Z4258 u84 84),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u109 Z1931 109),Z5262,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6736,Z2681,Z2681⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3522,Z7635,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,Z4696,Z1397,Z1397⟩,⟨Z2092,Z5527,Z2092,Z2092⟩,⟨Z2844,(R Z6851 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3718,(R Z7777 u94 94),(R (R Z772 u80 80) u111 111)⟩,⟨Z1583,(R (R Z4844 u8 8) u72 72),Z1583,Z1583⟩,⟨(R u107 Z2278 107),Z5763,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2973,(R Z7143 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z3976 u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1742,Z4969,Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R Z6314 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 Z3111 45),(R Z7435 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3182,Z7463,(R u1 Z18 1)⟩,⟨Z1152,(R (R Z4018 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u107 Z1819 107),Z5025,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3321,Z7576,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1276 u26 26),Z4416,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1987 70),Z5310,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u22 Z2754 22),Z6791,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3589,Z7665,(R u107 Z554 107)⟩,⟨(R Z1435 u26 26),(R (R Z4748 u8 8) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2195,Z5579,Z2195,Z2195⟩,⟨Z2866,Z6875,Z2866,Z2866⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z3794,Z7797,(R (R Z932 u84 84) u86 86)⟩,⟨Z1612,(R (R Z4868 u8 8) u72 72),Z1612,Z1612⟩,⟨(R u45 Z2330 45),Z5808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3028 107),Z7253,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3239 127),(R Z7492 u94 94),Z35⟩,⟨Z1175,(R (R Z4042 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1859,Z5052,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3386,(R Z7598 u94 94),Z341⟩,⟨(R u90 Z1348 90),Z4542,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2038,(R Z5363 u84 84),Z2038,Z2038⟩,⟨Z2790,Z6810,Z2790,Z2790⟩⟩,⟨⟨Z606,Z3635,(R Z7701 u94 94),Z606⟩,⟨Z1468,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z5698,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,Z7077,Z2882,Z2882⟩⟩,⟨⟨Z988,Z3831,Z7844,Z988⟩,⟨Z1634,(R (R Z4886 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5860,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3069,(R Z7402 u94 94),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3277,(R Z7522 u94 94),(R u65 Z71 65)⟩,⟨Z1191,Z4206,Z1191,Z1191⟩,⟨Z1885,Z5229,Z1885,Z1885⟩,⟨Z2660,Z6625,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z449 65),Z3493,Z7620,(R u65 Z449 65)⟩,⟨Z1378,Z4608,Z1378,Z1378⟩,⟨Z2063,(R Z5401 u84 84),Z2063,Z2063⟩,⟨Z2823,Z6834,Z2823,Z2823⟩⟩,⟨⟨(R u109 Z659 109),Z3683,Z7762,(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),(R (R Z4819 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2250 43),Z5733,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2928 113),Z7113,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1005,Z3873,Z1005,Z1005⟩,⟨(R Z1673 u94 94),Z4931,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2499 49),(R Z6134 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3093,Z7421,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3299 127),Z7545,Z141⟩,⟨Z1210,(R Z4274 u84 84),Z1210,Z1210⟩,⟨Z1949,Z5270,Z1949,Z1949⟩,⟨(R u49 Z2700 49),Z6749,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3533,Z7644,(R u78 Z498 78)⟩,⟨Z1409,Z4712,Z1409,Z1409⟩,⟨(R Z2099 u72 72),Z5537,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2848,(R Z6855 u94 94),Z2848,Z2848⟩⟩,⟨⟨(R Z776 u111 111),Z3733,(R Z7781 u94 94),(R Z776 u111 111)⟩,⟨Z1593,(R (R Z4850 u8 8) u72 72),Z1593,Z1593⟩,⟨(R u45 Z2300 45),Z5776,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),Z7167,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1755,Z4992,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6330,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 Z3139 109),(R Z7444 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3186,Z7474,(R u65 Z22 65)⟩,⟨Z1158,(R (R Z4024 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1837,Z5032,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6462,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3326,Z7585,(R u65 Z232 65)⟩,⟨(R u90 Z1283 90),Z4478,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1996,(R Z5336 u84 84),Z1996,Z1996⟩,⟨Z2768,Z6795,Z2768,Z2768⟩⟩,⟨⟨Z559,Z3609,Z7678,Z559⟩,⟨(R u90 Z1442 90),(R (R Z4772 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2204,Z5653,Z2204,Z2204⟩,⟨Z2870,Z6879,Z2870,Z2870⟩⟩,⟨⟨Z958,Z3811,Z7808,Z958⟩,⟨(R u127 Z1616 127),(R (R Z4872 u8 8) u72 72),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 Z2335 45),Z5814,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7260 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3246 127),Z7497,(R u1 Z43 1)⟩,⟨Z1179,(R Z4058 u84 84),Z1179,Z1179⟩,⟨Z1869,(R Z5198 u84 84),Z1869,Z1869⟩,⟨Z2626,(R Z6581 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z345,Z3417,(R Z7602 u94 94),Z345⟩,⟨(R (R u90 Z1355 90) u94 94),Z4568,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2046 u111 111),(R Z5377 u84 84),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2810,Z6814,Z2810,Z2810⟩⟩,⟨⟨(R Z613 u80 80),Z3644,Z7718,(R Z613 u80 80)⟩,⟨Z1477,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z5708,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2886,Z7091,Z2886,Z2886⟩⟩,⟨⟨Z993,Z3847,Z7850,Z993⟩,⟨(R u16 Z1639 16),(R (R Z4891 u8 8) u72 72),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u16 Z2455 16),Z5869,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3075,Z7407,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3281,Z7529,(R u1 Z100 1)⟩,⟨Z1195,Z4220,Z1195,Z1195⟩,⟨Z1889,Z5248,Z1889,Z1889⟩,⟨Z2668,Z6654,Z2668,Z2668⟩⟩,⟨⟨Z474,Z3500,Z7625,Z474⟩,⟨Z1385,Z4616,Z1385,Z1385⟩,⟨Z2077,(R Z5408 u84 84),Z2077,Z2077⟩,⟨(R u127 Z2831 127),Z6843,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3696,(R Z7769 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u22 Z1534 22),(R (R Z4823 u8 8) u72 72),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2270 107),Z5744,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2946,(R Z7119 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1009,Z3877,Z1009,Z1009⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z4940 u84 84),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2508 113),(R Z6198 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3098,(R Z7425 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3303,Z7558,(R Z164 u8 8)⟩,⟨Z1219,(R Z4286 u84 84),Z1219,Z1219⟩,⟨(R Z1966 u6 6),Z5279,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),Z6760,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3547,(R Z7652 u94 94),(R u78 Z503 78)⟩,⟨Z1413,(R (R Z4734 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5544,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6859,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z796 16),Z3758,(R Z7785 u94 94),(R u16 Z796 16)⟩,⟨Z1600,(R (R Z4854 u8 8) u72 72),Z1600,Z1600⟩,⟨(R u109 Z2314 109),Z5783,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,(R Z7193 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z3996 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1772,Z4997,Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R Z6366 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7449,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,Z7480,(R u65 Z26 65)⟩,⟨Z1163,(R (R Z4031 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1847,Z5038,Z1847,Z1847⟩,⟨Z2575,Z6482,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3337,Z7590,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1306,Z4514,Z1306,Z1306⟩,⟨Z2018,(R Z5353 u84 84),Z2018,Z2018⟩,⟨Z2777,Z6800,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z577 16),Z3615,Z7682,(R u16 Z577 16)⟩,⟨Z1449,(R (R Z4776 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u43 Z2213 43),Z5660,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,Z7041,Z2874,Z2874⟩⟩,⟨⟨Z979,Z3821,Z7822,Z979⟩,⟨Z1625,(R (R Z4877 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u109 Z2358 109),Z5830,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3045 107),(R Z7264 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R Z3258 u111 111) 127),Z7504,(R u65 Z63 65)⟩,⟨Z1183,Z4102,Z1183,Z1183⟩,⟨Z1876,(R Z5203 u84 84),Z1876,Z1876⟩,⟨Z2646,(R Z6587 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R Z349 u72 72),Z3439,Z7607,(R Z349 u72 72)⟩,⟨Z1360,Z4576,Z1360,Z1360⟩,⟨Z2050,(R Z5382 u84 84),Z2050,Z2050⟩,⟨(R u127 Z2815 127),Z6818,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z617 u80 80),Z3656,(R Z7735 u94 94),(R Z617 u80 80)⟩,⟨Z1506,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1506,Z1506⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨Z2890,Z7101,Z2890,Z2890⟩⟩,⟨⟨Z997,Z3859,Z997,Z997⟩,⟨(R u16 Z1644 16),(R (R Z4896 u8 8) u72 72),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z5994 u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3079,Z7412,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3291 127),(R Z7533 u94 94),(R u65 Z117 65)⟩,⟨Z1199,Z4236,Z1199,Z1199⟩,⟨(R u109 Z1918 109),Z5256,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),Z6698,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3506,Z7629,(R (R Z484 u14 14) u26 26)⟩,⟨Z1391,Z4680,Z1391,Z1391⟩,⟨Z2083,(R Z5413 u84 84),Z2083,Z2083⟩,⟨Z2840,Z6847,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z732 16),Z3712,(R Z7773 u94 94),(R u16 Z732 16)⟩,⟨Z1575,(R (R Z4840 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u107 Z2274 107),Z5750,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2968 u26 26),(R Z7139 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1068,(R (R Z3895 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6298,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,Z7430,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3307,Z7563,(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1249 u84 84) u86 86),(R Z4302 u84 84),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨Z1975,Z5288,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6783,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3559,(R Z7656 u94 94),(R u43 Z519 43)⟩,⟨Z1421,(R (R Z4740 u8 8) u72 72),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5548,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2858,Z6866,Z2858,Z2858⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3762,(R Z7789 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R (R Z4859 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z5791,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2990 90),Z7215,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z4006 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1779,Z5004,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6406,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3160,(R Z7454 u94 94),Z3160,Z3160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3179,(R Z7459 u94 94),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z4012 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1807,Z5016,Z1807,Z1807⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3317,Z7573,Z194⟩,⟨Z1254,Z4383,Z1254,Z1254⟩,⟨(R u70 Z1984 70),Z5305,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2748,Z6788,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z547 107),Z3582,Z7662,(R u107 Z547 107)⟩,⟨Z1432,(R (R Z4745 u8 8) u72 72),Z1432,Z1432⟩,⟨Z2177,Z5567,Z2177,Z2177⟩,⟨Z2863,Z6872,Z2863,Z2863⟩⟩,⟨⟨Z883,Z3771,(R Z7794 u94 94),Z883⟩,⟨Z1609,(R (R Z4864 u8 8) u72 72),Z1609,Z1609⟩,⟨(R u109 Z2327 109),Z5802,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3002 43),Z7230,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3208 u94 94),Z7488,(R u65 Z31 65)⟩,⟨Z1170,(R (R Z4038 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1853,Z5047,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6522,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3357,Z7595,(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),Z4536,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2026,(R Z5359 u84 84),Z2026,Z2026⟩,⟨(R Z2785 u86 86),Z6806,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z594,Z3620,Z7693,Z594⟩,⟨(R Z1464 u84 84),(R (R Z4781 u8 8) u72 72),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2226 107),Z5675,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2879,Z7071,Z2879,Z2879⟩⟩,⟨⟨(R Z984 u84 84),Z3828,Z7833,(R Z984 u84 84)⟩,⟨(R u16 Z1631 16),(R (R Z4883 u8 8) u72 72),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 Z2363 109),Z5853,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3063,Z7398,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3264,(R Z7513 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1188,Z4116,Z1188,Z1188⟩,⟨Z1882,Z5225,Z1882,Z1882⟩,⟨Z2651,(R Z6599 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3488,Z7617,(R u65 Z434 65)⟩,⟨Z1369,Z4596,Z1369,Z1369⟩,⟨Z2057,(R Z5392 u84 84),Z2057,Z2057⟩,⟨Z2820,Z6825,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3677,Z7744,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1514 u94 94),(R (R Z4816 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),Z5722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2916,(R Z7109 u94 94),Z2916,Z2916⟩⟩,⟨⟨Z1002,Z3864,Z1002,Z1002⟩,⟨Z1660,Z4926,Z1660,Z1660⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3089,Z7418,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3296 127),(R Z7538 u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1205 22),(R Z4266 u84 84),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z1939,Z5263,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6738,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3524,Z7638,(R u78 Z492 78)⟩,⟨Z1403,Z4700,Z1403,Z1403⟩,⟨Z2096,Z5529,Z2096,Z2096⟩,⟨Z2845,(R Z6852 u94 94),Z2845,Z2845⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3719,(R Z7778 u94 94),(R (R Z773 u80 80) u111 111)⟩,⟨Z1584,(R (R Z4845 u8 8) u72 72),Z1584,Z1584⟩,⟨Z2294,Z5764,Z2294,Z2294⟩,⟨(R u90 Z2976 90),(R Z7144 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z1091 u86 86),(R (R Z3982 u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1745,Z4970,Z1745,Z1745⟩,⟨(R u113 Z2517 113),(R Z6315 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 Z3115 45),Z7436,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z7464,(R u65 Z19 65)⟩,⟨Z1153,(R (R Z4020 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u107 Z1827 107),Z5026,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3322,Z7577,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1278 u26 26),Z4470,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1988 70),(R Z5330 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2755,Z6792,Z2755,Z2755⟩⟩,⟨⟨(R u107 Z556 107),Z3593,Z7666,(R u107 Z556 107)⟩,⟨(R Z1436 u26 26),(R (R Z4749 u8 8) u72 72),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2201,Z5581,Z2201,Z2201⟩,⟨Z2867,Z6876,Z2867,Z2867⟩⟩,⟨⟨Z936,Z3795,Z7798,Z936⟩,⟨(R u127 Z1613 127),(R (R Z4869 u8 8) u72 72),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u45 Z2331 45),Z5809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7257 u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3241 127),Z7493,(R u1 Z37 1)⟩,⟨Z1176,(R (R Z4043 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1862,Z5054,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z342,Z3388,(R Z7599 u94 94),Z342⟩,⟨(R u90 Z1349 90),Z4544,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2041,(R Z5368 u84 84),Z2041,Z2041⟩,⟨Z2791,Z6811,Z2791,Z2791⟩⟩,⟨⟨Z607,Z3637,(R Z7703 u94 94),Z607⟩,⟨Z1471,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1471,Z1471⟩,⟨(R u107 Z2232 107),Z5699,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2883,Z7078,Z2883,Z2883⟩⟩,⟨⟨Z990,Z3835,Z7845,Z990⟩,⟨(R u16 Z1635 16),(R (R Z4887 u8 8) u72 72),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5863,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3070,Z7403,Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z88,Z3278,Z7523,Z88⟩,⟨Z1192,Z4208,Z1192,Z1192⟩,⟨Z1886,Z5230,Z1886,Z1886⟩,⟨Z2662,Z6626,Z2662,Z2662⟩⟩,⟨⟨Z455,Z3495,Z7622,Z455⟩,⟨Z1381,Z4610,Z1381,Z1381⟩,⟨Z2066,(R Z5403 u84 84),Z2066,Z2066⟩,⟨(R u127 Z2827 127),(R Z6839 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u109 Z660 109),Z3684,Z7763,(R u109 Z660 109)⟩,⟨(R u22 Z1521 22),(R (R Z4820 u8 8) u72 72),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2251 43),Z5734,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2934 113),Z7114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1006,Z3874,Z1006,Z1006⟩,⟨(R (R Z1674 u80 80) u94 94),Z4932,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2505 49),Z6154,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3095,Z7422,Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z161,(R u127 Z3300 127),Z7552,Z161⟩,⟨(R u22 Z1212 22),(R Z4276 u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1955,Z5271,Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z6751,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3540,Z7647,(R u90 Z499 90)⟩,⟨Z1410,Z4714,Z1410,Z1410⟩,⟨(R Z2100 u72 72),Z5539,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2849,Z6856,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z783 16),Z3735,(R Z7782 u94 94),(R u16 Z783 16)⟩,⟨(R Z1594 u63 63),(R (R Z4851 u8 8) u72 72),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2306 45),Z5779,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,Z7188,Z2983,Z2983⟩⟩,⟨⟨(R u22 Z1097 22),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1756,Z4993,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6334,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 Z3141 109),Z7445,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3189,Z7475,(R u65 Z23 65)⟩,⟨Z1159,(R (R Z4026 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1838,Z5033,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6466,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3327,Z7587,(R u65 Z233 65)⟩,⟨(R u90 Z1284 90),Z4480,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2006,(R Z5337 u84 84),Z2006,Z2006⟩,⟨Z2771,Z6796,Z2771,Z2771⟩⟩,⟨⟨Z565,Z3610,Z7679,Z565⟩,⟨(R u90 Z1443 90),(R (R Z4773 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2205,Z5654,Z2205,Z2205⟩,⟨Z2871,Z6880,Z2871,Z2871⟩⟩,⟨⟨Z959,Z3816,Z7813,Z959⟩,⟨(R u127 Z1617 127),(R (R Z4873 u8 8) u72 72),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2337 45),Z5819,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3041 107),(R Z7261 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3250 127),Z7499,(R u1 Z44 1)⟩,⟨Z1180,Z4080,Z1180,Z1180⟩,⟨Z1870,(R Z5199 u84 84),Z1870,Z1870⟩,⟨Z2628,(R Z6582 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z346,Z3418,(R Z7603 u94 94),Z346⟩,⟨(R (R u90 Z1356 90) u94 94),Z4570,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2047 u111 111),(R Z5378 u84 84),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2811 u63 63),Z6815,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z614 u80 80),Z3652,Z7719,(R Z614 u80 80)⟩,⟨Z1489,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1489,Z1489⟩,⟨(R u107 Z2239 107),Z5709,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2887,Z7095,Z2887,Z2887⟩⟩,⟨⟨Z994,Z3848,Z7851,Z994⟩,⟨(R u16 Z1641 16),(R (R Z4892 u8 8) u72 72),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2456,Z5903,Z2456,Z2456⟩,⟨Z3076,Z7408,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3282,Z7530,(R u1 Z104 1)⟩,⟨Z1196,Z4224,Z1196,Z1196⟩,⟨Z1890,Z5252,Z1890,Z1890⟩,⟨Z2671,Z6658,Z2671,Z2671⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3501,Z7626,(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,Z4624,Z1387,Z1387⟩,⟨Z2078,(R Z5409 u84 84),Z2078,Z2078⟩,⟨Z2832,Z6844,Z2832,Z2832⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3707,(R Z7770 u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1572,(R (R Z4824 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u107 Z2271 107),Z5745,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2947,(R Z7128 u94 94),Z2947,Z2947⟩⟩,⟨⟨Z1010,Z3878,Z1010,Z1010⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4942 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6218,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3099,Z7426,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z165,Z3304,Z7560,Z165⟩,⟨(R Z1226 u8 8),(R Z4294 u84 84),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z1967 u6 6),Z5281,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3553,(R Z7653 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1418,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5545,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2853,Z6863,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3759,(R Z7786 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,(R (R Z4855 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z5784,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2987 90),Z7196,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4002 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1774,Z4998,Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 Z3150 109),Z7450,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3201,Z7482,(R u65 Z27 65)⟩,⟨Z1164,(R (R Z4032 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1849,Z5042,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6486,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3339,Z7591,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1335 90),Z4516,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2020,(R Z5354 u84 84),Z2020,Z2020⟩,⟨Z2781,Z6801,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z582 16),Z3616,Z7683,(R u16 Z582 16)⟩,⟨(R u90 Z1451 90),(R (R Z4777 u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2222 43),Z5665,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2875,(R Z7044 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z980,Z3823,Z7823,Z980⟩,⟨Z1626,(R (R Z4878 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5832,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3052,Z7279,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R Z3260 u111 111) 127),Z7507,(R u65 Z64 65)⟩,⟨Z1184,Z4104,Z1184,Z1184⟩,⟨Z1878,(R Z5204 u84 84),Z1878,Z1878⟩,⟨Z2647,(R Z6590 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R Z350 u72 72),Z3460,Z7608,(R Z350 u72 72)⟩,⟨Z1361,Z4580,Z1361,Z1361⟩,⟨Z2051,(R Z5385 u84 84),Z2051,Z2051⟩,⟨Z2816,(R Z6820 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z618,Z3671,(R Z7736 u94 94),Z618⟩,⟨Z1507,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z5715,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2891,Z7103,Z2891,Z2891⟩⟩,⟨⟨Z998,Z3860,Z998,Z998⟩,⟨(R u16 Z1645 16),(R (R Z4898 u8 8) u72 72),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6005,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3080,Z7413,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3292 127),(R Z7534 u94 94),(R u65 Z118 65)⟩,⟨Z1200,Z4238,Z1200,Z1200⟩,⟨(R u109 Z1924 109),Z5258,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2678 u84 84),Z6710,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3510,Z7630,(R (R Z485 u14 14) u26 26)⟩,⟨Z1393,Z4684,Z1393,Z1393⟩,⟨Z2086,(R Z5415 u84 84),Z2086,Z2086⟩,⟨Z2841,(R Z6848 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z750,Z3713,(R Z7774 u94 94),Z750⟩,⟨Z1577,(R (R Z4841 u8 8) u72 72),Z1577,Z1577⟩,⟨(R u107 Z2275 107),Z5754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2970 u26 26),(R Z7140 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1082,(R (R Z3973 u8 8) u72 72),Z1082,Z1082⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4948 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6302,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3103,Z7431,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3308,Z7568,(R Z189 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R Z4304 u84 84),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u70 Z1976 70),Z5290,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R Z6784 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3572,(R Z7657 u94 94),(R u43 Z522 43)⟩,⟨Z1422,(R (R Z4741 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5549,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z6868,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3763,(R Z7790 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1605 127),(R (R Z4860 u8 8) u72 72),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2323 109),Z5792,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2991 90),Z7217,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u22 Z1113 22),(R (R Z4007 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1780,Z5006,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3169,(R Z7455 u94 94),Z3169,Z3169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3180,(R Z7460 u94 94),(R u1 Z9 1)⟩,⟨Z1149,(R (R Z4015 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u107 Z1815 107),Z5018,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3318,Z7574,(R u1 Z206 1)⟩,⟨Z1267,Z4402,Z1267,Z1267⟩,⟨(R u70 Z1985 70),Z5307,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2749 22),Z6789,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z548 107),Z3585,Z7663,(R u107 Z548 107)⟩,⟨Z1433,(R (R Z4746 u8 8) u72 72),Z1433,Z1433⟩,⟨Z2178,Z5577,Z2178,Z2178⟩,⟨Z2864,Z6873,Z2864,Z2864⟩⟩,⟨⟨(R u22 Z895 22),Z3773,(R Z7795 u94 94),(R u22 Z895 22)⟩,⟨Z1610,(R (R Z4865 u8 8) u72 72),Z1610,Z1610⟩,⟨(R (R u109 Z2328 109) u111 111),Z5803,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u43 Z3007 43),Z7233,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3209 u94 94),Z7489,(R u65 Z32 65)⟩,⟨Z1172,(R (R Z4039 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1856,Z5049,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z6534 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z326,Z3359,Z7596,Z326⟩,⟨(R u90 Z1343 90),Z4538,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2032,(R Z5360 u84 84),Z2032,Z2032⟩,⟨(R Z2786 u86 86),Z6808,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z599,Z3632,(R Z7699 u94 94),Z599⟩,⟨Z1466,(R (R Z4782 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2228 107),Z5682,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2880,Z7072,Z2880,Z2880⟩⟩,⟨⟨(R Z985 u84 84),Z3829,Z7836,(R Z985 u84 84)⟩,⟨Z1632,(R (R Z4884 u8 8) u72 72),Z1632,Z1632⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5854,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3065,Z7399,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3275,Z7517,(R u65 Z69 65)⟩,⟨Z1189,(R Z4190 u84 84),Z1189,Z1189⟩,⟨Z1883,Z5226,Z1883,Z1883⟩,⟨Z2652,Z6606,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z440 65),Z3489,Z7618,(R u65 Z440 65)⟩,⟨Z1371,Z4600,Z1371,Z1371⟩,⟨Z2060,(R Z5393 u84 84),Z2060,Z2060⟩,⟨(R u127 Z2821 127),(R Z6830 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3680,Z7755,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1515 u94 94),(R (R Z4817 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2248 43),Z5723,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2921 113),Z7110,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1003,Z3866,Z1003,Z1003⟩,⟨Z1669,Z4928,Z1669,Z1669⟩,⟨(R u49 Z2495 49),Z6122,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3091,Z7419,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3297 127),Z7541,(R u65 Z130 65)⟩,⟨Z1206,(R Z4270 u84 84),Z1206,Z1206⟩,⟨Z1943,Z5268,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z6739 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3528,Z7641,(R u78 Z496 78)⟩,⟨Z1407,Z4702,Z1407,Z1407⟩,⟨(R Z2097 u72 72),Z5530,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2846,(R Z6853 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3721,(R Z7779 u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨Z1586,(R (R Z4847 u8 8) u72 72),Z1586,Z1586⟩,⟨(R u45 Z2297 45),Z5766,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z7151,Z2978,Z2978⟩⟩,⟨⟨(R Z1093 u86 86),(R (R Z3983 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1749,Z4974,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6322,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7438,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3184,Z7467,(R u65 Z20 65)⟩,⟨Z1154,(R (R Z4022 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u107 Z1828 107),Z5027,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6446,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3324,Z7583,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1279 u26 26),Z4472,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1989 70),(R Z5332 u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2762,Z6793,Z2762,Z2762⟩⟩,⟨⟨(R u107 Z557 107),Z3594,Z7668,(R u107 Z557 107)⟩,⟨(R Z1439 u26 26),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2202,Z5582,Z2202,Z2202⟩,⟨Z2868,Z6877,Z2868,Z2868⟩⟩,⟨⟨Z941,Z3799,Z7803,Z941⟩,⟨(R u127 Z1614 127),(R (R Z4870 u8 8) u72 72),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),(R Z7258 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3242 127),Z7495,(R u1 Z38 1)⟩,⟨Z1177,(R (R Z4044 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1863,(R Z5194 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6574 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3412,(R Z7600 u94 94),Z343⟩,⟨(R u90 Z1353 90),Z4548,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2043 u111 111),(R Z5375 u84 84),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2797,Z6812,Z2797,Z2797⟩⟩,⟨⟨Z611,Z3639,(R Z7704 u94 94),Z611⟩,⟨Z1472,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1472,Z1472⟩,⟨(R u107 Z2233 107),Z5700,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2884,Z7083,Z2884,Z2884⟩⟩,⟨⟨Z991,Z3842,Z7847,Z991⟩,⟨(R u16 Z1637 16),(R (R Z4889 u8 8) u72 72),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5864,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3073,Z7405,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3279,Z7526,(R u1 Z89 1)⟩,⟨Z1193,Z4214,Z1193,Z1193⟩,⟨Z1887,Z5233,Z1887,Z1887⟩,⟨Z2665,Z6638,Z2665,Z2665⟩⟩,⟨⟨Z459,Z3496,Z7623,Z459⟩,⟨Z1382,Z4612,Z1382,Z1382⟩,⟨(R Z2072 u8 8),(R Z5404 u84 84),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u127 Z2828 127),Z6840,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 Z663 109),Z3686,Z7764,(R u109 Z663 109)⟩,⟨Z1523,(R (R Z4821 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u43 Z2252 43),Z5738,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2937 113),Z7115,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1007,Z3875,Z1007,Z1007⟩,⟨(R (R Z1675 u80 80) u94 94),Z4933,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3096,Z7423,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3301,Z7553,(R Z162 u8 8)⟩,⟨(R u22 Z1214 22),(R Z4278 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1964,Z5272,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z6755 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3545,Z7648,(R u90 Z501 90)⟩,⟨Z1411,Z4716,Z1411,Z1411⟩,⟨(R Z2101 u72 72),Z5542,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2850,Z6857,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z784 16),Z3739,(R Z7783 u94 94),(R u16 Z784 16)⟩,⟨(R Z1596 u63 63),(R (R Z4852 u8 8) u72 72),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u45 Z2309 45),Z5780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,Z7189,Z2984,Z2984⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z3994 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1768,Z4994,Z1768,Z1768⟩,⟨Z2522,Z6338,Z2522,Z2522⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7447,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3195,Z7478,(R u65 Z24 65)⟩,⟨Z1160,(R (R Z4028 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1840,Z5034,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6474,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3333,(R Z7588 u94 94),(R u65 Z237 65)⟩,⟨(R u90 Z1287 90),Z4484,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2015,(R Z5338 u84 84),Z2015,Z2015⟩,⟨Z2772,(R Z6797 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z571 16),Z3613,Z7680,(R u16 Z571 16)⟩,⟨Z1445,(R (R Z4774 u8 8) u72 72),Z1445,Z1445⟩,⟨Z2206,Z5658,Z2206,Z2206⟩,⟨Z2872,Z6883,Z2872,Z2872⟩⟩,⟨⟨Z960,Z3818,Z7814,Z960⟩,⟨(R u127 Z1618 127),(R (R Z4874 u8 8) u72 72),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u109 Z2356 109),Z5828,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7262 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3252 127),Z7502,(R u1 Z45 1)⟩,⟨Z1181,Z4086,Z1181,Z1181⟩,⟨Z1873,(R Z5200 u84 84),Z1873,Z1873⟩,⟨Z2637,(R Z6585 u94 94),Z2637,Z2637⟩⟩,⟨⟨(R Z347 u72 72),Z3432,(R Z7604 u94 94),(R Z347 u72 72)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4572,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2048 u111 111),(R Z5379 u84 84),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2812 u63 63),Z6816,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z615,Z3653,(R Z7733 u94 94),Z615⟩,⟨Z1490,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z5710,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2888,(R Z7098 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z995,Z3854,Z995,Z995⟩,⟨(R u16 Z1642 16),(R (R Z4894 u8 8) u72 72),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2478,Z5970,Z2478,Z2478⟩,⟨Z3077,Z7410,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3283,(R Z7531 u94 94),(R u65 Z115 65)⟩,⟨Z1197,Z4232,Z1197,Z1197⟩,⟨(R u45 Z1892 45),Z5253,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z6674,Z2675,Z2675⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3503,Z7627,(R (R Z482 u14 14) u26 26)⟩,⟨Z1388,Z4632,Z1388,Z1388⟩,⟨Z2080,(R Z5410 u84 84),Z2080,Z2080⟩,⟨(R u127 Z2833 127),Z6845,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3708,(R Z7771 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1573,(R (R Z4838 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z5747,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,Z7133,Z2952,Z2952⟩⟩,⟨⟨Z1042,Z3879,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4943 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z6230,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3100,Z7428,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z176,Z3305,Z7561,Z176⟩,⟨Z1236,(R Z4298 u84 84),Z1236,Z1236⟩,⟨(R Z1969 u6 6),Z5282,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z6780,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3555,(R Z7654 u94 94),(R u90 Z505 90)⟩,⟨Z1419,(R (R Z4737 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5546,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2855,Z6864,Z2855,Z2855⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3760,(R Z7787 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1602 127),(R (R Z4856 u8 8) u72 72),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2316 109),Z5786,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2988 90),Z7201,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z4003 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1775,Z4999,Z1775,Z1775⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 Z3151 109),Z7452,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3205,Z7483,(R u65 Z28 65)⟩,⟨Z1166,(R (R Z4034 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1850,Z5043,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6490,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3351,Z7592,(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u90 Z1336 90),Z4518,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2021,(R Z5356 u84 84),Z2021,Z2021⟩,⟨(R Z2782 u86 86),Z6802,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u16 Z584 16),Z3617,Z7684,(R u16 Z584 16)⟩,⟨(R u90 Z1452 90),(R (R Z4778 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2223 43),Z5667,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,Z7068,Z2876,Z2876⟩⟩,⟨⟨Z981,Z3824,Z7825,Z981⟩,⟨(R u16 Z1628 16),(R (R Z4879 u8 8) u72 72),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2360 109),Z5835,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3053,Z7283,Z3053,Z3053⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R Z3261 u111 111) 127),Z7508,(R u65 Z65 65)⟩,⟨Z1185,Z4106,Z1185,Z1185⟩,⟨Z1879,(R Z5205 u84 84),Z1879,Z1879⟩,⟨Z2648,(R Z6594 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z351 u72 72),Z3462,Z7609,(R Z351 u72 72)⟩,⟨Z1362,Z4582,Z1362,Z1362⟩,⟨Z2052,(R Z5386 u84 84),Z2052,Z2052⟩,⟨Z2817,Z6821,Z2817,Z2817⟩⟩,⟨⟨(R u45 Z634 45),Z3672,(R Z7737 u94 94),(R u45 Z634 45)⟩,⟨Z1509,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z5718,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,Z7105,Z2892,Z2892⟩⟩,⟨⟨Z999,Z3861,Z999,Z999⟩,⟨Z1647,(R (R Z4899 u8 8) u72 72),Z1647,Z1647⟩,⟨(R (R Z2485 u80 80) u111 111),Z6006,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3083,(R Z7414 u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3293 127),(R Z7535 u94 94),(R u65 Z125 65)⟩,⟨Z1201,Z4240,Z1201,Z1201⟩,⟨(R u109 Z1925 109),Z5259,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u84 84),Z6733,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u78 Z486 78),Z3519,Z7632,(R u78 Z486 78)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨Z2087,Z5521,Z2087,Z2087⟩,⟨Z2842,(R Z6849 u94 94),Z2842,Z2842⟩⟩,⟨⟨Z764,Z3715,(R Z7775 u94 94),Z764⟩,⟨Z1578,(R (R Z4842 u8 8) u72 72),Z1578,Z1578⟩,⟨(R u107 Z2276 107),Z5756,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2971 u26 26),(R Z7141 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1083,(R (R Z3974 u8 8) u72 72),Z1083,Z1083⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4949 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z6310,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3104,Z7432,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3309,(R Z7569 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z4308 u84 84),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u70 Z1979 70),Z5298,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,Z6785,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),Z3577,(R Z7658 u94 94),(R u43 Z531 43)⟩,⟨Z1423,(R (R Z4742 u8 8) u72 72),Z1423,Z1423⟩,⟨Z2155,Z5556,Z2155,Z2155⟩,⟨Z2860,Z6869,Z2860,Z2860⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3765,(R Z7791 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z4861 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z5793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2992 90),(R Z7218 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R Z4008 u8 8) u72 72),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z1781,Z5007,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z6414 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3171,(R Z7456 u94 94),Z3171,Z3171⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40318 ok40318)
